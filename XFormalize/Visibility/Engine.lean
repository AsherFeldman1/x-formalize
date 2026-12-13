import XFormalize.Visibility.Truth

/-!
# The visibility rule engine

Transcribes the rule fold of `visibility-filtering/rules/engine.rs` and the
action table of `visibility-filtering/rules/action_kind.rs`
(x-algorithm @ 0045f53).

What is abstract:
* leaf predicates: each row carries the `σ` of the context it runs in (the
  user context for user rules, the post context for post rules);
* `action.complete(context)`: each row carries the contribution it yields;
* payloads (drop reasons, notices, interstitials, media restrictions,
  engagement reasons) are opaque types bundled in `Payloads`;
* which hydrators are must-have (`hasMustHave`).

What is not modeled: the compiled guards `fold_from` uses to skip rules early
(`RuleGuard`, `rules/rule_spec/compiled.rs`). The model evaluates every rule;
`VfEngine/Fold.lean` proves the guarded fold agrees with it, given that each
guard is sound. Also not modeled: metrics and `debug_assert!`s.
-/

namespace XFormalize.Visibility

/-! ## Action kinds (`action_kind.rs`) -/

inductive ActionKind where
  | appealable
  | drop
  | tombstone
  | labelInterstitial
  | mediaRestriction
  | softIntervention
  | limitedEngagement
  deriving DecidableEq, Repr

/-- Which `Decision` slots are already filled. -/
structure Filled where
  labelInterstitial : Bool
  media : Bool
  engagement : Bool

inductive Bucket where
  | withholding
  | media
  | engagement
  deriving DecidableEq, Repr

def Bucket.rank : Bucket → Nat
  | .withholding => 0
  | .media => 1
  | .engagement => 2

namespace ActionKind

def severity : ActionKind → Nat
  | .appealable => 18
  | .drop => 17
  | .tombstone => 16
  | .labelInterstitial => 11
  | .mediaRestriction => 10
  | .softIntervention => 8
  | .limitedEngagement => 6

/-- `suppressed_by` (`action_kind.rs:36-43`): an earlier rule already filled
the slot this one would. -/
def suppressedBy : ActionKind → Filled → Bool
  | .labelInterstitial, f => f.labelInterstitial
  | .mediaRestriction, f => f.media
  | .softIntervention, f => f.labelInterstitial || f.media
  | _, _ => false

/-- `admits_defaults` (`action_kind.rs:45-53`). -/
def admitsDefaults (k : ActionKind) (f : Filled) : Bool :=
  let ownSlotFilled := match k with
    | .labelInterstitial => f.labelInterstitial
    | .mediaRestriction => f.media
    | .limitedEngagement => f.engagement
    | _ => false
  !ownSlotFilled && !k.suppressedBy f

def bucket : ActionKind → Bucket
  | .appealable | .drop | .tombstone => .withholding
  | .labelInterstitial | .mediaRestriction | .softIntervention => .media
  | .limitedEngagement => .engagement

end ActionKind

/-- Hydrators whose failure was papered over by a rule's default, per bucket. -/
structure Defaults where
  withholding : Hydrators := 0
  media : Hydrators := 0
  engagement : Hydrators := 0
  deriving DecidableEq, Repr

namespace Defaults

def get (d : Defaults) : Bucket → Hydrators
  | .withholding => d.withholding
  | .media => d.media
  | .engagement => d.engagement

def admit (d : Defaults) (b : Bucket) (reads : Hydrators) : Defaults :=
  match b with
  | .withholding => { d with withholding := d.withholding ||| reads }
  | .media => { d with media := d.media ||| reads }
  | .engagement => { d with engagement := d.engagement ||| reads }

/-- The defaults in buckets at or below `b`. -/
def upTo (d : Defaults) : Bucket → Hydrators
  | .withholding => d.withholding
  | .media => d.withholding ||| d.media
  | .engagement => d.withholding ||| d.media ||| d.engagement

end Defaults

/-! ## Payloads, verdicts and the decision state -/

structure Payloads where
  /-- `Withholding`: drop and tombstone reasons. -/
  W : Type
  /-- `Notice`: FOSNR notices (appealable, soft intervention). -/
  N : Type
  /-- `LabelInterstitial`. -/
  L : Type
  /-- `MediaRestriction`. -/
  M : Type
  /-- `LimitedEngagementReason`. -/
  R : Type
  [decR : DecidableEq R]
  /-- `Withholding::kind()`. -/
  wKind : W → ActionKind
  /-- `Notice::kind()`. -/
  nKind : N → ActionKind

attribute [instance] Payloads.decR

variable (P : Payloads)

/-- `Contribution` (`rule_spec.rs:431`). -/
inductive Contribution where
  | withholding (w : P.W)
  | media (m : P.M)
  | engagement (r : P.R)
  | notice (n : P.N)
  | labelInterstitial (l : P.L)

/-- A value plus the rule that decided it. -/
structure Decided (α : Type) where
  value : α
  id : Nat
  name : String

inductive Verdict where
  | withheld (d : Decided P.W)
  | fosnr (d : Decided P.N)
  | shown (labelInterstitial : Option (Decided P.L)) (media : Option (Decided P.M))
      (engagement : Option (Decided (List P.R)))

/-- `Decision` (`engine.rs:344-349`). `LimitedEngagement` is modeled as its list
of reasons. -/
structure Decision where
  labelInterstitial : Option (Decided P.L) := none
  media : Option (Decided P.M) := none
  engagement : Option (Decided (List P.R)) := none
  defaults : Defaults := {}

/-- One wired rule (`Wired`, `engine.rs:31`) paired with the context it runs in. -/
structure Row (Leaf : Type) where
  name : String
  id : Nat
  kind : ActionKind
  experiment : Option Nat
  audience : Cond Leaf
  when : Cond Leaf
  σ : Leaf → Truth
  /-- `action.complete(context).0`. -/
  complete : Option (Contribution P)

/-- `Folded` (`engine.rs:199-202`), plus the experiments exposed along the way. -/
structure Folded where
  decision : Decision P := {}
  terminal : Option (Verdict P) := none
  exposed : List Nat := []

inductive Evaluation where
  | complete (verdict : Verdict P) (failOpenDefaults : Hydrators)
  /-- `Evaluation::Partial`: a must-have hydrator failed. -/
  | incomplete (verdict : Verdict P) (failOpenDefaults : Hydrators)

variable {P} {Leaf : Type}

def Decision.filled (d : Decision P) : Filled :=
  ⟨d.labelInterstitial.isSome, d.media.isSome, d.engagement.isSome⟩

/-- `LimitedEngagement::add` (`models/verdict.rs:215-221`). -/
def addReason (rs : List P.R) (r : P.R) : List P.R × Bool :=
  if r ∈ rs then (rs, false) else (rs ++ [r], true)

/-- `StepOutcome` (`engine.rs:338-341`), with the new decision. -/
structure StepOut (P : Payloads) where
  terminal : Option (Verdict P)
  changed : Bool
  decision : Decision P

/-- The defaults a rule admits: the failed hydrators of an `Unknown` truth,
when its kind admits defaults (`engine.rs:371-376`). -/
def admitted (truth : Truth) (kind : ActionKind) (filled : Filled) : Hydrators :=
  match truth with
  | .unknown _ failed => if kind.admitsDefaults filled then failed else 0
  | _ => 0

/-- `Decision::step` (`engine.rs:361-421`). -/
def Decision.step (d : Decision P) (id : Nat) (name : String) (kind : ActionKind)
    (truth : Truth) (contribution : Option (Contribution P)) : StepOut P :=
  let filled := d.filled
  let reads := admitted truth kind filled
  let changed := reads != 0
  let d := { d with defaults := d.defaults.admit kind.bucket reads }
  if !truth.resolvesTrue || kind.suppressedBy filled then ⟨none, changed, d⟩
  else
    match contribution with
    | none => ⟨none, changed, d⟩
    | some (.withholding w) => ⟨some (.withheld ⟨w, id, name⟩), true, d⟩
    | some (.notice n) => ⟨some (.fosnr ⟨n, id, name⟩), true, d⟩
    | some (.labelInterstitial l) =>
      ⟨none, true, { d with labelInterstitial := some ⟨l, id, name⟩ }⟩
    | some (.media m) => ⟨none, true, { d with media := some ⟨m, id, name⟩ }⟩
    | some (.engagement r) =>
      match d.engagement with
      | none => ⟨none, true, { d with engagement := some ⟨[r], id, name⟩ }⟩
      | some lim =>
        let (rs, added) := addReason lim.value r
        ⟨none, changed || added, { d with engagement := some { lim with value := rs } }⟩

/-- `Decision::finish` (`engine.rs:423-429`). -/
def Decision.finish (d : Decision P) : Verdict P :=
  .shown d.labelInterstitial d.media d.engagement

/-- A rule's truth (`observed::evaluate_rule`, `observed.rs:40-57`): skip
`when` if the audience is `False`. The fast paths for an empty audience and a
(negated) leaf agree with `evalFast`. -/
def Row.truthFast (r : Row P Leaf) : Truth :=
  let audience := evalFast r.σ r.audience
  if audience = .ff then audience else audience.and (evalFast r.σ r.when)

/-- `Folded::step_gated` (`engine.rs:206-232`). It runs `step` on a
throwaway copy when the rule's experiment does not apply, and records an
exposure when the step changed something. -/
def advance (applies : Nat → Bool) (r : Row P Leaf) (truth : Truth)
    (contribution : Option (Contribution P)) (s : Folded P) : Folded P :=
  let skipped := match r.experiment with
    | some e => !applies e
    | none => false
  let out := s.decision.step r.id r.name r.kind truth contribution
  let exposed := match r.experiment with
    | some e => if out.changed then s.exposed ++ [e] else s.exposed
    | none => s.exposed
  if skipped then { s with exposed }
  else { decision := out.decision, terminal := out.terminal.or s.terminal, exposed }

/-- `fold_from` without its compiled guards (`engine.rs:236-290`, as
`fold_uncompiled` at `engine.rs:293-307` runs it). Stop at the first terminal
verdict, skip rules that evaluate to `False`, and only complete an action that
can take effect. -/
def foldFast (applies : Nat → Bool) : List (Row P Leaf) → Folded P → Folded P
  | [], s => s
  | r :: rs, s =>
    if s.terminal.isSome then s
    else
      let truth := r.truthFast
      if truth = .ff then foldFast applies rs s
      else
        let contribution :=
          if truth.resolvesTrue && !r.kind.suppressedBy s.decision.filled then r.complete
          else none
        foldFast applies rs (advance applies r truth contribution s)

/-- `Defaults::relied_on_by` (`action_kind.rs:127-138`). -/
def Defaults.reliedOnBy (d : Defaults) : Verdict P → Hydrators
  | .withheld dec => d.upTo (P.wKind dec.value).bucket
  | .fosnr dec => d.upTo (P.nKind dec.value).bucket
  | .shown .. => d.upTo .engagement

/-- `finish` (`engine.rs:310-336`). `failed` is the context's failed
hydrators, and `hasMustHave` tells whether any of them is must-have. -/
def finish (hasMustHave : Hydrators → Bool) (failed : Hydrators) (s : Folded P) : Evaluation P :=
  let verdict := s.terminal.getD s.decision.finish
  let failOpenDefaults := s.decision.defaults.reliedOnBy verdict
  if hasMustHave failed then .incomplete verdict failOpenDefaults
  else .complete verdict failOpenDefaults

/-- `Policy::gated` (`engine.rs:66-104`): rules run in descending severity.
`sort_by_key` is stable, and so is `List.mergeSort`. -/
def gated (rows : List (Row P Leaf)) : List (Row P Leaf) :=
  rows.mergeSort fun a b => decide (b.kind.severity ≤ a.kind.severity)

/-- `PostPolicy::fold_post` (`engine.rs:501-550`): user rules, then post rules
unless the user rules already reached a verdict. -/
def evaluateFast (applies : Nat → Bool) (hasMustHave : Hydrators → Bool) (failed : Hydrators)
    (user post : List (Row P Leaf)) : Evaluation P :=
  let u := foldFast applies (gated user) {}
  let folded := if u.terminal.isSome then u else foldFast applies (gated post) u
  finish hasMustHave failed folded

end XFormalize.Visibility
