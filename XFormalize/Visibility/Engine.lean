import XFormalize.Visibility.Truth

/-!
# The visibility rule engine

Transcribes the rule fold of `visibility-filtering/rules/engine.rs` and the
action table of `visibility-filtering/rules/action_kind.rs`
(x-algorithm @ c0101e4).

What is abstract:
* leaf predicates: each row carries the `σ` of the context it runs in (the
  user context for user rules, the post context for post rules);
* `action.complete(context)`: each row carries the contribution it yields;
* payloads (drop reasons, notices, interstitials, media restrictions,
  engagement reasons) are opaque types bundled in `Payloads`;
* which hydrators are must-have (`hasMustHave`).

What is not modeled: observer callbacks other than the trace rows, metrics,
and `debug_assert!`s.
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

inductive Effect where
  | didNotApply
  | decided
  | afterTerminal
  | filledMedia
  | keptEarlierMedia
  | keptEarlierMediaInsteadOfFosnr
  | filledLabelInterstitial
  | keptEarlierLabelInterstitial
  | filledEngagement
  | addedEngagementReason
  | duplicateEngagementReason
  | skippedByExperiment
  deriving DecidableEq, Repr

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

def keptBy : ActionKind → Filled → Option Effect
  | .labelInterstitial, f => if f.labelInterstitial then some .keptEarlierLabelInterstitial else none
  | .mediaRestriction, f => if f.media then some .keptEarlierMedia else none
  | .softIntervention, f =>
    if f.labelInterstitial then some .keptEarlierLabelInterstitial
    else if f.media then some .keptEarlierMediaInsteadOfFosnr
    else none
  | _, _ => none

def admitsDefaults (k : ActionKind) (f : Filled) : Bool :=
  let ownSlotFilled := match k with
    | .labelInterstitial => f.labelInterstitial
    | .mediaRestriction => f.media
    | .limitedEngagement => f.engagement
    | _ => false
  !ownSlotFilled && (k.keptBy f).isNone

def bucket : ActionKind → Bucket
  | .appealable | .drop | .tombstone => .withholding
  | .labelInterstitial | .mediaRestriction | .softIntervention => .media
  | .limitedEngagement => .engagement

end ActionKind

def Effect.changesVerdict : Effect → Bool
  | .decided | .filledMedia | .filledLabelInterstitial | .filledEngagement
  | .addedEngagementReason => true
  | _ => false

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

/-- Keep only the buckets at or below `b` (`relied_on_by`'s loop). -/
def keep (d : Defaults) (b : Bucket) : Defaults where
  withholding := d.withholding
  media := if Bucket.media.rank ≤ b.rank then d.media else 0
  engagement := if Bucket.engagement.rank ≤ b.rank then d.engagement else 0

def all (d : Defaults) : Hydrators := d.withholding ||| d.media ||| d.engagement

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

/-- `Contribution` (`rule_spec.rs:426`). -/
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

/-- `Decision` (`engine.rs:235`). `LimitedEngagement` is modeled as its list
of reasons. -/
structure Decision where
  labelInterstitial : Option (Decided P.L) := none
  media : Option (Decided P.M) := none
  engagement : Option (Decided (List P.R)) := none
  defaults : Defaults := {}

/-- One wired rule (`Wired`, `engine.rs:28`) paired with the context it runs in. -/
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

/-- `Folded` (`engine.rs:120`), plus the experiments exposed along the way. -/
structure Folded where
  decision : Decision P := {}
  terminal : Option (Verdict P) := none
  exposed : List Nat := []

/-- One row of the "why" trace (`Observer::row`). -/
structure TraceRow where
  name : String
  truth : Truth
  effect : Effect
  kind : ActionKind
  defaultsAdmitted : Hydrators

inductive Evaluation where
  | complete (verdict : Verdict P) (failOpenDefaults : Hydrators)
  /-- `Evaluation::Partial`: a must-have hydrator failed. -/
  | incomplete (verdict : Verdict P) (failOpenDefaults : Hydrators)

variable {P} {Leaf : Type}

def Decision.filled (d : Decision P) : Filled :=
  ⟨d.labelInterstitial.isSome, d.media.isSome, d.engagement.isSome⟩

/-- `LimitedEngagement::add` (`models/verdict.rs:212`). -/
def addReason (rs : List P.R) (r : P.R) : List P.R × Bool :=
  if r ∈ rs then (rs, false) else (rs ++ [r], true)

structure StepOut (P : Payloads) where
  terminal : Option (Verdict P)
  effect : Effect
  reads : Hydrators
  decision : Decision P

/-- `Decision::step` (`engine.rs:252-313`). -/
def Decision.step (d : Decision P) (id : Nat) (name : String) (kind : ActionKind)
    (truth : Truth) (contribution : Option (Contribution P)) : StepOut P :=
  let filled := d.filled
  let reads := match truth with
    | .unknown _ failed => if kind.admitsDefaults filled then failed else 0
    | _ => 0
  let d := { d with defaults := d.defaults.admit kind.bucket reads }
  if !truth.resolvesTrue then ⟨none, .didNotApply, reads, d⟩
  else match kind.keptBy filled with
  | some effect => ⟨none, effect, reads, d⟩
  | none =>
    match contribution with
    | none => ⟨none, .didNotApply, reads, d⟩
    | some (.withholding w) => ⟨some (.withheld ⟨w, id, name⟩), .decided, reads, d⟩
    | some (.notice n) => ⟨some (.fosnr ⟨n, id, name⟩), .decided, reads, d⟩
    | some (.labelInterstitial l) =>
      ⟨none, .filledLabelInterstitial, reads, { d with labelInterstitial := some ⟨l, id, name⟩ }⟩
    | some (.media m) => ⟨none, .filledMedia, reads, { d with media := some ⟨m, id, name⟩ }⟩
    | some (.engagement r) =>
      match d.engagement with
      | none => ⟨none, .filledEngagement, reads, { d with engagement := some ⟨[r], id, name⟩ }⟩
      | some lim =>
        let (rs, added) := addReason lim.value r
        ⟨none, if added then .addedEngagementReason else .duplicateEngagementReason, reads,
          { d with engagement := some { lim with value := rs } }⟩

/-- `Decision::finish` (`engine.rs:314`). -/
def Decision.finish (d : Decision P) : Verdict P :=
  .shown d.labelInterstitial d.media d.engagement

/-- A rule's truth under `NoTrace` (`observed.rs:173-187`): skip `when` if the
audience is `False`. The Rust leaf fast paths agree with `evalFast` on leaves. -/
def Row.truthFast (r : Row P Leaf) : Truth :=
  let audience := evalFast r.σ r.audience
  if audience = .ff then audience else audience.and (evalFast r.σ r.when)

/-- A rule's truth under the tracing observer (`observed.rs:162-172`). -/
def Row.truthTotal (r : Row P Leaf) : Truth :=
  (evalTotal r.σ r.audience).and (evalTotal r.σ r.when)

/-- The body of `fold_from`'s loop for a rule seen before any terminal verdict
(`engine.rs:154-185`). It runs `step` on a throwaway copy when the rule's
experiment does not apply, and records exposures. Returns the new state, the
effect and the defaults admitted for the trace row. -/
def advance (applies : Nat → Bool) (r : Row P Leaf) (truth : Truth)
    (contribution : Option (Contribution P)) (s : Folded P) : Folded P × Effect × Hydrators :=
  let skipped := match r.experiment with
    | some e => !applies e
    | none => false
  let out := s.decision.step r.id r.name r.kind truth contribution
  let exposes := out.effect.changesVerdict || out.reads != 0
  let exposed := match r.experiment with
    | some e => if exposes then s.exposed ++ [e] else s.exposed
    | none => s.exposed
  if skipped then
    ({ s with exposed }, if exposes then .skippedByExperiment else out.effect, 0)
  else
    ({ decision := out.decision, terminal := out.terminal.or s.terminal, exposed },
      out.effect, out.reads)

/-- `fold_from` under `NoTrace`. Stop at the first terminal verdict, skip
rules that evaluate to `False`, and only complete an action that can take
effect (`engine.rs:142-153`). -/
def foldFast (applies : Nat → Bool) : List (Row P Leaf) → Folded P → Folded P
  | [], s => s
  | r :: rs, s =>
    if s.terminal.isSome then s
    else
      let truth := r.truthFast
      if truth = .ff then foldFast applies rs s
      else
        let contribution :=
          if truth.resolvesTrue && (r.kind.keptBy s.decision.filled).isNone then r.complete
          else none
        foldFast applies rs (advance applies r truth contribution s).1

/-- `fold_from` under the tracing observer. Visit every rule and emit a trace
row for each; rules after the terminal verdict get `AfterTerminal`. -/
def foldTotal (applies : Nat → Bool) : List (Row P Leaf) → Folded P → Folded P × List TraceRow
  | [], s => (s, [])
  | r :: rs, s =>
    let truth := r.truthTotal
    if s.terminal.isSome then
      let rest := foldTotal applies rs s
      (rest.1, ⟨r.name, truth, .afterTerminal, r.kind, 0⟩ :: rest.2)
    else
      let contribution := if truth.resolvesTrue then r.complete else none
      let step := advance applies r truth contribution s
      let rest := foldTotal applies rs step.1
      (rest.1, ⟨r.name, truth, step.2.1, r.kind, step.2.2⟩ :: rest.2)

/-- `Defaults::relied_on_by` (`action_kind.rs:171`). -/
def Defaults.reliedOnBy (d : Defaults) : Verdict P → Defaults
  | .withheld dec => d.keep (P.wKind dec.value).bucket
  | .fosnr dec => d.keep (P.nKind dec.value).bucket
  | .shown .. => d

/-- `finish` (`engine.rs:200-232`). `failed` is the context's failed
hydrators, and `hasMustHave` tells whether any of them is must-have. -/
def finish (hasMustHave : Hydrators → Bool) (failed : Hydrators) (s : Folded P) : Evaluation P :=
  let verdict := s.terminal.getD s.decision.finish
  let failOpenDefaults := (s.decision.defaults.reliedOnBy verdict).all
  if hasMustHave failed then .incomplete verdict failOpenDefaults
  else .complete verdict failOpenDefaults

/-- `Policy::gated` (`engine.rs:60-64`): rules run in descending severity.
`sort_by_key` is stable, and so is `List.mergeSort`. -/
def gated (rows : List (Row P Leaf)) : List (Row P Leaf) :=
  rows.mergeSort fun a b => decide (b.kind.severity ≤ a.kind.severity)

/-- `PostPolicy::fold_post` under `NoTrace` (`engine.rs:371-399`): user rules,
then post rules unless the user rules already reached a verdict. -/
def evaluateFast (applies : Nat → Bool) (hasMustHave : Hydrators → Bool) (failed : Hydrators)
    (user post : List (Row P Leaf)) : Evaluation P :=
  let u := foldFast applies (gated user) {}
  let folded := if u.terminal.isSome then u else foldFast applies (gated post) u
  finish hasMustHave failed folded

/-- `PostPolicy::fold_post` under the tracing observer. Returns the
evaluation and the trace rows the "why" tool renders. -/
def evaluateTotal (applies : Nat → Bool) (hasMustHave : Hydrators → Bool) (failed : Hydrators)
    (user post : List (Row P Leaf)) : Evaluation P × List TraceRow :=
  let u := foldTotal applies (gated user) {}
  let p := foldTotal applies (gated post) u.1
  (finish hasMustHave failed p.1, u.2 ++ p.2)

end XFormalize.Visibility
