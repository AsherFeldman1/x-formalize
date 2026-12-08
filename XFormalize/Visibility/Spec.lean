import XFormalize.Visibility.Claims

/-!
# Named rules and a checkable extension relation

`Tables.lean` (generated) lists every level's rules by name and action kind.
To apply the engine theorems to those tables, a level's rows are obtained by
interpreting each named rule in the current request: `inst : RuleSpec → Row`.
The same interpretation is used for every level, because both levels see the
same viewer, post and hydrated data.

`extendsByDrops` is an executable check that one list of named rules is
another with drops inserted. `extendsByDrops_sound` turns a successful check
into `DropExtension` for any interpretation that respects action kinds.
-/

namespace XFormalize.Visibility

/-- A rule as wired in `levels.rs`: its constant name and its action kind. -/
structure RuleSpec where
  name : String
  kind : ActionKind
  deriving DecidableEq, Repr

/-- Is `rec` the list `home` with rules of kind `drop` inserted? Greedy: a
rule that matches the next home rule is taken as that rule. -/
def extendsByDrops : List RuleSpec → List RuleSpec → Bool
  | [], rec => rec.all (·.kind == .drop)
  | _ :: _, [] => false
  | h :: hs, r :: rs =>
    if h = r then extendsByDrops hs rs
    else r.kind == .drop && extendsByDrops (h :: hs) rs

variable {P : Payloads} {Leaf : Type}

/-- An interpretation of named rules respects kinds. A drop always completes
to a withholding (`rule_spec.rs:463`), whatever the context. -/
structure RespectsKinds (inst : RuleSpec → Row P Leaf) : Prop where
  kind : ∀ s, (inst s).kind = s.kind
  drop : ∀ s, s.kind = .drop → ∃ w, (inst s).complete = some (.withholding w)

theorem extendsByDrops_sound {inst : RuleSpec → Row P Leaf} (hi : RespectsKinds inst) :
    ∀ (home rec : List RuleSpec), extendsByDrops home rec = true →
      DropExtension (home.map inst) (rec.map inst)
  | [], [], _ => .nil
  | [], r :: rs, h => by
    simp only [extendsByDrops, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    have hr : r.kind = .drop := h.1
    exact .extra (inst r) ((hi.kind r).trans hr) (hi.drop r hr)
      (extendsByDrops_sound hi [] rs (by simpa [extendsByDrops] using h.2))
  | _ :: _, [], h => by simp [extendsByDrops] at h
  | x :: xs, r :: rs, h => by
    simp only [extendsByDrops] at h
    split at h
    · next hxr =>
      subst hxr
      exact .keep (inst x) (extendsByDrops_sound hi xs rs h)
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact .extra (inst r) ((hi.kind r).trans h.1) (hi.drop r h.1)
        (extendsByDrops_sound hi (x :: xs) rs h.2)

end XFormalize.Visibility
