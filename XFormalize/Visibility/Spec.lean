import XFormalize.Visibility.Claims

/-!
# Named rules and a checkable extension relation

`Tables.lean` (generated) lists every level's rules by name and action kind.
To apply the engine theorems to those tables, a level's rows are obtained by
interpreting each named rule in the current request: `inst : RuleSpec → Row`.
The same interpretation is used for every level, because both levels see the
same viewer, post and hydrated data.

`extendsByDrops` is an executable check that one list of named rules is
another with drops inserted, none of them in a given list. `extendsByDrops_sound`
turns a successful check into `DropExtension` for any interpretation that
respects action kinds.
-/

namespace XFormalize.Visibility

/-- A rule as wired in `levels.rs`: its constant name and its action kind. -/
structure RuleSpec where
  name : String
  kind : ActionKind
  deriving DecidableEq, Repr

/-- Is `rec` the list `home` with rules of kind `drop` inserted, none of them
in `old`? Greedy: a rule that matches the next home rule is taken as that
rule. -/
def extendsByDrops (old : List RuleSpec) : List RuleSpec → List RuleSpec → Bool
  | [], rec => rec.all (fun r => r.kind == .drop && r ∉ old)
  | _ :: _, [] => false
  | h :: hs, r :: rs =>
    if h = r then extendsByDrops old hs rs
    else r.kind == .drop && r ∉ old && extendsByDrops old (h :: hs) rs

variable {P : Payloads} {Leaf : Type}

/-- An interpretation of named rules respects kinds. A drop always completes
to a withholding (`rule_spec.rs:467-469`), whatever the context. -/
structure RespectsKinds (inst : RuleSpec → Row P Leaf) : Prop where
  kind : ∀ s, (inst s).kind = s.kind
  drop : ∀ s, s.kind = .drop → ∃ w, (inst s).complete = some (.withholding w)

/-- A successful check gives a `DropExtension` whose inserted rows are
interpretations of drops in `rec` outside `old`. -/
theorem extendsByDrops_sound {inst : RuleSpec → Row P Leaf} (hi : RespectsKinds inst)
    {old : List RuleSpec} {E : Row P Leaf → Prop} :
    ∀ (home rec : List RuleSpec), (∀ s ∈ rec, s.kind = .drop → s ∉ old → E (inst s)) →
      extendsByDrops old home rec = true → DropExtension E (home.map inst) (rec.map inst)
  | [], [], _, _ => .nil
  | [], r :: rs, hE, h => by
    simp only [extendsByDrops, List.all_cons, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h
    exact .extra (inst r) ((hi.kind r).trans h.1.1) (hi.drop r h.1.1)
      (hE r List.mem_cons_self h.1.1 h.1.2)
      (extendsByDrops_sound hi [] rs (fun s hs => hE s (List.mem_cons_of_mem r hs))
        (by simpa [extendsByDrops] using h.2))
  | _ :: _, [], _, h => by simp [extendsByDrops] at h
  | x :: xs, r :: rs, hE, h => by
    have hE' : ∀ s ∈ rs, s.kind = .drop → s ∉ old → E (inst s) :=
      fun s hs => hE s (List.mem_cons_of_mem r hs)
    simp only [extendsByDrops] at h
    split at h
    · next hxr =>
      subst hxr
      exact .keep (inst x) (extendsByDrops_sound hi xs rs hE' h)
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      exact .extra (inst r) ((hi.kind r).trans h.1.1) (hi.drop r h.1.1)
        (hE r List.mem_cons_self h.1.1 h.1.2) (extendsByDrops_sound hi (x :: xs) rs hE' h.2)

end XFormalize.Visibility
