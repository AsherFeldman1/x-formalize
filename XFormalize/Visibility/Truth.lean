/-!
# Three-valued rule logic

Transcribes `Truth` (`visibility-filtering/rules/rule_spec.rs:514-580`) and
the condition evaluator (`visibility-filtering/rules/rule_spec/observed.rs:77-190`),
x-algorithm @ c0101e4.

Rule conditions are data in the Rust code (`RuleCond`), so they are deeply
embedded here as `Cond`. Leaf predicates read hydrated data and stay abstract
as `σ : Leaf → Truth`.

The evaluator has two modes, picked by the observer's `TOTAL` constant.
`NoTrace` (serving) short-circuits on an absorbing child. The tracing observer
behind the "why" tool evaluates every child. Both are transcribed separately,
and `evalFast_eq_evalTotal` proves they agree.
-/

namespace XFormalize.Visibility

/-- A set of hydrators. A `u64` bitset in Rust (`hydration/hydrator.rs:75`). -/
abbrev Hydrators := Nat

inductive Truth where
  | tt
  | ff
  /-- Data the predicate needed failed to load. `default` is the fallback
  answer, and `failed` records which hydrators failed. -/
  | unknown (default : Bool) (failed : Hydrators)
  deriving DecidableEq, Repr

namespace Truth

def resolvesTrue : Truth → Bool
  | tt => true
  | unknown true _ => true
  | _ => false

def and : Truth → Truth → Truth
  | ff, _ => ff
  | _, ff => ff
  | tt, o => o
  | o, tt => o
  | unknown a x, unknown b y => unknown (a && b) (x ||| y)

def or : Truth → Truth → Truth
  | tt, _ => tt
  | _, tt => tt
  | ff, o => o
  | o, ff => o
  | unknown a x, unknown b y => unknown (a || b) (x ||| y)

def not : Truth → Truth
  | tt => ff
  | ff => tt
  | unknown d f => unknown (!d) f

end Truth

/-- `RuleCond` (`rules/rule_spec/rule.rs`). -/
inductive Cond (Leaf : Type) where
  | leaf (l : Leaf)
  | all (cs : List (Cond Leaf))
  | any (cs : List (Cond Leaf))
  | not (c : Cond Leaf)
  | named (name : String) (c : Cond Leaf)

/-- `All` combines with `and` starting from `True`, and `False` absorbs it.
`Any` is the dual (`observed.rs:93-110`). -/
def combine (isAll : Bool) : Truth → Truth → Truth := if isAll then Truth.and else Truth.or
def identity (isAll : Bool) : Truth := if isAll then .tt else .ff
def absorbing (isAll : Bool) : Truth := if isAll then .ff else .tt

variable {Leaf : Type}

mutual
/-- `evaluate` under the tracing observer (`O::TOTAL = true`). Every child is
evaluated. -/
def evalTotal (σ : Leaf → Truth) : Cond Leaf → Truth
  | .leaf l => σ l
  | .all cs => groupTotal σ true (identity true) cs
  | .any cs => groupTotal σ false (identity false) cs
  | .not c => (evalTotal σ c).not
  | .named _ c => evalTotal σ c

/-- `group` with `O::TOTAL = true`: fold `combine` over every child. -/
def groupTotal (σ : Leaf → Truth) (isAll : Bool) (acc : Truth) : List (Cond Leaf) → Truth
  | [] => acc
  | c :: cs => groupTotal σ isAll (combine isAll acc (evalTotal σ c)) cs
end

mutual
/-- `evaluate` under `NoTrace` (`O::TOTAL = false`). -/
def evalFast (σ : Leaf → Truth) : Cond Leaf → Truth
  | .leaf l => σ l
  | .all cs => groupFast σ true (identity true) cs
  | .any cs => groupFast σ false (identity false) cs
  | .not c => (evalFast σ c).not
  | .named _ c => evalFast σ c

/-- `group` with `O::TOTAL = false`: return the first absorbing answer
(`observed.rs:145-147`). The Rust leaf fast paths (`observed.rs:126-127`) call
`truth_of` directly, which is what `evalFast` does on a leaf. -/
def groupFast (σ : Leaf → Truth) (isAll : Bool) (acc : Truth) : List (Cond Leaf) → Truth
  | [] => acc
  | c :: cs =>
    let a := evalFast σ c
    if a = absorbing isAll then a else groupFast σ isAll (combine isAll acc a) cs
end

theorem combine_absorbing_right (b : Bool) (x : Truth) :
    combine b x (absorbing b) = absorbing b := by
  cases b <;> cases x <;> rfl

theorem combine_absorbing_left (b : Bool) (x : Truth) :
    combine b (absorbing b) x = absorbing b := by
  cases b <;> cases x <;> rfl

theorem groupTotal_absorbing (σ : Leaf → Truth) (b : Bool) :
    ∀ cs : List (Cond Leaf), groupTotal σ b (absorbing b) cs = absorbing b
  | [] => rfl
  | c :: cs => by
    simp only [groupTotal, combine_absorbing_left]
    exact groupTotal_absorbing σ b cs

mutual
/-- Short-circuit evaluation agrees with full evaluation. -/
theorem evalFast_eq_evalTotal (σ : Leaf → Truth) : ∀ c : Cond Leaf, evalFast σ c = evalTotal σ c
  | .leaf _ => rfl
  | .all cs => by simp only [evalFast, evalTotal]; exact groupFast_eq_groupTotal σ true _ cs
  | .any cs => by simp only [evalFast, evalTotal]; exact groupFast_eq_groupTotal σ false _ cs
  | .not c => by simp only [evalFast, evalTotal, evalFast_eq_evalTotal σ c]
  | .named _ c => by simp only [evalFast, evalTotal]; exact evalFast_eq_evalTotal σ c

theorem groupFast_eq_groupTotal (σ : Leaf → Truth) (b : Bool) :
    ∀ (acc : Truth) (cs : List (Cond Leaf)), groupFast σ b acc cs = groupTotal σ b acc cs
  | _, [] => rfl
  | acc, c :: cs => by
    simp only [groupFast, groupTotal, evalFast_eq_evalTotal σ c]
    split
    · next h => rw [h, combine_absorbing_right, groupTotal_absorbing]
    · exact groupFast_eq_groupTotal σ b _ cs
end

end XFormalize.Visibility
