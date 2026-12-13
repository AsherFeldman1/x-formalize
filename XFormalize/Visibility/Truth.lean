/-!
# Three-valued rule logic

Transcribes `Truth` (`visibility-filtering/rules/rule_spec.rs:517-586`) and
the condition evaluator (`visibility-filtering/rules/rule_spec/observed.rs`),
x-algorithm @ 0045f53.

Rule conditions are data in the Rust code (`RuleCond`), so they are deeply
embedded here as `Cond`. Leaf predicates read hydrated data and stay abstract
as `σ : Leaf → Truth`.
-/

namespace XFormalize.Visibility

/-- A set of hydrators. A `u64` bitset in Rust (`hydration/hydrator.rs:79`). -/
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
`Any` is the dual (`observed.rs:9-10`). -/
def combine (isAll : Bool) : Truth → Truth → Truth := if isAll then Truth.and else Truth.or
def identity (isAll : Bool) : Truth := if isAll then .tt else .ff
def absorbing (isAll : Bool) : Truth := if isAll then .ff else .tt

variable {Leaf : Type}

mutual
/-- `evaluate` (`observed.rs:5-14`). -/
def evalFast (σ : Leaf → Truth) : Cond Leaf → Truth
  | .leaf l => σ l
  | .all cs => groupFast σ true (identity true) cs
  | .any cs => groupFast σ false (identity false) cs
  | .not c => (evalFast σ c).not
  | .named _ c => evalFast σ c

/-- `group` (`observed.rs:16-38`): return the first absorbing answer. The
leaf fast paths (`observed.rs:27-28`) call `truth_of` directly, which is what
`evalFast` does on a leaf and on its negation. -/
def groupFast (σ : Leaf → Truth) (isAll : Bool) (acc : Truth) : List (Cond Leaf) → Truth
  | [] => acc
  | c :: cs =>
    let a := evalFast σ c
    if a = absorbing isAll then a else groupFast σ isAll (combine isAll acc a) cs
end

end XFormalize.Visibility
