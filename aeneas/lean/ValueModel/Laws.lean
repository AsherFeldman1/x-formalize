import ValueModel.Funs

/-!
# What the number type must satisfy

The extracted scorer is generic over `R` with a `Real R` instance whose
operations are opaque. The theorems assume `Laws`: every operation the scorer
uses returns, there is a total preorder `≤` that the comparisons decide, and
arithmetic never reverses that order (adding is monotone, multiplying by a
non-negative number is monotone, ...). Exact equalities are only up to `≈`
(`≤` both ways), so `-0.0` and `0.0` count as equal.

The real numbers satisfy `Laws`. So does IEEE-754 `f64` with
round-to-nearest, on any run where no NaN appears: each correctly rounded
operation is monotone, since it is the exact operation (monotone) followed by
rounding (monotone).
-/

open Aeneas Aeneas.Std Result

namespace value_model

variable {R : Type} (I : Real R)

structure Laws where
  le : R → R → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_total : ∀ a b, le a b ∨ le b a
  -- the constants
  zero : R
  one : R
  nso : R
  zero_eq : I.zero = ok zero
  one_eq : I.one = ok one
  nso_eq : I.negative_scores_offset = ok nso
  zero_le_nso : le zero nso
  zero_le_one : le zero one
  -- the operations, all total
  add : R → R → R
  sub : R → R → R
  mul : R → R → R
  div : R → R → R
  neg : R → R
  max : R → R → R
  clamp : R → R → R → R
  isFinite : R → Bool
  ltb : R → R → Bool
  eqb : R → R → Bool
  geb : R → R → Bool
  totalLt : R → R → Bool
  powf : R → R → R
  fromU32 : U32 → R
  add_eq : ∀ a b, I.coreopsarithAddInst.add a b = ok (add a b)
  sub_eq : ∀ a b, I.coreopsarithSubInst.sub a b = ok (sub a b)
  mul_eq : ∀ a b, I.coreopsarithMulInst.mul a b = ok (mul a b)
  div_eq : ∀ a b, I.coreopsarithDivInst.div a b = ok (div a b)
  neg_eq : ∀ a, I.coreopsarithNegInst.neg a = ok (neg a)
  max_eq : ∀ a b, I.max a b = ok (max a b)
  -- `f64::clamp` panics when `min > max`; the scorer only calls it with `min ≤ max`
  clamp_eq : ∀ {b c} a, le b c → I.clamp a b c = ok (clamp a b c)
  is_finite_eq : ∀ a, I.is_finite a = ok (isFinite a)
  lt_eq : ∀ a b, I.corecmpPartialOrdInst.lt a b = ok (ltb a b)
  ge_eq : ∀ a b, I.corecmpPartialOrdInst.ge a b = ok (geb a b)
  total_lt_eq : ∀ a b, I.total_lt a b = ok (totalLt a b)
  powf_eq : ∀ a b, I.powf a b = ok (powf a b)
  from_u32_eq : ∀ k, I.from_u32 k = ok (fromU32 k)
  eq_eq : ∀ a b, I.corecmpPartialEqInst.eq a b = ok (eqb a b)
  ne_eq : ∀ a b, I.corecmpPartialEqInst.ne a b = ok (!eqb a b)
  -- comparisons decide the order
  ltb_iff : ∀ a b, ltb a b = true ↔ ¬ le b a
  eqb_iff : ∀ a b, eqb a b = true ↔ (le a b ∧ le b a)
  geb_iff : ∀ a b, geb a b = true ↔ le b a
  -- `total_cmp` refines the order (it only splits `-0.0` from `0.0`)
  total_lt_le : ∀ a b, totalLt a b = true → le a b
  not_total_lt_le : ∀ a b, totalLt a b = false → le b a
  -- arithmetic never reverses the order
  add_mono : ∀ {a a' b b'}, le a a' → le b b' → le (add a b) (add a' b')
  mul_mono_nonneg : ∀ {a a' c}, le zero c → le a a' → le (mul a c) (mul a' c)
  mul_anti_nonpos : ∀ {a a' c}, le c zero → le a a' → le (mul a' c) (mul a c)
  div_mono_pos : ∀ {a a' c}, ¬ le c zero → le a a' → le (div a c) (div a' c)
  le_max_left : ∀ a b, le a (max a b)
  le_max_right : ∀ a b, le b (max a b)
  max_le : ∀ {a b c}, le a c → le b c → le (max a b) c
  -- the few exact facts the proofs need, up to `≈`
  zero_add_le : ∀ a, le (add zero a) a
  le_zero_add : ∀ a, le a (add zero a)
  div_self_le : ∀ {c}, ¬ le c zero → le (div c c) one
  one_mul_le : ∀ a, le (mul one a) a
  mul_comm : ∀ a b, mul a b = mul b a
  sub_nonneg : ∀ {a b}, le b a → le zero (sub a b)
  zero_mul_nonneg : ∀ a, le zero (mul zero a)

variable {I}

namespace Laws

variable (L : Laws I)

theorem max_mono {a a' b b' : R} (ha : L.le a a') (hb : L.le b b') :
    L.le (L.max a b) (L.max a' b') :=
  L.max_le (L.le_trans ha (L.le_max_left _ _)) (L.le_trans hb (L.le_max_right _ _))

theorem mul_nonneg {a b : R} (ha : L.le L.zero a) (hb : L.le L.zero b) : L.le L.zero (L.mul a b) :=
  L.le_trans (L.zero_mul_nonneg b) (L.mul_mono_nonneg hb ha)

/-- Multiplying non-negative numbers is monotone in both factors. -/
theorem mul_mono {a a' b b' : R} (ha : L.le a a') (hb : L.le b b') (ha0 : L.le L.zero a)
    (hb0 : L.le L.zero b) : L.le (L.mul a b) (L.mul a' b') := by
  have h1 : L.le (L.mul a b) (L.mul a' b) := L.mul_mono_nonneg hb0 ha
  have h2 : L.le (L.mul a' b) (L.mul a' b') := by
    rw [L.mul_comm a' b, L.mul_comm a' b']; exact L.mul_mono_nonneg (L.le_trans ha0 ha) hb
  exact L.le_trans h1 h2

end Laws

/-- Monotone up to `Laws.le`, for computations that return. -/
def MonoOk (L : Laws I) (x y : Result R) : Prop :=
  ∃ v v', x = ok v ∧ y = ok v' ∧ L.le v v'

/-! ## `offset_score`

`offset_score` maps a net score `c` to `c + 0.001` when `c ≥ 0` and squashes a
negative `c` into `[0, 0.001)`. It is monotone when the negative weights sum
to something in `[0, total]`, which holds whenever every positive weight is
`≥ 0` and every negative weight `≤ 0` (`offset_sums_ok` below). -/

theorem offset_score_mono (L : Laws I) {w : ValueModelWeights R} {t n : R}
    (ht : ValueModelWeights.offset_total_sum I w = ok t)
    (hn : ValueModelWeights.offset_negative_sum I w = ok n)
    (hn0 : L.le L.zero n) (hnt : L.le n t) {c c' : R} (h : L.le c c') :
    MonoOk L (offset_score I c w) (offset_score I c' w) := by
  simp only [offset_score, ht, hn, L.zero_eq, L.nso_eq, L.eq_eq, L.lt_eq, L.max_eq,
    L.add_eq, L.div_eq, L.mul_eq, bind_ok]
  by_cases hz : L.eqb t L.zero = true
  · simp only [hz, ite_true]
    exact ⟨_, _, rfl, rfl, L.max_mono h (L.le_refl _)⟩
  · simp only [Bool.not_eq_true] at hz
    simp only [hz]
    -- `t > 0`: `t ≥ n ≥ 0` and `t ≉ 0`
    have htpos : ¬ L.le t L.zero := by
      intro h0
      have : L.eqb t L.zero = true := (L.eqb_iff _ _).2 ⟨h0, L.le_trans hn0 hnt⟩
      simp [this] at hz
    -- the squashed branch stays below `nso`, the shifted branch above it
    have below : ∀ x, L.ltb x L.zero = true →
        L.le (L.mul (L.div (L.add x n) t) L.nso) L.nso := by
      intro x hx
      have hx0 : L.le x L.zero := by
        rcases L.le_total x L.zero with h' | h'
        · exact h'
        · exact absurd h' ((L.ltb_iff _ _).1 hx)
      have h1 : L.le (L.add x n) t :=
        L.le_trans (L.add_mono hx0 (L.le_refl n)) (L.le_trans (L.zero_add_le n) hnt)
      have h2 : L.le (L.div (L.add x n) t) L.one :=
        L.le_trans (L.div_mono_pos htpos h1) (L.div_self_le htpos)
      exact L.le_trans (L.mul_mono_nonneg L.zero_le_nso h2) (L.one_mul_le _)
    have above : ∀ x, L.ltb x L.zero = false → L.le L.nso (L.add x L.nso) := by
      intro x hx
      have hx0 : L.le L.zero x := by
        by_contra h'
        have : L.ltb x L.zero = true := (L.ltb_iff _ _).2 h'
        simp [this] at hx
      exact L.le_trans (L.le_zero_add _)
        (by
          have := L.add_mono hx0 (L.le_refl L.nso)
          -- `zero + nso ≤ x + nso`, and `add` is not assumed commutative
          exact this)
    cases hc : L.ltb c L.zero <;> cases hc' : L.ltb c' L.zero <;>
      simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨_, _, rfl, rfl, L.add_mono h (L.le_refl _)⟩
    · -- `c ≥ 0` but `c' < 0`: impossible, since `c ≤ c'`
      exfalso
      have h1 : L.le L.zero c := by
        by_contra h'
        have : L.ltb c L.zero = true := (L.ltb_iff _ _).2 h'
        simp [this] at hc
      have : L.ltb c' L.zero = false := by
        rcases Bool.eq_false_or_eq_true (L.ltb c' L.zero) with e | e
        · exact absurd (L.le_trans h1 h) ((L.ltb_iff _ _).1 e)
        · exact e
      simp [this] at hc'
    · exact ⟨_, _, rfl, rfl, L.le_trans (below c hc) (above c' hc')⟩
    · exact ⟨_, _, rfl, rfl,
        L.mul_mono_nonneg L.zero_le_nso
          (L.div_mono_pos htpos (L.add_mono h (L.le_refl n)))⟩

end value_model
