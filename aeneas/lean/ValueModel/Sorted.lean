import ValueModel.Batch

/-!
# The insertion sort sorts

`insSort lt s` lists the indices of `s` best first: every index comes before
every index with a lower value. This holds for any comparison `lt` that agrees
with a total preorder `le` (`lt a b` means `a < b`, and `¬ lt a b` means
`b ≤ a`); both comparisons the scorer uses qualify (`descending_ltb`,
`descending_totalLt`).
-/

open Aeneas Aeneas.Std Result

namespace value_model

variable {R : Type} (le : R → R → Prop) (lt : R → R → Bool) (s : List R) (d : R)

/-- Indices listed best first. -/
def Descending (o : List Nat) : Prop :=
  o.Pairwise fun a b => le (s.getD b d) (s.getD a d)

variable {le lt s d}

theorem getD_default {a : Nat} (x y : R) (h : a < s.length) : s.getD a x = s.getD a y := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem insertPos_spec
    (le_trans : ∀ {a b c}, le a b → le b c → le a c)
    (lt_le : ∀ a b, lt a b = true → le a b) (nlt_le : ∀ a b, lt a b = false → le b a)
    {o : List Nat} (hs : Descending le s d o) (hb : ∀ a ∈ o, a < s.length) (x : R) :
    ∀ n, n ≤ o.length → (∀ b ∈ o.drop n, lt (s.getD b d) x = true) →
      let p := insertPos lt s o x n
      p ≤ n ∧ (∀ a ∈ o.take p, le x (s.getD a d)) ∧ (∀ b ∈ o.drop p, lt (s.getD b d) x = true) := by
  intro n
  induction n with
  | zero => intro _ h; simpa [insertPos] using h
  | succ m ih =>
    intro hn h
    have hm : m < o.length := by omega
    have hget : o.getD m 0 = o[m] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]
    have hval : s.getD (o.getD m 0) x = s.getD o[m] d := by
      rw [hget]; exact getD_default _ _ (hb _ (List.getElem_mem _))
    have hsplit : o = o.take m ++ o[m] :: o.drop (m + 1) := by
      conv_lhs => rw [← List.take_append_drop m o]
      rw [List.drop_eq_getElem_cons hm]
    simp only [insertPos, hval]
    cases hc : lt (s.getD o[m] d) x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨le_rfl, ?_, h⟩
      have hx := nlt_le _ _ hc
      intro a ha
      rw [List.take_add_one, List.getElem?_eq_getElem hm] at ha
      simp only [Option.toList_some, List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · have hp : Descending le s d (o.take m ++ o[m] :: o.drop (m + 1)) := hsplit ▸ hs
        rw [Descending, List.pairwise_append] at hp
        exact le_trans hx (hp.2.2 a ha o[m] (List.mem_cons_self))
      · exact hx
    · simp only [↓reduceIte]
      have := ih (by omega) (by
        intro b hb'
        rw [List.drop_eq_getElem_cons hm] at hb'
        rcases List.mem_cons.1 hb' with rfl | hb'
        · exact hc
        · exact h b hb')
      exact ⟨by omega, this.2⟩

theorem insertIdx_descending
    (le_trans : ∀ {a b c}, le a b → le b c → le a c)
    (lt_le : ∀ a b, lt a b = true → le a b) (nlt_le : ∀ a b, lt a b = false → le b a)
    {o : List Nat} (hs : Descending le s d o) (hb : ∀ a ∈ o, a < s.length)
    (i : Nat) (hi : i < s.length) :
    Descending le s d (insertIdx lt s o (s.getD i d) i) := by
  obtain ⟨-, hbefore, hafter⟩ :=
    insertPos_spec (le := le) (lt := lt) le_trans lt_le nlt_le hs hb (s.getD i d) o.length le_rfl (by simp)
  have ho : Descending le s d (o.take (insertPos lt s o (s.getD i d) o.length) ++
      o.drop (insertPos lt s o (s.getD i d) o.length)) := by
    rw [List.take_append_drop]; exact hs
  rw [Descending, List.pairwise_append] at ho
  unfold insertIdx Descending
  rw [List.pairwise_append, List.pairwise_cons]
  refine ⟨ho.1, ⟨fun b hb' => lt_le _ _ (hafter b hb'), ho.2.1⟩, ?_⟩
  intro a ha b hb'
  rcases List.mem_cons.1 hb' with rfl | hb'
  · exact hbefore a ha
  · exact ho.2.2 a ha b hb'

theorem insSort_descending
    (le_refl : ∀ a, le a a) (le_trans : ∀ {a b c}, le a b → le b c → le a c)
    (lt_le : ∀ a b, lt a b = true → le a b) (nlt_le : ∀ a b, lt a b = false → le b a) :
    Descending le s d (insSort lt s) := by
  rw [← sortPrefix_length]
  suffices ∀ n, n ≤ s.length → Descending le s d (sortPrefix lt s n) from this _ le_rfl
  intro n
  induction n with
  | zero => intro _; simp [sortPrefix, Descending]
  | succ n ih =>
    intro hn
    rw [sortPrefix_succ lt s n (by omega)]
    have hx : s[n]'(by omega) = s.getD n d := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show n < s.length by omega)]
    rw [hx]
    have hlt : n < s.length := by omega
    exact insertIdx_descending (le := le) le_trans lt_le nlt_le (ih (by omega))
      (fun a ha => by have := (sortPrefix_spec lt s n (Nat.le_of_lt hlt)).2 a ha; omega) n hlt

theorem Laws.ltb_le {I : Real R} (L : Laws I) (a b : R) (h : L.ltb a b = true) : L.le a b :=
  (L.le_total a b).resolve_right ((L.ltb_iff a b).1 h)

theorem Laws.not_ltb_le {I : Real R} (L : Laws I) (a b : R) (h : L.ltb a b = false) : L.le b a := by
  by_contra h'
  have := (L.ltb_iff a b).2 h'
  simp [this] at h

/-- The diversity order (`total = false`) is best first. -/
theorem descending_ltb {I : Real R} (L : Laws I) (s : List R) (d : R) :
    Descending L.le s d (insSort L.ltb s) :=
  insSort_descending L.le_refl L.le_trans L.ltb_le L.not_ltb_le

/-- The cold-start order (`total = true`) is best first. -/
theorem descending_totalLt {I : Real R} (L : Laws I) (s : List R) (d : R) :
    Descending L.le s d (insSort L.totalLt s) :=
  insSort_descending L.le_refl L.le_trans L.total_lt_le L.not_total_lt_le

end value_model
