import ValueModel.Laws

/-!
# The batch step as list functions

`compute_value_scores` runs over the whole feed: the cold-start lift, author
diversity and the out-of-network discount. This file proves its extracted
loops equal plain list functions, starting with the stable insertion sort both
the lift and diversity use (`insSort`).
-/

open Aeneas Aeneas.Std Result WP

namespace value_model

variable {R : Type}

@[step]
theorem copy_loop_spec (scores : Slice R) (eff : alloc.vec.Vec R) (i : Usize)
    (hi : i.val ≤ scores.length) (he : eff.val = scores.val.take i.val) :
    apply_cold_start_decisions_loop scores eff i ⦃ r => r.val = scores.val ⦄ := by
  unfold apply_cold_start_decisions_loop
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec R × Usize) => scores.length - p.2.val)
    (fun p => p.2.val ≤ scores.length ∧ p.1.val = scores.val.take p.2.val)
  · rintro ⟨e, j⟩ ⟨hj, he⟩
    simp only at hj he
    unfold apply_cold_start_decisions_loop.body
    step*
    · refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [effective1_post, he, t_post, i2_post, List.take_succ_eq_append_getElem (by scalar_tac)]
    · have : j.val = scores.length := by scalar_tac
      rw [he, this]; exact List.take_length
  · exact ⟨hi, he⟩

/-! ## The insertion sort -/

section sort
variable (lt : R → R → Bool) (s : List R)

/-- Where the sort's inner loop stops: from `pos`, it walks left past every
index whose score is `lt` the new score `x`. -/
def insertPos (order : List Nat) (x : R) : Nat → Nat
  | 0 => 0
  | p + 1 => if lt (s.getD (order.getD p 0) x) x then insertPos order x p else p + 1

/-- One step: place index `i` (score `x`) into `order`. -/
def insertIdx (order : List Nat) (x : R) (i : Nat) : List Nat :=
  let p := insertPos lt s order x order.length
  order.take p ++ i :: order.drop p

/-- `indices_by_score_desc` as a list function: insert `0, 1, ...` in turn. -/
def insSort : List Nat :=
  ((s.zipIdx).foldl (fun order (xi : R × Nat) => insertIdx lt s order xi.1 xi.2) [])

end sort

section hole
variable {o : List Nat} {w : List Usize} {q : Nat} {j : Nat}

/-- Facts about a vector that is `o` with a hole at `q`. -/
theorem hole_length (hw : w.map (·.val) = o.take q ++ j :: o.drop q) (hq : q ≤ o.length) :
    w.length = o.length + 1 := by
  have := congrArg List.length hw
  simp only [List.length_map, List.length_append, List.length_take, List.length_cons,
    List.length_drop] at this
  omega

theorem hole_get (hw : w.map (·.val) = o.take q ++ j :: o.drop q) (hq : q ≤ o.length)
    (k : Nat) (hk : k < q) (hkw : k < w.length) : (w[k]).val = o[k]'(by omega) := by
  have h := congrArg (·[k]?) hw
  simp only [List.getElem?_map, List.getElem?_append_left (by simp; omega : k < (o.take q).length),
    List.getElem?_take, ite_eq_left_iff, hk, ↓reduceIte, List.getElem?_eq_getElem hkw,
    List.getElem?_eq_getElem (show k < o.length by omega), Option.map_some] at h
  exact Option.some.inj h

theorem hole_set (hw : w.map (·.val) = o.take q ++ j :: o.drop q) (hq : q ≤ o.length) (x : Usize) :
    (w.set q x).map (·.val) = o.take q ++ x.val :: o.drop q := by
  rw [List.map_set, hw, List.set_append_right _ _ (by simp)]
  simp [List.length_take, show q - min q o.length = 0 by omega]

theorem shift_eq (o : List Nat) (p : Nat) (hp : p < o.length) :
    o.take (p + 1) ++ o[p] :: o.drop (p + 1) = o.take p ++ o[p] :: o.drop p := by
  rw [List.take_succ_eq_append_getElem hp, List.drop_eq_getElem_cons hp]
  simp only [List.append_assoc, List.singleton_append]

end hole

theorem score_lt_eq {I : Real R} (L : Laws I) (a b : R) (total : Bool) :
    score_lt I a b total = ok (if total then L.totalLt a b else L.ltb a b) := by
  cases total <;> simp [score_lt, L.total_lt_eq, L.lt_eq]

theorem shift_loop_spec {I : Real R} (L : Laws I) (scores : Slice R) (total : Bool) (i : Usize)
    (order : List Nat) (v : alloc.vec.Vec Usize) (pos : Usize) (junk : Usize)
    (hi : i.val < scores.length) (hord : ∀ x ∈ order, x < scores.length)
    (hpos : pos.val ≤ order.length)
    (hv : v.val.map (·.val) = order.take pos.val ++ junk.val :: order.drop pos.val) :
    indices_by_score_desc_loop0_loop0 I scores total v i pos ⦃ r =>
      let p := insertPos (fun a b => if total then L.totalLt a b else L.ltb a b) scores.val
        order scores.val[i.val] pos.val
      r.2.val = p ∧ ∃ j : Usize, r.1.val.map (·.val) = order.take p ++ j.val :: order.drop p ⦄ := by
  have hlt := score_lt_eq L
  unfold indices_by_score_desc_loop0_loop0
  apply loop.spec_decr_nat (fun (q : alloc.vec.Vec Usize × Usize) => q.2.val)
    (fun q => q.2.val ≤ order.length ∧
      (∃ j : Usize, q.1.val.map (·.val) = order.take q.2.val ++ j.val :: order.drop q.2.val) ∧
      insertPos (fun a b => if total then L.totalLt a b else L.ltb a b) scores.val order
        scores.val[i.val] q.2.val =
      insertPos (fun a b => if total then L.totalLt a b else L.ltb a b) scores.val order
        scores.val[i.val] pos.val)
  · rintro ⟨w, q⟩ ⟨hq, ⟨j, hw⟩, hp⟩
    simp only at hq hw hp
    unfold indices_by_score_desc_loop0_loop0.body
    simp only [hlt]
    have hwl := hole_length hw hq
    -- the condition the loop tests at `q = p + 1`
    have hstep : ∀ p (hp : p + 1 = q.val) (b : Bool),
        (if total then L.totalLt (scores.val.getD (order.getD p 0) scores.val[i.val]) scores.val[i.val]
          else L.ltb (scores.val.getD (order.getD p 0) scores.val[i.val]) scores.val[i.val]) = b →
        insertPos (fun a b => if total then L.totalLt a b else L.ltb a b) scores.val order
          scores.val[i.val] q.val = if b then insertPos (fun a b => if total then L.totalLt a b
            else L.ltb a b) scores.val order scores.val[i.val] p else q.val := by
      intro p hp b hb
      rw [← hp, insertPos]; simp only [hb]
    step*
    · have hg := hole_get hw hq i1.val (by omega) (by omega)
      rw [i2_post, hg]; exact hord _ (List.getElem_mem _)
    · have hg := hole_get hw hq i1.val (by omega) (by omega)
      have hb : (if total = true then L.totalLt t t1 else L.ltb t t1) = true := by assumption
      refine ⟨by omega, ⟨i3, ?_⟩, ?_, by omega⟩
      · rw [index_mut_back_post, alloc.vec.Vec.set_val_eq, hole_set hw hq, i3_post, hg]
        have hq1 : q.val = i1.val + 1 := by omega
        simp only [hq1]
        exact shift_eq order i1.val (by omega)
      · rw [← hp, hstep i1.val (by omega) true ?_]; · rfl
        have hi2 : order.getD i1.val 0 = i2.val := by
          simp only [i2_post, hg, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (show i1.val < order.length by omega), Option.getD_some]
        have hcond : scores.val.getD (order.getD i1.val 0) scores.val[i.val] = t := by
          simp only [hi2, t_post, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
            (show i2.val < scores.val.length by
              rw [i2_post, hg]; exact hord _ (List.getElem_mem _)), Option.getD_some]
        rw [hcond, ← t1_post]; exact hb
    · have hg := hole_get hw hq i1.val (by omega) (by omega)
      have hb : ¬ (if total = true then L.totalLt t t1 else L.ltb t t1) = true := by assumption
      have he : insertPos (fun a b => if total then L.totalLt a b else L.ltb a b) scores.val order
          scores.val[i.val] q.val = q.val := by
        rw [hstep i1.val (by omega) false ?_]; · rfl
        rw [Bool.not_eq_true] at hb
        have hi2 : order.getD i1.val 0 = i2.val := by
          simp only [i2_post, hg, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (show i1.val < order.length by omega), Option.getD_some]
        have hcond : scores.val.getD (order.getD i1.val 0) scores.val[i.val] = t := by
          simp only [hi2, t_post, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
            (show i2.val < scores.val.length by
              rw [i2_post, hg]; exact hord _ (List.getElem_mem _)), Option.getD_some]
        rw [hcond, ← t1_post]; exact hb
      rw [← hp, he]; exact ⟨rfl, j, hw⟩
    · have h0 : q.val = 0 := by scalar_tac
      have he : insertPos (fun a b => if total then L.totalLt a b else L.ltb a b) scores.val order
          scores.val[i.val] q.val = q.val := by rw [h0]; rfl
      rw [← hp, he]; exact ⟨rfl, j, hw⟩
  · exact ⟨hpos, ⟨junk, hv⟩, rfl⟩

/-- The sort after the first `n` indices. -/
def sortPrefix (lt : R → R → Bool) (s : List R) (n : Nat) : List Nat :=
  ((s.zipIdx.take n).foldl (fun order (xi : R × Nat) => insertIdx lt s order xi.1 xi.2) [])

theorem insertPos_le (lt : R → R → Bool) (s : List R) (o : List Nat) (x : R) (p : Nat) :
    insertPos lt s o x p ≤ p := by
  induction p with
  | zero => simp [insertPos]
  | succ p ih => unfold insertPos; split <;> omega

theorem sortPrefix_succ (lt : R → R → Bool) (s : List R) (n : Nat) (hn : n < s.length) :
    sortPrefix lt s (n + 1) = insertIdx lt s (sortPrefix lt s n) (s[n]'hn) n := by
  unfold sortPrefix
  rw [List.take_succ_eq_append_getElem (by simpa using hn), List.foldl_append]
  simp [List.getElem_zipIdx]

theorem sortPrefix_spec (lt : R → R → Bool) (s : List R) (n : Nat) (hn : n ≤ s.length) :
    (sortPrefix lt s n).length = n ∧ ∀ x ∈ sortPrefix lt s n, x < n := by
  induction n with
  | zero => simp [sortPrefix]
  | succ n ih =>
    obtain ⟨hl, hm⟩ := ih (by omega)
    rw [sortPrefix_succ lt s n (by omega)]
    have := insertPos_le lt s (sortPrefix lt s n) (s[n]'(by omega)) (sortPrefix lt s n).length
    refine ⟨?_, ?_⟩
    · simp [insertIdx]; omega
    · intro x hx
      simp only [insertIdx, List.mem_append, List.mem_cons] at hx
      rcases hx with h | h | h
      · have := hm x (List.mem_of_mem_take h); omega
      · omega
      · have := hm x (List.mem_of_mem_drop h); omega

theorem sortPrefix_length (lt : R → R → Bool) (s : List R) :
    sortPrefix lt s s.length = insSort lt s := by
  simp [sortPrefix, insSort, List.take_of_length_le]

@[step]
theorem sort_loop_spec {I : Real R} (L : Laws I) (scores : Slice R) (total : Bool)
    (order : alloc.vec.Vec Usize) (i : Usize) (hi : i.val ≤ scores.length)
    (ho : order.val.map (·.val) =
      sortPrefix (fun a b => if total then L.totalLt a b else L.ltb a b) scores.val i.val) :
    indices_by_score_desc_loop0 I scores total order i ⦃ r =>
      r.val.map (·.val) = insSort (fun a b => if total then L.totalLt a b else L.ltb a b) scores.val ⦄ := by
  unfold indices_by_score_desc_loop0
  apply loop.spec_decr_nat (fun (q : alloc.vec.Vec Usize × Usize) => scores.length - q.2.val)
    (fun q => q.2.val ≤ scores.length ∧ q.1.val.map (·.val) =
      sortPrefix (fun a b => if total then L.totalLt a b else L.ltb a b) scores.val q.2.val)
  · rintro ⟨w, ix⟩ ⟨hj, hw⟩
    simp only at hj hw
    unfold indices_by_score_desc_loop0.body
    obtain ⟨hl, hm⟩ := sortPrefix_spec (fun a b => if total then L.totalLt a b else L.ltb a b)
      scores.val ix.val hj
    dsimp only
    split
    · step
      step
      have hwl : (w.val.map (·.val)).length = ix.val := by rw [hw, hl]
      have hpj : pos.val = ix.val := by simp [alloc.vec.Vec.len] at *; scalar_tac
      step with shift_loop_spec L scores total ix (w.val.map (·.val)) order1 pos ix
      case hv =>
        rw [order1_post, hpj, ← hwl, List.take_length, List.drop_length]; simp
        simp at hwl; omega
      have hp_le : insertPos (fun a b => if total = true then L.totalLt a b else L.ltb a b)
          scores.val (w.val.map (·.val)) scores.val[ix.val] pos.val ≤ (w.val.map (·.val)).length :=
        (insertPos_le _ _ _ _ _).trans (by omega)
      have hl2 := hole_length order2_post1 hp_le
      step*
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [index_mut_back_post, alloc.vec.Vec.set_val_eq, order2_post, hole_set order2_post1 hp_le, i3_post,
        sortPrefix_succ _ _ _ (by scalar_tac), ← hw]
      simp only [insertIdx, hwl, hpj]
    · step*
      have : ix.val = scores.length := by scalar_tac
      rw [hw, this, sortPrefix_length]
  · exact ⟨hi, ho⟩

/-- The extracted `indices_by_score_desc` is `insSort`. -/
@[step]
theorem indices_by_score_desc_spec {I : Real R} (L : Laws I) (scores : Slice R) (total : Bool) :
    indices_by_score_desc I scores total ⦃ r =>
      r.val.map (·.val) = insSort (fun a b => if total then L.totalLt a b else L.ltb a b) scores.val ⦄ := by
  unfold indices_by_score_desc
  exact sort_loop_spec L scores total _ 0#usize (by simp) (by simp [sortPrefix, alloc.vec.Vec.new])

end value_model
