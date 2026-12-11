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

theorem sortPrefix_perm (lt : R → R → Bool) (s : List R) (n : Nat) (hn : n ≤ s.length) :
    (sortPrefix lt s n).Perm (List.range n) := by
  induction n with
  | zero => simp [sortPrefix]
  | succ n ih =>
    rw [sortPrefix_succ lt s n (by omega), List.range_succ, insertIdx]
    refine List.perm_middle.trans ?_
    rw [List.take_append_drop]
    have h1 : (n :: sortPrefix lt s n).Perm (sortPrefix lt s n ++ [n]) := by
      simpa using List.perm_append_comm (l₁ := [n]) (l₂ := sortPrefix lt s n)
    exact h1.trans ((ih (by omega)).append_right [n])

theorem insSort_perm (lt : R → R → Bool) (s : List R) : (insSort lt s).Perm (List.range s.length) := by
  rw [← sortPrefix_length]; exact sortPrefix_perm lt s _ le_rfl

/-- The extracted `indices_by_score_desc` is `insSort`. -/
@[step]
theorem indices_by_score_desc_spec {I : Real R} (L : Laws I) (scores : Slice R) (total : Bool) :
    indices_by_score_desc I scores total ⦃ r =>
      r.val.map (·.val) = insSort (fun a b => if total then L.totalLt a b else L.ltb a b) scores.val ⦄ := by
  unfold indices_by_score_desc
  exact sort_loop_spec L scores total _ 0#usize (by simp) (by simp [sortPrefix, alloc.vec.Vec.new])

/-! ## `author_pool_counts` -/

/-- How many of the first `j` posts in `ord` share an author with `a`. -/
def countBefore (ids : List U64) (ord : List Nat) (j : Nat) (a : U64) : Nat :=
  (ord.take j).countP (fun p => decide (ids.getD p 0#u64 = a))

/-- `author_pool_counts`: walking `ord`, each post gets the number of earlier
posts in `ord` by the same author. -/
def poolCounts (ids : List U64) (ord : List Nat) : List Nat :=
  (List.range ord.length).foldl
    (fun cs j => cs.set (ord.getD j 0) (countBefore ids ord j (ids.getD (ord.getD j 0) 0#u64)))
    (List.replicate ids.length 0)

@[step]
theorem zeros_loop_spec (ids : Slice U64) (counts : alloc.vec.Vec U32) (i : Usize)
    (hi : i.val ≤ ids.length) (hc : counts.val.map (·.val) = List.replicate i.val 0) :
    author_pool_counts_loop0 ids counts i ⦃ r => r.val.map (·.val) = List.replicate ids.length 0 ⦄ := by
  unfold author_pool_counts_loop0
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec U32 × Usize) => ids.length - p.2.val)
    (fun p => p.2.val ≤ ids.length ∧ p.1.val.map (·.val) = List.replicate p.2.val 0)
  · rintro ⟨c, j⟩ ⟨hj, hc⟩
    simp only at hj hc
    unfold author_pool_counts_loop0.body
    have hcl : c.val.length = j.val := by simpa using congrArg List.length hc
    step*
    · refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [counts1_post, List.map_append, hc, i2_post, List.replicate_succ']; simp
  · exact ⟨hi, hc⟩

theorem count_loop_spec (ids : Slice U64) (indexed : alloc.vec.Vec Usize) (j : Usize) (a : U64)
    (k : U32) (prev : Usize) (hj : j.val < indexed.length) (hprev : prev.val ≤ j.val)
    (hn : indexed.length ≤ U32.max)
    (hix : ∀ x ∈ indexed.val, x.val < ids.length)
    (hk : k.val = countBefore ids.val (indexed.val.map (·.val)) prev.val a) :
    author_pool_counts_loop1_loop0 ids indexed j a k prev ⦃ r =>
      r.val = countBefore ids.val (indexed.val.map (·.val)) j.val a ⦄ := by
  unfold author_pool_counts_loop1_loop0
  apply loop.spec_decr_nat (fun (p : U32 × Usize) => j.val - p.2.val)
    (fun p => p.2.val ≤ j.val ∧ p.1.val = countBefore ids.val (indexed.val.map (·.val)) p.2.val a)
  · rintro ⟨c, q⟩ ⟨hq, hc⟩
    simp only at hq hc
    unfold author_pool_counts_loop1_loop0.body
    have hcb : countBefore ids.val (indexed.val.map (·.val)) q.val a ≤ q.val := by
      unfold countBefore; exact (List.countP_le_length).trans (by simp)
    -- one more step of the count
    have hsucc : ∀ (hq' : q.val < indexed.length),
        countBefore ids.val (indexed.val.map (·.val)) (q.val + 1) a =
          countBefore ids.val (indexed.val.map (·.val)) q.val a +
            if ids.val.getD (indexed.val[q.val]'hq').val 0#u64 = a then 1 else 0 := by
      intro hq'
      simp only [countBefore, List.take_add_one, List.countP_append, List.getElem?_map,
        List.getElem?_eq_getElem hq', Option.map_some, Option.toList_some, List.countP_singleton]
      simp
    step*
    · rw [i_post]; exact hix _ (List.getElem_mem _)
    · have hq' : q.val < indexed.length := by scalar_tac
      have hget : ids.val.getD (indexed.val[q.val]'hq').val 0#u64 = i1 := by
        rw [i1_post, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]
        · simp only [Option.getD_some, i_post]
        · exact hix _ (List.getElem_mem _)
      have hs := hsucc hq'
      rw [hget] at hs
      clear hsucc
      split
      all_goals step*
      have hne : ¬ i1 = a := by assumption
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [prev1_post, hs, hc]; simp [hne]
  · exact ⟨hprev, hk⟩

/-- `poolCounts` after the first `j` posts of `ord`. -/
def poolCountsPrefix (ids : List U64) (ord : List Nat) (j : Nat) : List Nat :=
  (List.range j).foldl
    (fun cs j => cs.set (ord.getD j 0) (countBefore ids ord j (ids.getD (ord.getD j 0) 0#u64)))
    (List.replicate ids.length 0)

theorem poolCountsPrefix_length (ids : List U64) (ord : List Nat) (j : Nat) :
    (poolCountsPrefix ids ord j).length = ids.length := by
  induction j with
  | zero => simp [poolCountsPrefix]
  | succ j ih =>
    simp only [poolCountsPrefix, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil, List.length_set] at *
    exact ih

theorem poolCountsPrefix_succ (ids : List U64) (ord : List Nat) (j : Nat) :
    poolCountsPrefix ids ord (j + 1) = (poolCountsPrefix ids ord j).set (ord.getD j 0)
      (countBefore ids ord j (ids.getD (ord.getD j 0) 0#u64)) := by
  simp only [poolCountsPrefix, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem pool_loop_spec (ids : Slice U64) (indexed : alloc.vec.Vec Usize)
    (counts : alloc.vec.Vec U32) (j : Usize) (hj : j.val ≤ indexed.length)
    (hn : indexed.length ≤ U32.max) (hix : ∀ x ∈ indexed.val, x.val < ids.length)
    (hc : counts.val.map (·.val) = poolCountsPrefix ids.val (indexed.val.map (·.val)) j.val) :
    author_pool_counts_loop1 ids indexed counts j ⦃ r =>
      r.val.map (·.val) = poolCounts ids.val (indexed.val.map (·.val)) ⦄ := by
  unfold author_pool_counts_loop1
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec U32 × Usize) => indexed.length - p.2.val)
    (fun p => p.2.val ≤ indexed.length ∧
      p.1.val.map (·.val) = poolCountsPrefix ids.val (indexed.val.map (·.val)) p.2.val)
  · rintro ⟨c, q⟩ ⟨hq, hc⟩
    simp only at hq hc
    unfold author_pool_counts_loop1.body
    have hcl : c.val.length = ids.length := by
      simpa [poolCountsPrefix_length] using congrArg List.length hc
    dsimp only
    split
    · step
      step
      · rw [idx_post]; exact hix _ (List.getElem_mem _)
      have hcnt := count_loop_spec ids indexed q author_id 0#u32 0#usize (by scalar_tac) (by simp)
        hn hix (by simp [countBefore])
      step with hcnt
      step*
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      have hq' : q.val < indexed.length := by scalar_tac
      have hord : (indexed.val.map (·.val)).getD q.val 0 = idx.val := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq', idx_post]
      have hidx : idx.val < ids.length := by rw [idx_post]; exact hix _ (List.getElem_mem _)
      have hauth : ids.val.getD idx.val 0#u64 = author_id := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, author_id_post]
      rw [index_mut_back_post, alloc.vec.Vec.set_val_eq, List.map_set, hc, j1_post,
        poolCountsPrefix_succ, hord, hauth, k_post]
    · step*
      have : q.val = indexed.length := by scalar_tac
      rw [hc, this]; simp [poolCounts, poolCountsPrefix]
  · exact ⟨hj, hc⟩

/-- The extracted `author_pool_counts` is `poolCounts` over the score order. -/
@[step]
theorem author_pool_counts_spec {I : Real R} (L : Laws I) (ids : Slice U64) (scores : Slice R)
    (hlen : scores.length = ids.length) (hn : ids.length ≤ U32.max) :
    author_pool_counts I ids scores ⦃ r =>
      r.val.map (·.val) = poolCounts ids.val (insSort (fun a b => L.ltb a b) scores.val) ⦄ := by
  unfold author_pool_counts
  step with indices_by_score_desc_spec L scores false
  step with zeros_loop_spec ids (alloc.vec.Vec.new U32) 0#usize (by simp) (by simp [alloc.vec.Vec.new])
  have hperm := insSort_perm (fun a b => if false = true then L.totalLt a b else L.ltb a b) scores.val
  rw [← indexed_post] at hperm
  have hil : indexed.length = ids.length := by
    have := hperm.length_eq; simp at this; simp [alloc.vec.Vec.length, this, hlen]
  have hix : ∀ x ∈ indexed.val, x.val < ids.length := by
    intro x hx
    have := hperm.mem_iff.1 (List.mem_map_of_mem (f := (·.val)) hx)
    simp at this; rw [← hlen]; exact this
  step with pool_loop_spec ids indexed counts 0#usize (by simp) (by omega) hix
    (by rw [counts_post]; simp [poolCountsPrefix])
  simpa [indexed_post] using r_post

theorem poolCounts_length (ids : List U64) (ord : List Nat) :
    (poolCounts ids ord).length = ids.length := by
  have := poolCountsPrefix_length ids ord ord.length
  simpa [poolCountsPrefix, poolCounts] using this

/-! ## The cold-start lift -/

/-- Post `j`'s requested rank, if it has one. -/
def liftRank (cs : List (CandidateScoringInputs R)) (j : Nat) : Option Nat :=
  (cs[j]?.bind (·.cold_start_lift_to_rank)).map (·.val)

/-- What `first_cold_start_lift` returns: the first post carrying a lift, with
its target rank. -/
def LiftOf (cs : List (CandidateScoringInputs R)) : Option (Nat × Nat) → Prop
  | none => ∀ j, liftRank cs j = none
  | some (i, k) => liftRank cs i = some k ∧ ∀ j < i, liftRank cs j = none

theorem first_loop_spec (cands : Slice (CandidateScoringInputs R)) (i : Usize)
    (hi : i.val ≤ cands.length) (hnone : ∀ j < i.val, liftRank cands.val j = none) :
    first_cold_start_lift_loop cands i ⦃ r => r.val ≤ cands.length ∧
      (∀ j < r.val, liftRank cands.val j = none) ∧
      (r.val < cands.length → liftRank cands.val r.val ≠ none) ⦄ := by
  unfold first_cold_start_lift_loop
  apply loop.spec_decr_nat (fun (q : Usize) => cands.length - q.val)
    (fun q => q.val ≤ cands.length ∧ ∀ j < q.val, liftRank cands.val j = none)
  · rintro q ⟨hq, hn⟩
    unfold first_cold_start_lift_loop.body
    step*
    · have hlq : liftRank cands.val q.val = csi.cold_start_lift_to_rank.map (·.val) := by
        simp [liftRank, List.getElem?_eq_getElem (show q.val < cands.val.length by scalar_tac), csi_post]
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro j hj
      rcases (show j < q.val ∨ j = q.val by scalar_tac) with h | h
      · exact hn j h
      · rename_i hb; subst h; rw [hlq]; simp_all
    · have hlq : liftRank cands.val q.val = csi.cold_start_lift_to_rank.map (·.val) := by
        simp [liftRank, List.getElem?_eq_getElem (show q.val < cands.val.length by scalar_tac), csi_post]
      refine ⟨hq, hn, fun _ => ?_⟩
      have hb : ¬ csi.cold_start_lift_to_rank.isNone = true := by assumption
      rw [hlq]; simpa using hb
  · exact ⟨hi, hnone⟩

theorem liftRank_lt {cs : List (CandidateScoringInputs R)} {j k : Nat} (h : liftRank cs j = some k) :
    j < cs.length := by
  by_contra hc
  simp [liftRank, List.getElem?_eq_none (show cs.length ≤ j by omega)] at h

@[step]
theorem first_cold_start_lift_spec {I : Real R} (cands : Slice (CandidateScoringInputs R)) :
    first_cold_start_lift I cands ⦃ r => LiftOf cands.val (r.map (fun p => (p.1.val, p.2.val))) ⦄ := by
  unfold first_cold_start_lift
  step with first_loop_spec cands 0#usize (by simp) (by simp)
  have hn := i_post1
  have hf := i_post2
  split
  · step*
    have hlq : liftRank cands.val i.val = csi.cold_start_lift_to_rank.map (·.val) := by
      simp [liftRank, List.getElem?_eq_getElem (show i.val < cands.val.length by scalar_tac), csi_post]
    have hne := hf (by scalar_tac)
    rw [hlq] at hne
    unfold lift_at
    cases hc : csi.cold_start_lift_to_rank with
    | none => simp [hc] at hne
    | some k =>
      simp only [core.option.Option.map, lift_at.closure.Insts.CoreOpsFunctionFnOnceTupleU32PairUsizeUsize,
        lift_at.closure.Insts.CoreOpsFunctionFnOnceTupleU32PairUsizeUsize.call_once]
      simp only [lift]
      refine WP.spec_bind (Pₘ := fun m => m = (i, UScalar.cast .Usize k)) ?_ ?_
      · exact WP.spec_bind (Pₘ := fun x => x = UScalar.cast .Usize k) (by simp) (by intro x hx; simp [hx])
      · rintro m rfl
        rw [WP.spec_ok]
        show LiftOf _ (some (i.val, (UScalar.cast .Usize k).val))
        refine ⟨?_, hn⟩
        rw [hlq, hc]; simp
  · step*
    intro j
    by_cases hj : j < i.val
    · exact hn j hj
    · simp [liftRank, List.getElem?_eq_none (show cands.val.length ≤ j by scalar_tac)]

/-- `apply_cold_start_decisions`: the lifted post's score becomes at least the
score at its target rank (in the descending order); nothing else changes. -/
def coldStart {I : Real R} (L : Laws I) (s : List R) : Option (Nat × Nat) → List R
  | none => s
  | some (idx, k) =>
    if k < s.length then
      s.set idx (L.max (s.getD idx L.zero) (s.getD ((insSort L.totalLt s).getD k 0) L.zero))
    else s

@[step]
theorem apply_cold_start_decisions_spec {I : Real R} (L : Laws I) (scores : Slice R)
    (cands : Slice (CandidateScoringInputs R)) (hlen : cands.length = scores.length) :
    apply_cold_start_decisions I scores cands ⦃ r =>
      ∃ lift, LiftOf cands.val lift ∧ r.val = coldStart L scores.val lift ⦄ := by
  unfold apply_cold_start_decisions
  step with copy_loop_spec scores (alloc.vec.Vec.new R) 0#usize (by simp) (by simp [alloc.vec.Vec.new])
  step with first_cold_start_lift_spec cands
  rcases lift with _ | ⟨idx, rank⟩
  · simp only [WP.spec_ok]
    exact ⟨none, lift_post, by simp [coldStart, effective_post]⟩
  · simp only
    replace lift_post : LiftOf cands.val (some (idx.val, rank.val)) := lift_post
    have hidx : idx.val < scores.length := by
      have := liftRank_lt lift_post.1; scalar_tac
    simp only [uncurry_apply_pair]
    refine WP.spec_mono (P₀ := fun r => r.val = coldStart L scores.val (some (idx.val, rank.val))) ?_
      (fun r hr => ⟨_, lift_post, hr⟩)
    split
    · step with indices_by_score_desc_spec L scores true
      have hrp : ranked.val.map (·.val) = insSort L.totalLt scores.val := by simpa using ranked_post
      have hperm := insSort_perm L.totalLt scores.val
      rw [← hrp] at hperm
      have hrl : ranked.val.length = scores.val.length := by simpa using hperm.length_eq
      have hin : ∀ (h : rank.val < ranked.val.length), (ranked.val[rank.val]).val < scores.val.length := by
        intro h
        have := hperm.mem_iff.1 (List.mem_map_of_mem (f := (·.val)) (List.getElem_mem h))
        simpa using this
      step*
      · have hi1 : i1.val < scores.val.length := by rw [i1_post]; exact hin (by scalar_tac)
        have hrk : rank.val < scores.val.length := by scalar_tac
        simp only [L.max_eq, bind_tc_ok]
        step*
        simp only [coldStart, Slice.length] at *
        rw [if_pos hrk, index_mut_back_post, alloc.vec.Vec.set_val_eq, effective_post]
        congr 2
        · simp [t_post, effective_post, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (show idx.val < scores.val.length by scalar_tac)]
        · have hr : (insSort L.totalLt scores.val).getD rank.val 0 = i1.val := by
            rw [← hrp, i1_post]
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show rank.val < ranked.val.length by omega)]
          rw [hr, t1_post]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]
    · simp only [WP.spec_ok, coldStart]
      rw [ite_eq_right_of_eq_false _ _ (by simp; scalar_tac), effective_post]

/-! ## `post_fusion_multipliers` -/

/-- Whether the out-of-network discount applies (`oon_applies`). -/
def oonB (w : ValueModelWeights R) (c : CandidateScoringInputs R) : Bool :=
  match c.in_network with
  | none => false
  | some true => w.oon_rescore_in_network_replies_retweets && (c.is_reply || c.is_retweet)
  | some false => true

theorem oon_applies_eq {I : Real R} (w : ValueModelWeights R) (c : CandidateScoringInputs R) :
    oon_applies I w c = ok (oonB w c) := by
  unfold oon_applies oonB
  rcases c.in_network with _ | _ | _ <;> simp
  split <;> simp_all
  split <;> simp_all

/-- The diversity multiplier for an author's `k`-th post (counting from 0). -/
def divMult {I : Real R} (L : Laws I) (w : ValueModelWeights R) (k : Nat) : R :=
  L.add (L.mul (L.sub L.one w.author_diversity_floor)
    (L.powf w.author_diversity_decay (L.fromU32 ⟨BitVec.ofNat _ k⟩))) w.author_diversity_floor

theorem u32_ofNat_val (c : U32) : (⟨BitVec.ofNat _ c.val⟩ : U32) = c := by
  cases c; simp [UScalar.val]

/-- Every post's diversity multiplier. -/
def divs {I : Real R} (L : Laws I) (w : ValueModelWeights R) (ids : List U64) (ordering : List R) :
    List R :=
  if w.enable_author_diversity then (poolCounts ids (insSort L.ltb ordering)).map (divMult L w)
  else List.replicate ids.length L.one

/-- Every post's multipliers. -/
def mults {I : Real R} (L : Laws I) (w : ValueModelWeights R) (ctx : QueryScoringContext R)
    (cs : List (CandidateScoringInputs R)) (ad : List R) : List (PostFusionMultiplier R) :=
  (cs.zip ad).map fun (c, d) =>
    { author_diversity := d, oon := if oonB w c then ctx.effective_oon_weight else L.one }

theorem ids_loop_spec (cands : Slice (CandidateScoringInputs R)) (ids : alloc.vec.Vec U64) (i : Usize)
    (hi : i.val ≤ cands.length) (h : ids.val = (cands.val.take i.val).map (·.author_id)) :
    post_fusion_multipliers_loop0 cands ids i ⦃ r => r.val = cands.val.map (·.author_id) ⦄ := by
  unfold post_fusion_multipliers_loop0
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec U64 × Usize) => cands.length - p.2.val)
    (fun p => p.2.val ≤ cands.length ∧ p.1.val = (cands.val.take p.2.val).map (·.author_id))
  · rintro ⟨v, j⟩ ⟨hj, hv⟩
    simp only at hj hv
    unfold post_fusion_multipliers_loop0.body
    have hvl : v.val.length = j.val := by rw [hv]; simp; scalar_tac
    step*
    · refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [author_ids1_post, hv, i2_post, List.take_add_one, List.getElem?_eq_getElem (by scalar_tac)]
      simp only [List.map_append, Option.toList_some, List.map_cons, List.map_nil, csi_post]
    · have : j.val = cands.length := by scalar_tac
      rw [hv, this]; simp
  · exact ⟨hi, h⟩

theorem divs_loop_spec {I : Real R} (L : Laws I) (w : ValueModelWeights R) (counts : alloc.vec.Vec U32)
    (ad : alloc.vec.Vec R) (i : Usize) (hi : i.val ≤ counts.length)
    (h : ad.val = (counts.val.take i.val).map (fun k => divMult L w k.val)) :
    post_fusion_multipliers_loop1 I w.author_diversity_decay w.author_diversity_floor ad counts i
      ⦃ r => r.val = counts.val.map (fun k => divMult L w k.val) ⦄ := by
  unfold post_fusion_multipliers_loop1
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec R × Usize) => counts.length - p.2.val)
    (fun p => p.2.val ≤ counts.length ∧ p.1.val = (counts.val.take p.2.val).map (fun k => divMult L w k.val))
  · rintro ⟨v, j⟩ ⟨hj, hv⟩
    simp only at hj hv
    unfold post_fusion_multipliers_loop1.body
    have hvl : v.val.length = j.val := by rw [hv]; simp; scalar_tac
    have hfrom : ∀ k, I.from_u32 k ⦃ r => r = L.fromU32 k ⦄ := by intro k; rw [L.from_u32_eq]; simp
    have hdm : ∀ e, diversity_multiplier I w.author_diversity_decay w.author_diversity_floor e ⦃ r =>
        r = L.add (L.mul (L.sub L.one w.author_diversity_floor) (L.powf w.author_diversity_decay e))
          w.author_diversity_floor ⦄ := by
      intro e
      simp only [diversity_multiplier, L.one_eq, L.sub_eq, L.powf_eq, L.mul_eq, L.add_eq, bind_ok, WP.spec_ok]
    step*
    · refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [author_diversity1_post, hv, i3_post, List.take_add_one, List.getElem?_eq_getElem (by scalar_tac)]
      simp only [List.map_append, Option.toList_some, List.map_cons, List.map_nil, divMult, t3_post,
        t2_post, i2_post]
      rw [u32_ofNat_val]
    · have : j.val = counts.length := by scalar_tac
      rw [hv, this]; simp
  · exact ⟨hi, h⟩

theorem mults_length {I : Real R} (L : Laws I) (w : ValueModelWeights R) (ctx : QueryScoringContext R)
    (cs : List (CandidateScoringInputs R)) (ad : List R) :
    (mults L w ctx cs ad).length = min cs.length ad.length := by
  simp [mults]

theorem mults_take_succ {I : Real R} (L : Laws I) (w : ValueModelWeights R) (ctx : QueryScoringContext R)
    (cs : List (CandidateScoringInputs R)) (ad : List R) (j : Nat) (hc : j < cs.length) (ha : j < ad.length) :
    (mults L w ctx cs ad).take (j + 1) = (mults L w ctx cs ad).take j ++
      [{ author_diversity := ad[j], oon := if oonB w cs[j] then ctx.effective_oon_weight else L.one }] := by
  rw [List.take_add_one]
  simp only [mults, List.getElem?_map, List.getElem?_eq_getElem (show j < (cs.zip ad).length by simp; omega),
    List.getElem_zip, Option.map_some, Option.toList_some]

theorem mults_loop2_spec {I : Real R} (L : Laws I) (w : ValueModelWeights R) (ctx : QueryScoringContext R)
    (cands : Slice (CandidateScoringInputs R)) (ad : alloc.vec.Vec R)
    (out : alloc.vec.Vec (PostFusionMultiplier R)) (i : Usize)
    (hi : i.val ≤ cands.length) (hia : i.val ≤ ad.length)
    (h : out.val = (mults L w ctx cands.val ad.val).take i.val) :
    post_fusion_multipliers_loop2 I w.favorite w.reply w.retweet w.photo_expand w.video_open w.click w.open_link w.profile_click w.vqv w.share w.share_via_dm w.share_via_copy_link w.dwell w.quote w.quoted_click w.quoted_vqv w.follow_author w.post_unexplored w.post_unexplored_include_out_of_network w.post_video w.grok_analyze w.completion w.completion_min_video_duration_ms w.not_interested w.block_author w.mute_author w.report w.not_dwelled w.cont_dwell_time w.cont_click_dwell_time w.video_continuation w.user_video_continuation w.profile_visit_secs w.min_video_duration_ms w.enable_quoted_vqv_duration_check w.bidirectional_follow_reply_weight_boost w.bidirectional_follow_dwell_weight_boost w.enable_author_diversity w.author_diversity_decay w.author_diversity_floor w.oon_rescore_in_network_replies_retweets w.multiplier_pre_offset w.multiplicative w.not_dwelled_power_exponent w.not_dwelled_power_offset w.engage_bias ctx cands ad out i
      ⦃ r => r.val = mults L w ctx cands.val ad.val ⦄ := by
  unfold post_fusion_multipliers_loop2
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec (PostFusionMultiplier R) × Usize) => cands.length - p.2.val)
    (fun p => p.2.val ≤ cands.length ∧ p.2.val ≤ ad.length ∧
      p.1.val = (mults L w ctx cands.val ad.val).take p.2.val)
  · rintro ⟨v, j⟩ ⟨hj, hja, hv⟩
    simp only at hj hja hv
    unfold post_fusion_multipliers_loop2.body
    have hvl : v.val.length = j.val := by
      rw [hv, List.length_take, mults_length]; scalar_tac
    simp only [oon_applies_eq, L.one_eq, bind_ok]
    step*
    · have hb : oonB w c = true := by assumption
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [out1_post, hv, i5_post, mults_take_succ L w ctx _ _ _ (by scalar_tac) (by scalar_tac)]
      simp only [← c_post, hb, t38_post, ite_true]
    · have hb : ¬ oonB w c = true := by assumption
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [out1_post, hv, i5_post, mults_take_succ L w ctx _ _ _ (by scalar_tac) (by scalar_tac)]
      simp only [← c_post, hb, t38_post, ite_false, Bool.false_eq_true]
    · rw [hv, List.take_of_length_le]; rw [mults_length]; scalar_tac
    · rw [hv, List.take_of_length_le]; rw [mults_length]; scalar_tac
  · exact ⟨hi, hia, h⟩

theorem mults_loop4_spec {I : Real R} (L : Laws I) (w : ValueModelWeights R) (ctx : QueryScoringContext R)
    (cands : Slice (CandidateScoringInputs R)) (ad : alloc.vec.Vec R)
    (out : alloc.vec.Vec (PostFusionMultiplier R)) (i : Usize)
    (hi : i.val ≤ cands.length) (hia : i.val ≤ ad.length)
    (h : out.val = (mults L w ctx cands.val ad.val).take i.val) :
    post_fusion_multipliers_loop4 I w.favorite w.reply w.retweet w.photo_expand w.video_open w.click w.open_link w.profile_click w.vqv w.share w.share_via_dm w.share_via_copy_link w.dwell w.quote w.quoted_click w.quoted_vqv w.follow_author w.post_unexplored w.post_unexplored_include_out_of_network w.post_video w.grok_analyze w.completion w.completion_min_video_duration_ms w.not_interested w.block_author w.mute_author w.report w.not_dwelled w.cont_dwell_time w.cont_click_dwell_time w.video_continuation w.user_video_continuation w.profile_visit_secs w.min_video_duration_ms w.enable_quoted_vqv_duration_check w.bidirectional_follow_reply_weight_boost w.bidirectional_follow_dwell_weight_boost w.enable_author_diversity w.author_diversity_decay w.author_diversity_floor w.oon_rescore_in_network_replies_retweets w.multiplier_pre_offset w.multiplicative w.not_dwelled_power_exponent w.not_dwelled_power_offset w.engage_bias ctx cands ad out i
      ⦃ r => r.val = mults L w ctx cands.val ad.val ⦄ := by
  unfold post_fusion_multipliers_loop4
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec (PostFusionMultiplier R) × Usize) => cands.length - p.2.val)
    (fun p => p.2.val ≤ cands.length ∧ p.2.val ≤ ad.length ∧
      p.1.val = (mults L w ctx cands.val ad.val).take p.2.val)
  · rintro ⟨v, j⟩ ⟨hj, hja, hv⟩
    simp only at hj hja hv
    unfold post_fusion_multipliers_loop4.body
    have hvl : v.val.length = j.val := by
      rw [hv, List.length_take, mults_length]; scalar_tac
    simp only [oon_applies_eq, L.one_eq, bind_ok]
    step*
    · have hb : oonB w c = true := by assumption
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [out1_post, hv, i5_post, mults_take_succ L w ctx _ _ _ (by scalar_tac) (by scalar_tac)]
      simp only [← c_post, hb, t38_post, ite_true]
    · have hb : ¬ oonB w c = true := by assumption
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [out1_post, hv, i5_post, mults_take_succ L w ctx _ _ _ (by scalar_tac) (by scalar_tac)]
      simp only [← c_post, hb, t38_post, ite_false, Bool.false_eq_true]
    · rw [hv, List.take_of_length_le]; rw [mults_length]; scalar_tac
    · rw [hv, List.take_of_length_le]; rw [mults_length]; scalar_tac
  · exact ⟨hi, hia, h⟩

theorem ones_loop_spec {I : Real R} (L : Laws I) (cands : Slice (CandidateScoringInputs R))
    (ad : alloc.vec.Vec R) (i : Usize) (hi : i.val ≤ cands.length)
    (h : ad.val = List.replicate i.val L.one) :
    post_fusion_multipliers_loop3 I cands ad i ⦃ r => r.val = List.replicate cands.length L.one ⦄ := by
  unfold post_fusion_multipliers_loop3
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec R × Usize) => cands.length - p.2.val)
    (fun p => p.2.val ≤ cands.length ∧ p.1.val = List.replicate p.2.val L.one)
  · rintro ⟨v, j⟩ ⟨hj, hv⟩
    simp only at hj hv
    unfold post_fusion_multipliers_loop3.body
    simp only [L.one_eq, bind_ok]
    have hvl : v.val.length = j.val := by rw [hv]; simp
    step*
    · refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [author_diversity1_post, hv, i2_post, List.replicate_succ']
  · exact ⟨hi, h⟩

/-- The extracted `post_fusion_multipliers` is `mults` over `divs`. -/
@[step]
theorem post_fusion_multipliers_spec {I : Real R} (L : Laws I) (w : ValueModelWeights R)
    (ctx : QueryScoringContext R) (cands : Slice (CandidateScoringInputs R)) (ordering : Slice R)
    (hlen : ordering.length = cands.length) (hn : cands.length ≤ U32.max) :
    post_fusion_multipliers I w ctx cands ordering ⦃ r =>
      r.val = mults L w ctx cands.val (divs L w (cands.val.map (·.author_id)) ordering.val) ⦄ := by
  unfold post_fusion_multipliers
  split
  · rename_i hd
    step with ids_loop_spec cands (alloc.vec.Vec.new U64) 0#usize (by simp) (by simp [alloc.vec.Vec.new])
    step with author_pool_counts_spec L (alloc.vec.Vec.deref author_ids) ordering
      (by simp [alloc.vec.Vec.deref, author_ids_post]; scalar_tac)
      (by simp [alloc.vec.Vec.deref, author_ids_post]; scalar_tac)
    have hcl : counts.val.length = cands.length := by
      have := congrArg List.length counts_post
      simp [poolCounts_length] at this; simp [this, alloc.vec.Vec.deref, author_ids_post]
    step with divs_loop_spec L w counts (alloc.vec.Vec.new R) 0#usize (by simp) (by simp [alloc.vec.Vec.new])
    step with mults_loop2_spec L w ctx cands author_diversity (alloc.vec.Vec.new _) 0#usize (by simp) (by simp)
      (by simp [alloc.vec.Vec.new])
    rw [r_post, author_diversity_post, divs, ite_eq_left hd]
    have hc : poolCounts (cands.val.map (·.author_id)) (insSort L.ltb ordering.val) = counts.val.map (·.val) := by
      rw [counts_post]; simp [alloc.vec.Vec.deref, author_ids_post]
    rw [hc, List.map_map]; rfl
  · rename_i hd
    step with ones_loop_spec L cands (alloc.vec.Vec.new R) 0#usize (by simp) (by simp [alloc.vec.Vec.new])
    step with mults_loop4_spec L w ctx cands author_diversity (alloc.vec.Vec.new _) 0#usize (by simp) (by simp)
      (by simp [alloc.vec.Vec.new])
    rw [r_post, author_diversity_post, divs, ite_eq_right (by simpa using hd)]
    simp

/-! ## `compute_value_scores` -/

/-- With no class factors in the context, `class_factor_score` declines. -/
theorem class_factor_none {I : Real R} (L : Laws I) (w : ValueModelWeights R) (ctx : QueryScoringContext R)
    (c : CandidateScoringInputs R) (x : R) (ho : ctx.oon_factors = none)
    (hi : ctx.in_network_factors = none) :
    class_factor_score I w ctx c x = ok none := by
  unfold class_factor_score
  split
  · rfl
  · rcases hn : c.in_network with _ | _ | _ <;>
      simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, ho, hi, oon_applies_eq,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
    split <;> simp [L.one_eq, hi, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]

/-- A post's weighted score: the cached one, unless missing or the model is multiplicative. -/
def weightedOf (w : ValueModelWeights R) (F : CandidateScoringInputs R → R) (c : CandidateScoringInputs R) : R :=
  match c.weighted_score with
  | some x => if w.multiplicative then F c else x
  | none => F c

/-- The extracted loops rebuild the weights from their fields. -/
theorem weights_eta (w : ValueModelWeights R) :
    ({ favorite := w.favorite, reply := w.reply, retweet := w.retweet, photo_expand := w.photo_expand, video_open := w.video_open, click := w.click, open_link := w.open_link, profile_click := w.profile_click, vqv := w.vqv, share := w.share, share_via_dm := w.share_via_dm, share_via_copy_link := w.share_via_copy_link, dwell := w.dwell, quote := w.quote, quoted_click := w.quoted_click, quoted_vqv := w.quoted_vqv, follow_author := w.follow_author, post_unexplored := w.post_unexplored, post_unexplored_include_out_of_network := w.post_unexplored_include_out_of_network, post_video := w.post_video, grok_analyze := w.grok_analyze, completion := w.completion, completion_min_video_duration_ms := w.completion_min_video_duration_ms, not_interested := w.not_interested, block_author := w.block_author, mute_author := w.mute_author, report := w.report, not_dwelled := w.not_dwelled, cont_dwell_time := w.cont_dwell_time, cont_click_dwell_time := w.cont_click_dwell_time, video_continuation := w.video_continuation, user_video_continuation := w.user_video_continuation, profile_visit_secs := w.profile_visit_secs, min_video_duration_ms := w.min_video_duration_ms, enable_quoted_vqv_duration_check := w.enable_quoted_vqv_duration_check, bidirectional_follow_reply_weight_boost := w.bidirectional_follow_reply_weight_boost, bidirectional_follow_dwell_weight_boost := w.bidirectional_follow_dwell_weight_boost, enable_author_diversity := w.enable_author_diversity, author_diversity_decay := w.author_diversity_decay, author_diversity_floor := w.author_diversity_floor, oon_rescore_in_network_replies_retweets := w.oon_rescore_in_network_replies_retweets, multiplier_pre_offset := w.multiplier_pre_offset, multiplicative := w.multiplicative, not_dwelled_power_exponent := w.not_dwelled_power_exponent, not_dwelled_power_offset := w.not_dwelled_power_offset, engage_bias := w.engage_bias } : ValueModelWeights R) = w := rfl

theorem zip_map_take_succ {α β γ : Type} (f : α × β → γ) (l1 : List α) (l2 : List β) (j : Nat)
    (h1 : j < l1.length) (h2 : j < l2.length) :
    ((l1.zip l2).map f).take (j + 1) = ((l1.zip l2).map f).take j ++ [f (l1[j], l2[j])] := by
  rw [List.take_add_one]
  simp only [List.getElem?_map, List.getElem?_eq_getElem (show j < (l1.zip l2).length by simp; omega),
    List.getElem_zip, Option.map_some, Option.toList_some]

/-- Each post's score before the cold-start lift (`add_exploration_bonus`). -/
def baseOf (B : R → R → R) (ws : List R) (cs : List (CandidateScoringInputs R)) : List R :=
  (ws.zip cs).map fun (x, c) => B x c.author_exploration_bonus

/-- Each post's final score (`m.apply(s)`). -/
def finalOf {I : Real R} (L : Laws I) (adj : List R) (ms : List (PostFusionMultiplier R))
    (cs : List (CandidateScoringInputs R)) : List R :=
  ((adj.zip ms).zip cs).map fun ((s, m), _) => L.mul (L.mul s m.author_diversity) m.oon

theorem weighted_loop_spec {I : Real R} (w : ValueModelWeights R) (F : CandidateScoringInputs R → R)
    (cands : Slice (CandidateScoringInputs R)) (hF : ∀ c ∈ cands.val, fuse_heads I w c = ok (F c))
    (v : alloc.vec.Vec R) (i : Usize) (hi : i.val ≤ cands.length)
    (h : v.val = (cands.val.take i.val).map (weightedOf w F)) :
    compute_value_scores_with_adjustment_loop0 I w cands v i ⦃ r =>
      r.1 = w ∧ r.2.val = cands.val.map (weightedOf w F) ⦄ := by
  unfold compute_value_scores_with_adjustment_loop0
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec R × Usize) => cands.length - p.2.val)
    (fun p => p.2.val ≤ cands.length ∧ p.1.val = (cands.val.take p.2.val).map (weightedOf w F))
  · rintro ⟨u, j⟩ ⟨hj, hu⟩
    simp only at hj hu
    unfold compute_value_scores_with_adjustment_loop0.body
    have hul : u.val.length = j.val := by rw [hu]; simp; scalar_tac
    dsimp only
    split
    · step
      have hc : c ∈ cands.val := by rw [c_post]; exact List.getElem_mem _
      have hfc : fuse_heads I w c ⦃ r => r = F c ⦄ := by rw [hF c hc]; simp
      have hnext : (cands.val.take (j.val + 1)).map (weightedOf w F) =
          (cands.val.take j.val).map (weightedOf w F) ++ [weightedOf w F c] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by scalar_tac)]
        simp only [List.map_append, Option.toList_some, List.map_cons, List.map_nil, c_post]
      split <;> (try split) <;> step* <;>
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩ <;>
        simp_all [weightedOf]
    · step*
      have : j.val = cands.length := by scalar_tac
      rw [hu, this]; simp
  · exact ⟨hi, h⟩

theorem base_loop_spec {I : Real R} (w : ValueModelWeights R) (B : R → R → R)
    (hB : ∀ x b, add_exploration_bonus I x b w = ok (B x b))
    (cands : Slice (CandidateScoringInputs R)) (weighted base : alloc.vec.Vec R) (i : Usize)
    (hi : i.val ≤ cands.length) (hiw : i.val ≤ weighted.length)
    (h : base.val = (baseOf B weighted.val cands.val).take i.val) :
    compute_value_scores_with_adjustment_loop2 I w.favorite w.reply w.retweet w.photo_expand w.video_open w.click w.open_link w.profile_click w.vqv w.share w.share_via_dm w.share_via_copy_link w.dwell w.quote w.quoted_click w.quoted_vqv w.follow_author w.post_unexplored w.post_unexplored_include_out_of_network w.post_video w.grok_analyze w.completion w.completion_min_video_duration_ms w.not_interested w.block_author w.mute_author w.report w.not_dwelled w.cont_dwell_time w.cont_click_dwell_time w.video_continuation w.user_video_continuation w.profile_visit_secs w.min_video_duration_ms w.enable_quoted_vqv_duration_check w.bidirectional_follow_reply_weight_boost w.bidirectional_follow_dwell_weight_boost w.enable_author_diversity w.author_diversity_decay w.author_diversity_floor w.oon_rescore_in_network_replies_retweets w.multiplier_pre_offset w.multiplicative w.not_dwelled_power_exponent w.not_dwelled_power_offset w.engage_bias cands weighted base i
      ⦃ r => r.val = baseOf B weighted.val cands.val ⦄ := by
  unfold compute_value_scores_with_adjustment_loop2
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec R × Usize) => cands.length - p.2.val)
    (fun p => p.2.val ≤ cands.length ∧ p.2.val ≤ weighted.length ∧
      p.1.val = (baseOf B weighted.val cands.val).take p.2.val)
  · rintro ⟨u, j⟩ ⟨hj, hjw, hu⟩
    simp only at hj hjw hu
    unfold compute_value_scores_with_adjustment_loop2.body
    simp only [hB, bind_ok]
    have hul : u.val.length = j.val := by
      rw [hu, List.length_take, baseOf, List.length_map, List.length_zip]; scalar_tac
    step*
    · refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [base1_post, hu, i5_post, baseOf, zip_map_take_succ _ _ _ _ (by scalar_tac) (by scalar_tac)]
      simp [w_post, c_post]
    all_goals (rw [hu, List.take_of_length_le]; simp [baseOf]; scalar_tac)
  · exact ⟨hi, hiw, h⟩

theorem final_loop_spec {I : Real R} (L : Laws I) (w : ValueModelWeights R) (ctx : QueryScoringContext R)
    (ho : ctx.oon_factors = none) (hin : ctx.in_network_factors = none)
    (cands : Slice (CandidateScoringInputs R)) (adjusted : alloc.vec.Vec R)
    (ms : alloc.vec.Vec (PostFusionMultiplier R)) (scores : alloc.vec.Vec R) (i : Usize)
    (hi : i.val ≤ cands.length) (hia : i.val ≤ adjusted.length) (him : i.val ≤ ms.length)
    (h : scores.val = (finalOf L adjusted.val ms.val cands.val).take i.val) :
    compute_value_scores_with_adjustment_loop3 I w.favorite w.reply w.retweet w.photo_expand w.video_open w.click w.open_link w.profile_click w.vqv w.share w.share_via_dm w.share_via_copy_link w.dwell w.quote w.quoted_click w.quoted_vqv w.follow_author w.post_unexplored w.post_unexplored_include_out_of_network w.post_video w.grok_analyze w.completion w.completion_min_video_duration_ms w.not_interested w.block_author w.mute_author w.report w.not_dwelled w.cont_dwell_time w.cont_click_dwell_time w.video_continuation w.user_video_continuation w.profile_visit_secs w.min_video_duration_ms w.enable_quoted_vqv_duration_check w.bidirectional_follow_reply_weight_boost w.bidirectional_follow_dwell_weight_boost w.enable_author_diversity w.author_diversity_decay w.author_diversity_floor w.oon_rescore_in_network_replies_retweets w.multiplier_pre_offset w.multiplicative w.not_dwelled_power_exponent w.not_dwelled_power_offset w.engage_bias ctx cands adjusted ms scores i
      ⦃ r => r.val = finalOf L adjusted.val ms.val cands.val ⦄ := by
  unfold compute_value_scores_with_adjustment_loop3
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec R × Usize) => cands.length - p.2.val)
    (fun p => p.2.val ≤ cands.length ∧ p.2.val ≤ adjusted.length ∧ p.2.val ≤ ms.length ∧
      p.1.val = (finalOf L adjusted.val ms.val cands.val).take p.2.val)
  · rintro ⟨u, j⟩ ⟨hj, hja, hjm, hu⟩
    simp only at hj hja hjm hu
    unfold compute_value_scores_with_adjustment_loop3.body
    simp only [class_factor_none L _ ctx _ _ ho hin, PostFusionMultiplier.apply,
      L.mul_eq, bind_ok]
    have hul : u.val.length = j.val := by
      rw [hu, List.length_take, finalOf, List.length_map, List.length_zip, List.length_zip]; scalar_tac
    step*
    · refine ⟨by scalar_tac, by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [scores1_post, hu, i6_post, finalOf, List.take_add_one]
      simp only [List.getElem?_map, List.getElem?_eq_getElem (show j.val < ((adjusted.val.zip ms.val).zip
        cands.val).length by simp; scalar_tac), List.getElem_zip, Option.map_some, Option.toList_some, s_post, m_post]
    all_goals (rw [hu, List.take_of_length_le]; simp [finalOf]; scalar_tac)
  · exact ⟨hi, hia, him, h⟩

theorem coldStart_length {I : Real R} (L : Laws I) (s : List R) (lift : Option (Nat × Nat)) :
    (coldStart L s lift).length = s.length := by
  rcases lift with _ | ⟨i, k⟩ <;> simp only [coldStart]
  split <;> simp

/-- The whole batch step on the default path: each post's weighted score
(`F` = `fuse_heads`), its exploration bonus (`B` = `add_exploration_bonus`),
the cold-start lift, then the diversity and out-of-network multipliers. -/
def valueScores {I : Real R} (L : Laws I) (w : ValueModelWeights R) (ctx : QueryScoringContext R)
    (F : CandidateScoringInputs R → R) (B : R → R → R) (cs : List (CandidateScoringInputs R))
    (lift : Option (Nat × Nat)) : List R :=
  let adj := coldStart L (baseOf B (cs.map (weightedOf w F)) cs) lift
  finalOf L adj (mults L w ctx cs (divs L w (cs.map (·.author_id)) adj)) cs

/-- **The batch step, as a list function.** On the default path (multipliers
after the offset, no class factors), `compute_value_scores` returns
`valueScores` for the lift `first_cold_start_lift` picks. -/
theorem compute_value_scores_spec {I : Real R} (L : Laws I) (w : ValueModelWeights R)
    (ctx : QueryScoringContext R) (cands : Slice (CandidateScoringInputs R))
    (F : CandidateScoringInputs R → R) (B : R → R → R)
    (hF : ∀ c ∈ cands.val, fuse_heads I w c = ok (F c))
    (hB : ∀ x b, add_exploration_bonus I x b w = ok (B x b))
    (hpre : w.multiplier_pre_offset = false)
    (ho : ctx.oon_factors = none) (hin : ctx.in_network_factors = none)
    (hn : cands.length ≤ U32.max) :
    compute_value_scores I w ctx cands ⦃ r =>
      r.weighted.val = cands.val.map (weightedOf w F) ∧
      ∃ lift, LiftOf cands.val lift ∧ r.scores.val = valueScores L w ctx F B cands.val lift ⦄ := by
  unfold compute_value_scores compute_value_scores_with_adjustment
  step with weighted_loop_spec w F cands hF (alloc.vec.Vec.new R) 0#usize (by simp) (by simp [alloc.vec.Vec.new])
  subst weights1_post
  rw [ite_eq_right (by simp [hpre])]
  have hwl : weighted.length = cands.length := by
    simp [alloc.vec.Vec.length, weights1_post1]
  step with base_loop_spec weights1 B hB cands weighted (alloc.vec.Vec.new R) 0#usize (by simp) (by simp)
    (by simp [alloc.vec.Vec.new])
  have hbl : base.val.length = cands.val.length := by
    rw [base_post, baseOf, List.length_map, List.length_zip]; scalar_tac
  simp only [compute_value_scores.closure.Insts.CoreOpsFunctionFnOnceTupleShared4SliceVec,
    compute_value_scores.closure.Insts.CoreOpsFunctionFnOnceTupleShared4SliceVec.call_once]
  step with apply_cold_start_decisions_spec L (alloc.vec.Vec.deref base) cands
    (by simp [alloc.vec.Vec.deref, Slice.length, hbl])
  have hlift : LiftOf cands.val lift := adjusted_post
  have hadj := adjusted_post1
  have hal : adjusted.val.length = cands.val.length := by
    rw [hadj, coldStart_length]; simpa [alloc.vec.Vec.deref] using hbl
  step with post_fusion_multipliers_spec L weights1 ctx cands (alloc.vec.Vec.deref adjusted)
    (by simp [alloc.vec.Vec.deref, Slice.length, hal]) hn
  step with final_loop_spec L weights1 ctx ho hin cands adjusted multipliers (alloc.vec.Vec.new R) 0#usize
    (by simp) (by simp) (by simp) (by simp [alloc.vec.Vec.new])
  refine ⟨weights1_post1, lift, hlift, ?_⟩
  rw [scores_post, multipliers_post]
  simp only [valueScores, alloc.vec.Vec.deref, hadj, base_post, weights1_post1, Slice.from_val]

end value_model
