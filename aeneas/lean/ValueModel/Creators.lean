import ValueModel.Sorted

/-!
# What the batch step does to a creator's posts

Read off `valueScores`, the list function `compute_value_scores` refines
(`compute_value_scores_spec`). A post's final score is

  adjusted × diversity × oon

where `adjusted` is its score after the exploration bonus and the cold-start
lift, `diversity` depends on how many of the author's posts rank above it, and
`oon` is the out-of-network weight or 1 (`valueScores_getD`).
-/

open Aeneas Aeneas.Std Result

namespace value_model

variable {R : Type} {I : Real R} (L : Laws I) (w : ValueModelWeights R) (ctx : QueryScoringContext R)
  (F : CandidateScoringInputs R → R) (B : R → R → R) (cs : List (CandidateScoringInputs R))
  (lift : Option (Nat × Nat))

/-- Each post's score after the exploration bonus and the cold-start lift. -/
def adjOf : List R := coldStart L (baseOf B (cs.map (weightedOf w F)) cs) lift

/-- The out-of-network multiplier. -/
def oonFactor (c : CandidateScoringInputs R) : R :=
  if oonB w c then ctx.effective_oon_weight else L.one

/-- Each post's diversity multiplier. -/
def divOf : List R := divs L w (cs.map (·.author_id)) (adjOf L w F B cs lift)

theorem adjOf_length : (adjOf L w F B cs lift).length = cs.length := by
  simp [adjOf, coldStart_length, baseOf]

theorem divOf_length : (divOf L w F B cs lift).length = cs.length := by
  unfold divOf divs; split <;> simp [poolCounts_length]

/-- **The formula.** -/
theorem valueScores_getD (i : Nat) (hi : i < cs.length) :
    (valueScores L w ctx F B cs lift).getD i L.zero =
      L.mul (L.mul ((adjOf L w F B cs lift).getD i L.zero) ((divOf L w F B cs lift).getD i L.zero))
        (oonFactor L w ctx cs[i]) := by
  have ha := adjOf_length L w F B cs lift
  have hd := divOf_length L w F B cs lift
  have hv : valueScores L w ctx F B cs lift =
      finalOf L (adjOf L w F B cs lift) (mults L w ctx cs (divOf L w F B cs lift)) cs := rfl
  rw [hv]
  generalize adjOf L w F B cs lift = adj at *
  generalize divOf L w F B cs lift = dv at *
  simp only [finalOf, mults, List.getD_eq_getElem?_getD, List.getElem?_map]
  rw [List.getElem?_eq_getElem (by simp; omega)]
  simp only [List.getElem_zip, List.getElem_map, Option.map_some, Option.getD_some]
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
  rfl

/-! ## The diversity floor -/

variable {L w} in
theorem divMult_ge_floor (hf1 : L.le w.author_diversity_floor L.one)
    (hp : ∀ e, L.le L.zero (L.powf w.author_diversity_decay e)) (k : Nat) :
    L.le w.author_diversity_floor (divMult L w k) := by
  unfold divMult
  have hm := L.mul_nonneg (L.sub_nonneg hf1) (hp (L.fromU32 ⟨BitVec.ofNat _ k⟩))
  exact L.le_trans (L.le_zero_add _) (L.add_mono hm (L.le_refl _))

variable {L w} in
theorem divOf_ge_floor (hf0 : L.le L.zero w.author_diversity_floor)
    (hf1 : L.le w.author_diversity_floor L.one)
    (hp : ∀ e, L.le L.zero (L.powf w.author_diversity_decay e)) (i : Nat) (hi : i < cs.length) :
    L.le w.author_diversity_floor ((divOf L w F B cs lift).getD i L.zero) := by
  have hd := divOf_length L w F B cs lift
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  unfold divOf divs
  split
  · simp only [List.getElem_map]; exact divMult_ge_floor hf1 hp _
  · simp only [List.getElem_replicate]; exact hf1

/-- **A post keeps at least the floor.** However many of the author's posts
rank above it, a post keeps at least `author_diversity_floor` (0.25 by
default) of its score. -/
theorem keeps_floor (hf0 : L.le L.zero w.author_diversity_floor)
    (hf1 : L.le w.author_diversity_floor L.one)
    (hp : ∀ e, L.le L.zero (L.powf w.author_diversity_decay e)) (i : Nat) (hi : i < cs.length)
    (hadj : L.le L.zero ((adjOf L w F B cs lift).getD i L.zero))
    (hoon : L.le L.zero (oonFactor L w ctx cs[i])) :
    L.le (L.mul (L.mul ((adjOf L w F B cs lift).getD i L.zero) w.author_diversity_floor)
        (oonFactor L w ctx cs[i]))
      ((valueScores L w ctx F B cs lift).getD i L.zero) := by
  rw [valueScores_getD L w ctx F B cs lift i hi]
  exact L.mul_mono_nonneg hoon (L.mul_mono (L.le_refl _)
    (divOf_ge_floor F B cs lift hf0 hf1 hp i hi) hadj hf0)

/-! ## Counting an author's earlier posts -/

theorem poolCountsPrefix_at (ids : List U64) (ord : List Nat) (hnd : ord.Nodup)
    (hb : ∀ a ∈ ord, a < ids.length) :
    ∀ j ≤ ord.length, ∀ p < j, (poolCountsPrefix ids ord j).getD (ord.getD p 0) 0 =
      countBefore ids ord p (ids.getD (ord.getD p 0) 0#u64) := by
  intro j
  induction j with
  | zero => intro _ p hp; omega
  | succ j ih =>
    intro hj p hp
    have hjl : j < ord.length := by omega
    have hget : ∀ q (hq : q < ord.length), ord.getD q 0 = ord[q] := by
      intro q hq; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]
    have hlen := poolCountsPrefix_length ids ord j
    have hbj : ord[j] < ids.length := hb _ (List.getElem_mem _)
    rw [poolCountsPrefix_succ]
    rcases (show p < j ∨ p = j by omega) with hpj | rfl
    · rw [hget p (by omega), hget j hjl] at *
      have hne : ord[p] ≠ ord[j] := by
        intro h; have := (List.Nodup.getElem_inj_iff hnd).1 h; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne), ← List.getD_eq_getElem?_getD]
      have := ih (by omega) p hpj
      rwa [hget p (by omega)] at this
    · rw [hget p hjl]
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]
      simp

theorem poolCounts_at (ids : List U64) (ord : List Nat) (hnd : ord.Nodup)
    (hb : ∀ a ∈ ord, a < ids.length) (p : Nat) (hp : p < ord.length) :
    (poolCounts ids ord).getD ord[p] 0 = countBefore ids ord p (ids.getD ord[p] 0#u64) := by
  have := poolCountsPrefix_at ids ord hnd hb ord.length le_rfl p hp
  simpa [poolCountsPrefix, poolCounts, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp] using this

theorem countBefore_mono (ids : List U64) (ord : List Nat) (a : U64) {j j' : Nat} (h : j ≤ j') :
    countBefore ids ord j a ≤ countBefore ids ord j' a := by
  unfold countBefore
  have : (ord.take j).Sublist (ord.take j') := by
    have e : (ord.take j').take j = ord.take j := by rw [List.take_take, Nat.min_eq_left h]
    rw [← e]; exact List.take_sublist _ _
  exact this.countP_le

theorem countBefore_lt (ids : List U64) (ord : List Nat) {p q : Nat} (hpq : p < q) (hp : p < ord.length) :
    countBefore ids ord p (ids.getD ord[p] 0#u64) < countBefore ids ord q (ids.getD ord[p] 0#u64) := by
  have h1 : countBefore ids ord (p + 1) (ids.getD ord[p] 0#u64) =
      countBefore ids ord p (ids.getD ord[p] 0#u64) + 1 := by
    simp only [countBefore, List.take_add_one, List.getElem?_eq_getElem hp, List.countP_append,
      Option.toList_some, List.countP_singleton, decide_true, ite_true]
  have := countBefore_mono ids ord (ids.getD ord[p] 0#u64) (show p + 1 ≤ q by omega)
  omega

theorem countBefore_le (ids : List U64) (ord : List Nat) (a : U64) (j : Nat) :
    countBefore ids ord j a ≤ j := by
  unfold countBefore; exact List.countP_le_length.trans (by simp)

/-! ## A later post never passes the author's first -/

/-- `decay^k` falls as `k` grows (for counts that fit in a `u32`). For the
default decay 0.5 these are exact powers of two. -/
def PowAnti (w : ValueModelWeights R) : Prop :=
  ∀ k k' : Nat, k ≤ k' → k' ≤ U32.max →
    L.le (L.powf w.author_diversity_decay (L.fromU32 ⟨BitVec.ofNat _ k'⟩))
      (L.powf w.author_diversity_decay (L.fromU32 ⟨BitVec.ofNat _ k⟩))

variable {L w} in
theorem divMult_anti (hf1 : L.le w.author_diversity_floor L.one)
    (hp : ∀ e, L.le L.zero (L.powf w.author_diversity_decay e)) (hpow : PowAnti L w)
    {k k' : Nat} (h : k ≤ k') (hk' : k' ≤ U32.max) :
    L.le (divMult L w k') (divMult L w k) := by
  unfold divMult
  refine L.add_mono ?_ (L.le_refl _)
  exact L.mul_mono (L.le_refl _) (hpow k k' h hk') (L.sub_nonneg hf1) (hp _)

/-- **A later post never passes the author's first.** Take two posts by the
same author, both in network or both out (so the same `oon` factor), with `a`
ranked above `b` by adjusted score. With diversity on, `b`'s final score is at
most `a`'s: the diversity discount only deepens down the author's list. -/
theorem never_passes_first (hdiv : w.enable_author_diversity = true)
    (hf0 : L.le L.zero w.author_diversity_floor) (hf1 : L.le w.author_diversity_floor L.one)
    (hp : ∀ e, L.le L.zero (L.powf w.author_diversity_decay e)) (hpow : PowAnti L w)
    (hoon0 : L.le L.zero ctx.effective_oon_weight) (hn : cs.length ≤ U32.max)
    (hadj0 : ∀ i < cs.length, L.le L.zero ((adjOf L w F B cs lift).getD i L.zero))
    (a b : Nat) (ha : a < cs.length) (hb : b < cs.length)
    (hab : ∃ p q : Nat, p < q ∧ (insSort L.ltb (adjOf L w F B cs lift))[p]? = some a ∧
      (insSort L.ltb (adjOf L w F B cs lift))[q]? = some b)
    (hauth : cs[a].author_id = cs[b].author_id) (hoon : oonB w cs[a] = oonB w cs[b]) :
    L.le ((valueScores L w ctx F B cs lift).getD b L.zero)
      ((valueScores L w ctx F B cs lift).getD a L.zero) := by
  obtain ⟨p, q, hpq, hpa, hqb⟩ := hab
  set adj := adjOf L w F B cs lift with hadj_def
  set o := insSort L.ltb adj with ho_def
  have hal : adj.length = cs.length := adjOf_length L w F B cs lift
  have hperm : o.Perm (List.range adj.length) := insSort_perm L.ltb adj
  have hol : o.length = cs.length := by rw [hperm.length_eq]; simp [hal]
  have hq : q < o.length := by by_contra h; simp [List.getElem?_eq_none (by omega : o.length ≤ q)] at hqb
  have hp' : p < o.length := by omega
  have hoa : o[p] = a := by simpa [List.getElem?_eq_getElem hp'] using hpa
  have hob : o[q] = b := by simpa [List.getElem?_eq_getElem hq] using hqb
  -- the adjusted scores are in order
  have hdesc := descending_ltb L adj L.zero
  have hadj : L.le (adj.getD b L.zero) (adj.getD a L.zero) := by
    have := List.pairwise_iff_getElem.1 hdesc p q hp' hq hpq
    rwa [hoa, hob] at this
  -- `b` has more of the author's posts above it
  have hnd : o.Nodup := hperm.nodup_iff.2 (List.nodup_range)
  have hids : ∀ x ∈ o, x < (cs.map (·.author_id)).length := by
    intro x hx; have := hperm.mem_iff.1 hx; simp at this; simp; omega
  have hauthD : (cs.map (·.author_id)).getD o[q] 0#u64 = (cs.map (·.author_id)).getD o[p] 0#u64 := by
    rw [hoa, hob]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha,
      List.getElem?_eq_getElem hb, hauth]
  have hdivAt : ∀ (r : Nat) (hr : r < o.length), (divOf L w F B cs lift).getD o[r] L.zero =
      divMult L w (countBefore (cs.map (·.author_id)) o r ((cs.map (·.author_id)).getD o[r] 0#u64)) := by
    intro r hr
    have hlt : o[r] < (poolCounts (cs.map (·.author_id)) o).length := by
      rw [poolCounts_length]; exact hids _ (List.getElem_mem _)
    have hpc := poolCounts_at (cs.map (·.author_id)) o hnd hids r hr
    simp only [divOf, divs, hdiv, ite_true, ← hadj_def, ← ho_def]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt,
      Option.map_some, Option.getD_some] at hpc ⊢
    rw [hpc]
  have hkq : countBefore (cs.map (·.author_id)) o q ((cs.map (·.author_id)).getD o[q] 0#u64) ≤ U32.max := by
    have := countBefore_le (cs.map (·.author_id)) o ((cs.map (·.author_id)).getD o[q] 0#u64) q; omega
  have hdivle : L.le ((divOf L w F B cs lift).getD b L.zero) ((divOf L w F B cs lift).getD a L.zero) := by
    rw [← hoa, ← hob, hdivAt p hp', hdivAt q hq, hauthD]
    exact divMult_anti hf1 hp hpow (countBefore_lt _ _ hpq hp').le (by rw [← hauthD]; exact hkq)
  -- put it together
  rw [valueScores_getD L w ctx F B cs lift a ha, valueScores_getD L w ctx F B cs lift b hb]
  have hof : oonFactor L w ctx cs[b] = oonFactor L w ctx cs[a] := by simp [oonFactor, hoon]
  have hof0 : L.le L.zero (oonFactor L w ctx cs[a]) := by
    unfold oonFactor; split
    · exact hoon0
    · exact L.zero_le_one
  rw [hof]
  exact L.mul_mono_nonneg hof0 (L.mul_mono hadj hdivle (hadj0 b hb)
    (L.le_trans hf0 (divOf_ge_floor F B cs lift hf0 hf1 hp b hb)))

/-! ## The out-of-network discount -/

/-- **Who pays the out-of-network discount.** Out-of-network posts always do.
In-network posts do only when they are replies or reposts and
`oon_rescore_in_network_replies_retweets` is on (it is by default). In-network
originals, and posts with unknown network status, keep 1. -/
theorem oonFactor_eq (c : CandidateScoringInputs R) :
    oonFactor L w ctx c =
      if c.in_network = some false ∨
          (c.in_network = some true ∧ w.oon_rescore_in_network_replies_retweets = true ∧
            (c.is_reply = true ∨ c.is_retweet = true))
      then ctx.effective_oon_weight else L.one := by
  unfold oonFactor oonB
  rcases c.in_network with _ | _ | _ <;> simp

/-! ## The cold-start lift -/

/-- **The cold-start lift is bounded by its target rank.** The lifted post
`idx` asks for rank `k`. Its score becomes the larger of its own and the
`k`-th best score (counting from 0), every other post keeps its score, and the
`k` posts ranked above position `k` all score at least that much. So the lift
never puts a post above the `k`-th best score. -/
theorem cold_start_bounded (idx k : Nat) (hlift : LiftOf cs lift) (hl : lift = some (idx, k))
    (hk : k < cs.length) :
    let base := baseOf B (cs.map (weightedOf w F)) cs
    let o := insSort L.totalLt base
    (∀ j ≠ idx, (adjOf L w F B cs lift).getD j L.zero = base.getD j L.zero) ∧
    (adjOf L w F B cs lift).getD idx L.zero =
      L.max (base.getD idx L.zero) (base.getD (o.getD k 0) L.zero) ∧
    (∀ p ≤ k, L.le (base.getD (o.getD k 0) L.zero) (base.getD (o.getD p 0) L.zero)) := by
  intro base o
  subst hl
  have hidx : idx < cs.length := liftRank_lt hlift.1
  have hbl : base.length = cs.length := by simp [base, baseOf]
  have hperm : o.Perm (List.range base.length) := insSort_perm L.totalLt base
  have hol : o.length = cs.length := by rw [hperm.length_eq]; simp [hbl]
  have hadj : adjOf L w F B cs (some (idx, k)) =
      base.set idx (L.max (base.getD idx L.zero) (base.getD (o.getD k 0) L.zero)) := by
    simp only [adjOf, coldStart, ← hbl] at *
    rw [if_pos (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    rw [hadj, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hj), ← List.getD_eq_getElem?_getD]
  · rw [hadj, List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]; rfl
  · intro p hp
    have hd := descending_totalLt L base L.zero
    rcases Nat.lt_or_eq_of_le hp with hp | rfl
    · have hol2 : (insSort L.totalLt base).length = cs.length := hol
      have := List.pairwise_iff_getElem.1 hd p k (by omega) (by omega) hp
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < o.length by omega),
        List.getElem?_eq_getElem (show p < o.length by omega)] using this
    · exact L.le_refl _

end value_model
