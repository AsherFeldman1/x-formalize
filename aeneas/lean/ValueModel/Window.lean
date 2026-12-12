import ValueModel.Creators
import ValueModel.LabelWindow
import ValueModel.Negative

/-!
# How far an escaped post can climb

`score_fresh_request` scores every post locally, fetches engagement-bait labels
for the top `limit` (200) by that score, strips the heads a label names, and
runs the batch step (`score_fresh_request_spec`). LabelWindow.lean shows a
labeled bait post that falls out of the window escapes its label. This file
bounds what the escape buys: an escaped post's score stays at or below that of
every post in the window that wasn't labeled (`score_fresh_request_escape`),
so it can only climb past labeled posts (`escaped_rank`). The same holds for
the final score against window posts the batch step treats alike
(`score_fresh_request_escape_final`); LabelWindow.lean's bait post lands
exactly at that bound, 201st.
-/

open Aeneas Aeneas.Std Result

namespace value_model

variable {R : Type}

/-! ## The label step as list functions -/

/-- `exclude_ineligible_heads`: drop the heads the label names. -/
def exclPS (l : EngagementIneligible) (ps : PhoenixScores R) : PhoenixScores R :=
  let ps1 := if l.reply then { ps with reply_score := none } else ps
  let ps2 := if l.share then
    { ps1 with share_score := none, share_via_dm_score := none, share_via_copy_link_score := none }
    else ps1
  if l.click then { ps2 with click_score := none, click_dwell_time := none } else ps2

@[step]
theorem exclude_ineligible_heads_spec (l : EngagementIneligible) (ps : PhoenixScores R) :
    exclude_ineligible_heads l ps ⦃ r => r.2 = exclPS l ps ⦄ := by
  unfold exclude_ineligible_heads exclPS
  rcases l with ⟨_ | _, _ | _, _ | _⟩ <;> simp

theorem exclPS_idem (l : EngagementIneligible) (ps : PhoenixScores R) :
    exclPS l (exclPS l ps) = exclPS l ps := by
  rcases l with ⟨_ | _, _ | _, _ | _⟩ <;> simp [exclPS]

/-- Whether a label names any head. -/
def isLabeled (l : EngagementIneligible) : Bool := l.reply || l.share || l.click

theorem exclPS_unlabeled {l : EngagementIneligible} (h : isLabeled l = false) (ps : PhoenixScores R) :
    exclPS l ps = ps := by
  rcases l with ⟨_ | _, _ | _, _ | _⟩ <;> simp_all [isLabeled, exclPS]

/-- Post `i` with its label applied (posts past the end of `labels` have none). -/
def labelCand (labels : List EngagementIneligible) (i : Nat) (c : CandidateScoringInputs R) :
    CandidateScoringInputs R :=
  { c with phoenix_scores := exclPS (labels.getD i noLabel) c.phoenix_scores }

theorem labelCand_idem (labels : List EngagementIneligible) (i : Nat) (c : CandidateScoringInputs R) :
    labelCand labels i (labelCand labels i c) = labelCand labels i c := by
  simp [labelCand, exclPS_idem]

theorem labelCand_unlabeled {labels : List EngagementIneligible} {i : Nat}
    (h : isLabeled (labels.getD i noLabel) = false) (c : CandidateScoringInputs R) :
    labelCand labels i c = c := by
  unfold labelCand; rw [exclPS_unlabeled h]

/-- The candidates after the label step: posts in `top` get their labels. -/
def labelWindow (labels : List EngagementIneligible) (top : List Nat) (cs : List (CandidateScoringInputs R)) :
    List (CandidateScoringInputs R) :=
  cs.mapIdx fun i c => if i ∈ top then labelCand labels i c else c

theorem labelWindow_length (labels : List EngagementIneligible) (top : List Nat)
    (cs : List (CandidateScoringInputs R)) : (labelWindow labels top cs).length = cs.length := by
  simp [labelWindow]

theorem labelWindow_getElem (labels : List EngagementIneligible) (top : List Nat)
    (cs : List (CandidateScoringInputs R)) (i : Nat) (hi : i < (labelWindow labels top cs).length) :
    (labelWindow labels top cs)[i] =
      if i ∈ top then labelCand labels i (cs[i]'(by simpa [labelWindow] using hi)) else cs[i]'(by simpa [labelWindow] using hi) := by
  simp [labelWindow]

theorem labelWindow_snoc (labels : List EngagementIneligible) (top : List Nat) (t : Nat)
    (cs : List (CandidateScoringInputs R)) (ht : t < cs.length) :
    labelWindow labels (top ++ [t]) cs =
      (labelWindow labels top cs).set t (labelCand labels t ((labelWindow labels top cs)[t]'(by
        simpa [labelWindow_length] using ht))) := by
  apply List.ext_getElem (by simp [labelWindow_length])
  intro i h1 h2
  simp only [List.getElem_set, labelWindow, List.getElem_mapIdx]
  by_cases hit : t = i
  · subst hit
    simp only [ite_true, List.mem_append, List.mem_singleton, or_true]
    split <;> simp [labelCand_idem]
  · simp [hit, Ne.symm hit]

theorem labelWindow_snoc_out (labels : List EngagementIneligible) (top : List Nat) (t : Nat)
    (cs : List (CandidateScoringInputs R)) (ht : cs.length ≤ t) :
    labelWindow labels (top ++ [t]) cs = labelWindow labels top cs := by
  apply List.ext_getElem (by simp [labelWindow_length])
  intro i h1 h2
  rw [labelWindow_getElem, labelWindow_getElem]
  have : i ≠ t := by simp [labelWindow_length] at h1; omega
  simp [this]

theorem labelWindow_snoc_unlabeled (labels : List EngagementIneligible) (top : List Nat) (t : Nat)
    (cs : List (CandidateScoringInputs R)) (ht : labels.length ≤ t) :
    labelWindow labels (top ++ [t]) cs = labelWindow labels top cs := by
  apply List.ext_getElem (by simp [labelWindow_length])
  intro i h1 h2
  rw [labelWindow_getElem, labelWindow_getElem]
  by_cases hit : i = t
  · subst hit
    have hl : isLabeled (labels.getD i noLabel) = false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none ht]; rfl
    simp [labelCand_unlabeled hl]
  · simp [hit]

/-! ## `fuse_heads` never fails

The theorems below assume `fuse_heads` returns a score for every post. It
does, for additive weights whose negative weights are `≤ 0` and whose offset
sums are in order (true of the defaults). -/

theorem fuse_heads_total {I : Real R} (L : Laws I) (w : ValueModelWeights R) {t n : R}
    (hmul : w.multiplicative = false)
    (ht : ValueModelWeights.offset_total_sum I w = ok t)
    (hn : ValueModelWeights.offset_negative_sum I w = ok n)
    (hn0 : L.le L.zero n) (hnt : L.le n t)
    (wni : L.le w.not_interested L.zero) (wba : L.le w.block_author L.zero)
    (wma : L.le w.mute_author L.zero) (wrp : L.le w.report L.zero)
    (wnd : L.le w.not_dwelled L.zero) :
    ∃ F : CandidateScoringInputs R → R, ∀ c, fuse_heads I w c = ok (F c) := by
  have h : ∀ c, ∃ x, fuse_heads I w c = ok x := by
    intro c
    have hc : withNegative c c.phoenix_scores.not_interested_score c.phoenix_scores.block_author_score
        c.phoenix_scores.mute_author_score c.phoenix_scores.report_score
        c.phoenix_scores.not_dwelled_score = c := rfl
    obtain ⟨a, -, ha, -, -⟩ := compute_weighted_score_anti L w c (L.le_refl _) (L.le_refl _)
      (L.le_refl _) (L.le_refl _) (L.le_refl _) wni wba wma wrp wnd
    rw [hc] at ha
    obtain ⟨b, -, hb, -, -⟩ := offset_score_mono L ht hn hn0 hnt (L.le_refl a)
    exact ⟨b, by simp [fuse_heads, hmul, ha, hb]⟩
  exact ⟨fun c => (h c).choose, fun c => (h c).choose_spec⟩

/-! ## The extracted loops -/

theorem local_loop_spec {I : Real R} (w : ValueModelWeights R) (F : CandidateScoringInputs R → R)
    (cands : Slice (CandidateScoringInputs R)) (hF : ∀ c ∈ cands.val, fuse_heads I w c = ok (F c))
    (v : alloc.vec.Vec R) (i : Usize) (hi : i.val ≤ cands.length)
    (h : v.val = (cands.val.take i.val).map F) :
    score_fresh_request_loop0 I w cands v i ⦃ r => r.val = cands.val.map F ⦄ := by
  unfold score_fresh_request_loop0
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec R × Usize) => cands.length - p.2.val)
    (fun p => p.2.val ≤ cands.length ∧ p.1.val = (cands.val.take p.2.val).map F)
  · rintro ⟨u, j⟩ ⟨hj, hu⟩
    simp only at hj hu
    unfold score_fresh_request_loop0.body
    have hul : u.val.length = j.val := by rw [hu]; simp; scalar_tac
    dsimp only
    split
    · step
      have hc : csi ∈ cands.val := by rw [csi_post]; exact List.getElem_mem _
      have hfc : fuse_heads I w csi ⦃ r => r = F csi ⦄ := by rw [hF csi hc]; simp
      step with hfc
      step*
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [local1_post, hu, i2_post, t_post, csi_post, List.take_add_one,
        List.getElem?_eq_getElem (show j.val < cands.val.length by scalar_tac)]
      simp only [List.map_append, Option.toList_some, List.map_cons, List.map_nil]
    · step*
      have : j.val = cands.length := by scalar_tac
      rw [hu, this]; simp
  · exact ⟨hi, h⟩

/-- The window: the top `limit` posts by local score, in `total_cmp` order. -/
def window {I : Real R} (L : Laws I) (F : CandidateScoringInputs R → R)
    (cs : List (CandidateScoringInputs R)) (limit : Nat) : List Nat :=
  (insSort L.totalLt (cs.map F)).take limit

theorem top_loop_spec (limit : Usize) (order : alloc.vec.Vec Usize) (top : alloc.vec.Vec Usize) (i : Usize)
    (hi : i.val ≤ order.length) (hil : i.val ≤ limit.val)
    (h : top.val = order.val.take i.val) :
    top_by_weighted_loop limit order top i ⦃ r => r.val = order.val.take limit.val ⦄ := by
  unfold top_by_weighted_loop
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec Usize × Usize) => order.length - p.2.val)
    (fun p => p.2.val ≤ order.length ∧ p.2.val ≤ limit.val ∧ p.1.val = order.val.take p.2.val)
  · rintro ⟨u, j⟩ ⟨hj, hjl, hu⟩
    simp only at hj hjl hu
    unfold top_by_weighted_loop.body
    have hul : u.val.length = j.val := by rw [hu]; simp; scalar_tac
    dsimp only
    split
    · split
      · step*
        refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
        rw [top1_post, hu, i3_post, List.take_add_one, List.getElem?_eq_getElem (by scalar_tac)]
        simp [i2_post]
      · step*
    · step*
      rw [hu, List.take_of_length_le (by scalar_tac), List.take_of_length_le (by scalar_tac)]
  · exact ⟨hi, hil, h⟩

theorem top_by_weighted_spec {I : Real R} (L : Laws I) (s : Slice R) (limit : Usize) :
    top_by_weighted I s limit ⦃ r => r.val.map (·.val) = (insSort L.totalLt s.val).take limit.val ⦄ := by
  unfold top_by_weighted
  step with indices_by_score_desc_spec L s true
  step with top_loop_spec limit order (alloc.vec.Vec.new Usize) 0#usize (by simp) (by simp)
    (by simp [alloc.vec.Vec.new])
  rw [r_post, List.map_take, order_post]
  simp

theorem label_loop_spec (cands : Slice (CandidateScoringInputs R)) (labels : Slice EngagementIneligible)
    (top : alloc.vec.Vec Usize) (cur : Slice (CandidateScoringInputs R)) (j : Usize)
    (hj : j.val ≤ top.length)
    (h : cur.val = labelWindow labels.val ((top.val.take j.val).map (·.val)) cands.val) :
    score_fresh_request_loop1 cur labels top j ⦃ r =>
      r.val = labelWindow labels.val (top.val.map (·.val)) cands.val ⦄ := by
  unfold score_fresh_request_loop1
  apply loop.spec_decr_nat (fun (p : Slice (CandidateScoringInputs R) × Usize) => top.length - p.2.val)
    (fun p => p.2.val ≤ top.length ∧
      p.1.val = labelWindow labels.val ((top.val.take p.2.val).map (·.val)) cands.val)
  · rintro ⟨u, k⟩ ⟨hk, hu⟩
    simp only at hk hu
    unfold score_fresh_request_loop1.body
    have hul : u.val.length = cands.val.length := by rw [hu, labelWindow_length]
    dsimp only
    split
    · step
      have hsnoc : (top.val.take (k.val + 1)).map (·.val) =
          (top.val.take k.val).map (·.val) ++ [i1.val] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (show k.val < top.val.length by scalar_tac)]
        simp only [List.map_append, Option.toList_some, List.map_cons, List.map_nil, i1_post]
      split
      · split
        · step
          step
          rcases x with ⟨csi, back⟩
          simp only at x_post x_post1 ⊢
          step with exclude_ineligible_heads_spec as ⟨res, hres⟩
          rcases res with ⟨arr, ps⟩
          simp only at hres ⊢
          step*
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          have hi1 : i1.val < cands.val.length := by scalar_tac
          have hil : i1.val < labels.val.length := by scalar_tac
          rw [x_post1, Slice.set_val_eq, j1_post, hsnoc, labelWindow_snoc _ _ _ _ hi1]
          subst_vars
          simp only [hu]
          congr 1
          simp only [labelCand, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hil, Option.getD_some]
        · step*
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          rw [j1_post, hsnoc, labelWindow_snoc_unlabeled _ _ _ _ (by scalar_tac), hu]
      · step*
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [j1_post, hsnoc, labelWindow_snoc_out _ _ _ _ (by scalar_tac), hu]
    · step*
      rw [hu, List.take_of_length_le (by scalar_tac)]
  · exact ⟨hj, h⟩

theorem labelWindow_nil (labels : List EngagementIneligible) (cs : List (CandidateScoringInputs R)) :
    labelWindow labels [] cs = cs := by
  apply List.ext_getElem (by simp [labelWindow_length])
  intro i h1 h2
  rw [labelWindow_getElem]; simp

/-- **The request, as a list function.** `score_fresh_request` labels the
posts in the window and returns the batch step on the result. -/
theorem score_fresh_request_spec {I : Real R} (L : Laws I) (w : ValueModelWeights R)
    (ctx : QueryScoringContext R) (cands : Slice (CandidateScoringInputs R))
    (labels : Slice EngagementIneligible) (limit : Usize)
    (F : CandidateScoringInputs R → R) (B : R → R → R)
    (hF : ∀ c, fuse_heads I w c = ok (F c))
    (hB : ∀ x b, add_exploration_bonus I x b w = ok (B x b))
    (hpre : w.multiplier_pre_offset = false)
    (ho : ctx.oon_factors = none) (hin : ctx.in_network_factors = none)
    (hn : cands.length ≤ U32.max) :
    score_fresh_request I w ctx cands labels limit ⦃ r =>
      r.2.val = labelWindow labels.val (window L F cands.val limit.val) cands.val ∧
      r.1.weighted.val = r.2.val.map (weightedOf w F) ∧
      ∃ lift, LiftOf r.2.val lift ∧ r.1.scores.val = valueScores L w ctx F B r.2.val lift ⦄ := by
  unfold score_fresh_request
  step with local_loop_spec w F cands (fun c _ => hF c) (alloc.vec.Vec.new R) 0#usize (by simp)
    (by simp [alloc.vec.Vec.new])
  step with top_by_weighted_spec L (alloc.vec.Vec.deref «local») limit
  step with label_loop_spec cands labels top cands 0#usize (by simp) (by simp [labelWindow_nil])
  have hwin : top.val.map (·.val) = window L F cands.val limit.val := by
    rw [top_post]; simp [window, alloc.vec.Vec.deref, local_post]
  rw [hwin] at candidates1_post
  have hl : candidates1.length ≤ U32.max := by
    have : candidates1.val.length = cands.val.length := by rw [candidates1_post, labelWindow_length]
    simp only [Slice.length] at hn ⊢; omega
  step with compute_value_scores_spec L w ctx candidates1 F B (fun c _ => hF c) hB hpre ho hin hl
  exact ⟨candidates1_post, vs_post, lift, vs_post1, vs_post2⟩

/-! ## What an escaped post can pass -/

section escape
variable {I : Real R} (L : Laws I) (F : CandidateScoringInputs R → R)
  (cs : List (CandidateScoringInputs R)) (limit : Nat)

theorem window_perm : (insSort L.totalLt (cs.map F)).Perm (List.range cs.length) := by
  simpa using insSort_perm L.totalLt (cs.map F)

theorem window_nodup : (window L F cs limit).Nodup :=
  ((window_perm L F cs).nodup_iff.2 List.nodup_range).sublist (List.take_sublist _ _)

theorem window_length : (window L F cs limit).length = min limit cs.length := by
  simp [window, (window_perm L F cs).length_eq]

theorem window_lt {k : Nat} (hk : k ∈ window L F cs limit) : k < cs.length := by
  have := (window_perm L F cs).mem_iff.1 (List.mem_of_mem_take hk)
  simpa using this

/-- Every post in the window scores at least as high locally as every post
outside it. -/
theorem window_above {e k : Nat} (he : e < cs.length) (hk : k < cs.length)
    (hew : e ∉ window L F cs limit) (hkw : k ∈ window L F cs limit) :
    L.le (F cs[e]) (F cs[k]) := by
  have hperm := window_perm L F cs
  obtain ⟨q, hq, hoq⟩ := List.mem_iff_getElem.1 hkw
  obtain ⟨p, hp, hop⟩ := List.mem_iff_getElem.1 (hperm.mem_iff.2 (by simpa using he))
  simp only [window, List.length_take, List.getElem_take] at hq hoq
  have hpq : q < p := by
    by_contra hc
    apply hew
    rw [List.mem_iff_getElem]
    refine ⟨p, by simp [window]; omega, ?_⟩
    simpa [window] using hop
  have hd := List.pairwise_iff_getElem.1 (descending_totalLt L (cs.map F) L.zero) q p
    (by omega) hp hpq
  simp only [hoq, hop] at hd
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he,
    List.getElem?_eq_getElem hk] using hd

variable (w : ValueModelWeights R) (labels : List EngagementIneligible)

/-- **An escaped post stays below every unlabeled post in the window.** On a
fresh request (no cached scores), take a post `e` that missed the window and a
post `k` that made it without a label. After the label step, `e`'s score is
at most `k`'s. So escaping only lets a post pass labeled posts. -/
theorem escaped_stays_below (hfresh : ∀ c ∈ cs, c.weighted_score = none)
    {e k : Nat} (he : e < cs.length) (hk : k < cs.length)
    (hew : e ∉ window L F cs limit) (hkw : k ∈ window L F cs limit)
    (hkl : isLabeled (labels.getD k noLabel) = false) :
    let ws := (labelWindow labels (window L F cs limit) cs).map (weightedOf w F)
    L.le (ws.getD e L.zero) (ws.getD k L.zero) := by
  intro ws
  have hl := labelWindow_length labels (window L F cs limit) cs
  have hwe : ws.getD e L.zero = F cs[e] := by
    simp only [ws, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (show e < (labelWindow labels (window L F cs limit) cs).length by omega),
      Option.map_some, Option.getD_some, labelWindow_getElem, hew, ite_false, weightedOf,
      hfresh _ (List.getElem_mem he)]
  have hwk : ws.getD k L.zero = F cs[k] := by
    simp only [ws, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (show k < (labelWindow labels (window L F cs limit) cs).length by omega),
      Option.map_some, Option.getD_some, labelWindow_getElem, hkw, ite_true, labelCand_unlabeled hkl,
      weightedOf, hfresh _ (List.getElem_mem hk)]
  rw [hwe, hwk]
  exact window_above L F cs limit he hk hew hkw

/-- **How far it can climb.** If `m` posts in the window were labeled, an
escaped post still scores at most as high as `min limit n - m` other posts. -/
theorem escaped_rank (hfresh : ∀ c ∈ cs, c.weighted_score = none)
    {e : Nat} (he : e < cs.length) (hew : e ∉ window L F cs limit) :
    let ws := (labelWindow labels (window L F cs limit) cs).map (weightedOf w F)
    ∃ ks : List Nat, ks.Nodup ∧ e ∉ ks ∧
      (∀ k ∈ ks, k < cs.length ∧ L.le (ws.getD e L.zero) (ws.getD k L.zero)) ∧
      min limit cs.length ≤
        ks.length + ((window L F cs limit).filter fun k => isLabeled (labels.getD k noLabel)).length := by
  intro ws
  refine ⟨(window L F cs limit).filter fun k => !isLabeled (labels.getD k noLabel),
    (window_nodup L F cs limit).filter _, fun h => hew (List.mem_of_mem_filter h), ?_, ?_⟩
  · intro k hk
    have hkw := List.mem_of_mem_filter hk
    have hkl : isLabeled (labels.getD k noLabel) = false := by simpa using (List.mem_filter.1 hk).2
    exact ⟨window_lt L F cs limit hkw,
      escaped_stays_below L F cs limit w labels hfresh he (window_lt L F cs limit hkw) hew hkw hkl⟩
  · rw [← window_length L F cs limit,
      List.length_eq_length_filter_add (fun k => isLabeled (labels.getD k noLabel))]
    omega

end escape

/-! ## The final score -/

section final
variable {I : Real R} (L : Laws I) (w : ValueModelWeights R) (ctx : QueryScoringContext R)
  (F : CandidateScoringInputs R → R) (B : R → R → R) (cs : List (CandidateScoringInputs R))

/-- With diversity on, post `i`'s multiplier is `divMult` of the number of
the author's posts ranked above it. -/
theorem divOf_at (hdiv : w.enable_author_diversity = true) (lift : Option (Nat × Nat))
    (i : Nat) (hi : i < cs.length) :
    let o := insSort L.ltb (adjOf L w F B cs lift)
    ∃ p, ∃ hp : p < o.length, o[p] = i ∧ (divOf L w F B cs lift).getD i L.zero =
      divMult L w (countBefore (cs.map (·.author_id)) o p ((cs.map (·.author_id)).getD i 0#u64)) := by
  intro o
  have hal : (adjOf L w F B cs lift).length = cs.length := adjOf_length L w F B cs lift
  have hperm : o.Perm (List.range (adjOf L w F B cs lift).length) := insSort_perm L.ltb _
  have hnd : o.Nodup := hperm.nodup_iff.2 List.nodup_range
  have hids : ∀ x ∈ o, x < (cs.map (·.author_id)).length := by
    intro x hx; have := hperm.mem_iff.1 hx; simp at this; simp; omega
  obtain ⟨p, hp, hop⟩ := List.mem_iff_getElem.1 (hperm.mem_iff.2 (by simpa [hal] using hi))
  refine ⟨p, hp, hop, ?_⟩
  have hlt : o[p] < (poolCounts (cs.map (·.author_id)) o).length := by
    rw [poolCounts_length]; exact hids _ (List.getElem_mem _)
  have hpc := poolCounts_at (cs.map (·.author_id)) o hnd hids p hp
  simp only [divOf, divs, hdiv, ite_true]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt,
    Option.getD_some] at hpc ⊢
  rw [← hop]
  have ho : insSort L.ltb (adjOf L w F B cs lift) = o := rfl
  rw [ho, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some, hpc]

/-- No post's diversity multiplier beats an author's first post's. -/
theorem divOf_le_first (hdiv : w.enable_author_diversity = true)
    (hf1 : L.le w.author_diversity_floor L.one)
    (hp : ∀ e, L.le L.zero (L.powf w.author_diversity_decay e)) (hpow : PowAnti L w)
    (hn : cs.length ≤ U32.max) (lift : Option (Nat × Nat)) (i : Nat) (hi : i < cs.length) :
    L.le ((divOf L w F B cs lift).getD i L.zero) (divMult L w 0) := by
  obtain ⟨p, hp', -, hd⟩ := divOf_at L w F B cs hdiv lift i hi
  rw [hd]
  have hpl : (insSort L.ltb (adjOf L w F B cs lift)).length = cs.length := by
    rw [(insSort_perm L.ltb _).length_eq]; simp [adjOf_length]
  have := countBefore_le (cs.map (·.author_id)) (insSort L.ltb (adjOf L w F B cs lift))
    ((cs.map (·.author_id)).getD i 0#u64) p
  exact divMult_anti hf1 hp hpow (Nat.zero_le _) (by omega)

/-- A post whose author has no other post in the request gets the first-post
multiplier. -/
theorem divOf_sole (hdiv : w.enable_author_diversity = true) (lift : Option (Nat × Nat))
    (k : Nat) (hk : k < cs.length)
    (hsole : ∀ j (hj : j < cs.length), j ≠ k → cs[j].author_id ≠ cs[k].author_id) :
    (divOf L w F B cs lift).getD k L.zero = divMult L w 0 := by
  obtain ⟨p, hp, hop, hd⟩ := divOf_at L w F B cs hdiv lift k hk
  rw [hd]
  congr 1
  set o := insSort L.ltb (adjOf L w F B cs lift)
  have hperm : o.Perm (List.range (adjOf L w F B cs lift).length) := insSort_perm L.ltb _
  have hal : (adjOf L w F B cs lift).length = cs.length := adjOf_length L w F B cs lift
  have hnd : o.Nodup := hperm.nodup_iff.2 List.nodup_range
  unfold countBefore
  rw [List.countP_eq_zero]
  intro x hx
  have hxo : x ∈ o := List.mem_of_mem_take hx
  have hxn : x < cs.length := by have := hperm.mem_iff.1 hxo; simp at this; omega
  have hxk : x ≠ k := by
    rintro rfl
    obtain ⟨q, hq, hoq⟩ := List.mem_iff_getElem.1 hx
    simp only [List.length_take, List.getElem_take] at hq hoq
    have := (List.Nodup.getElem_inj_iff hnd).1 (hoq.trans hop.symm)
    omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hxn, List.getElem?_eq_getElem hk,
    hsole x hxn hxk]

/-- `add_exploration_bonus` with no bonus returns the score unchanged. -/
theorem B_zero (hB : ∀ x b, add_exploration_bonus I x b w = ok (B x b)) (x : R) : B x L.zero = x := by
  have h := hB x L.zero
  have heq : L.eqb L.zero L.zero = true := (L.eqb_iff _ _).2 ⟨L.le_refl _, L.le_refl _⟩
  simp [add_exploration_bonus, L.zero_eq, L.eq_eq, heq] at h
  exact h.symm

/-- Final scores follow scores before the batch step, for two posts with no
bonus or lift and the same network treatment, when the higher one's author
has no other post. -/
theorem final_le (hB : ∀ x b, add_exploration_bonus I x b w = ok (B x b))
    (hdiv : w.enable_author_diversity = true)
    (hf0 : L.le L.zero w.author_diversity_floor) (hf1 : L.le w.author_diversity_floor L.one)
    (hp : ∀ e, L.le L.zero (L.powf w.author_diversity_decay e)) (hpow : PowAnti L w)
    (hoon0 : L.le L.zero ctx.effective_oon_weight) (hn : cs.length ≤ U32.max)
    {e k : Nat} (he : e < cs.length) (hk : k < cs.length)
    (hbe : cs[e].author_exploration_bonus = L.zero) (hbk : cs[k].author_exploration_bonus = L.zero)
    (hoon : oonB w cs[e] = oonB w cs[k])
    (hsole : ∀ j (hj : j < cs.length), j ≠ k → cs[j].author_id ≠ cs[k].author_id)
    (he0 : L.le L.zero (weightedOf w F cs[e]))
    (hle : L.le (weightedOf w F cs[e]) (weightedOf w F cs[k])) :
    L.le ((valueScores L w ctx F B cs none).getD e L.zero)
      ((valueScores L w ctx F B cs none).getD k L.zero) := by
  have hadj : ∀ i (hi : i < cs.length), cs[i].author_exploration_bonus = L.zero →
      (adjOf L w F B cs none).getD i L.zero = weightedOf w F cs[i] := by
    intro i hi hb
    simp only [adjOf, coldStart, baseOf, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (show i < (List.zip (List.map (weightedOf w F) cs) cs).length by simpa),
      List.getElem_zip, List.getElem_map, Option.map_some, Option.getD_some, hb, B_zero L w B hB]
  rw [valueScores_getD L w ctx F B cs none e he, valueScores_getD L w ctx F B cs none k hk,
    hadj e he hbe, hadj k hk hbk, divOf_sole L w F B cs hdiv none k hk hsole]
  have hof : oonFactor L w ctx cs[e] = oonFactor L w ctx cs[k] := by simp [oonFactor, hoon]
  have hof0 : L.le L.zero (oonFactor L w ctx cs[k]) := by
    unfold oonFactor; split
    · exact hoon0
    · exact L.zero_le_one
  rw [hof]
  exact L.mul_mono_nonneg hof0 (L.mul_mono hle (divOf_le_first L w F B cs hdiv hf1 hp hpow hn none e he)
    he0 (L.le_trans hf0 (divOf_ge_floor F B cs none hf0 hf1 hp e he)))

end final

/-! ## Against the extracted code -/

theorem labelWindow_field {α : Type} (f : CandidateScoringInputs R → α)
    (hf : ∀ c (ps : PhoenixScores R), f { c with phoenix_scores := ps } = f c)
    (labels : List EngagementIneligible) (top : List Nat) (cs : List (CandidateScoringInputs R))
    (i : Nat) (hi : i < (labelWindow labels top cs).length) :
    f (labelWindow labels top cs)[i] = f (cs[i]'(by simpa [labelWindow_length] using hi)) := by
  rw [labelWindow_getElem]; split
  · exact hf _ _
  · rfl

/-- **An escaped post stays below every unlabeled post in the window**, for
`score_fresh_request` itself. Take a fresh request (no cached scores) and the
window it computes: the top `limit` posts by local score. A post `e` outside
the window ends with a score at most that of any post `k` inside it that had
no label. -/
theorem score_fresh_request_escape {I : Real R} (L : Laws I) (w : ValueModelWeights R)
    (ctx : QueryScoringContext R) (cands : Slice (CandidateScoringInputs R))
    (labels : Slice EngagementIneligible) (limit : Usize)
    (F : CandidateScoringInputs R → R) (B : R → R → R)
    (hF : ∀ c, fuse_heads I w c = ok (F c))
    (hB : ∀ x b, add_exploration_bonus I x b w = ok (B x b))
    (hpre : w.multiplier_pre_offset = false)
    (ho : ctx.oon_factors = none) (hin : ctx.in_network_factors = none)
    (hn : cands.length ≤ U32.max) (hfresh : ∀ c ∈ cands.val, c.weighted_score = none) :
    score_fresh_request I w ctx cands labels limit ⦃ r =>
      ∀ e k, e < cands.val.length → k < cands.val.length →
        e ∉ window L F cands.val limit.val → k ∈ window L F cands.val limit.val →
        isLabeled (labels.val.getD k noLabel) = false →
        L.le (r.1.weighted.val.getD e L.zero) (r.1.weighted.val.getD k L.zero) ⦄ := by
  apply WP.spec_mono (score_fresh_request_spec L w ctx cands labels limit F B hF hB hpre ho hin hn)
  rintro r ⟨h2, hw, -⟩ e k he hk hew hkw hkl
  rw [hw, h2]
  exact escaped_stays_below L F cands.val limit.val w labels.val hfresh he hk hew hkw hkl

/-- **The same bound on the final score.** The batch step after the label
step can reorder posts (author diversity, the out-of-network weight, the
cold-start lift, exploration bonuses), so this needs two posts it treats
alike: no lifts in the request, no bonus on either post, the same network
treatment, and `k`'s author with no other post in the request. Then the
escaped post's final score is at most `k`'s. -/
theorem score_fresh_request_escape_final {I : Real R} (L : Laws I) (w : ValueModelWeights R)
    (ctx : QueryScoringContext R) (cands : Slice (CandidateScoringInputs R))
    (labels : Slice EngagementIneligible) (limit : Usize)
    (F : CandidateScoringInputs R → R) (B : R → R → R)
    (hF : ∀ c, fuse_heads I w c = ok (F c))
    (hB : ∀ x b, add_exploration_bonus I x b w = ok (B x b))
    (hpre : w.multiplier_pre_offset = false)
    (ho : ctx.oon_factors = none) (hin : ctx.in_network_factors = none)
    (hn : cands.length ≤ U32.max) (hfresh : ∀ c ∈ cands.val, c.weighted_score = none)
    (hnolift : ∀ c ∈ cands.val, c.cold_start_lift_to_rank = none)
    (hdiv : w.enable_author_diversity = true)
    (hf0 : L.le L.zero w.author_diversity_floor) (hf1 : L.le w.author_diversity_floor L.one)
    (hp : ∀ e, L.le L.zero (L.powf w.author_diversity_decay e)) (hpow : PowAnti L w)
    (hoon0 : L.le L.zero ctx.effective_oon_weight) :
    score_fresh_request I w ctx cands labels limit ⦃ r =>
      ∀ e k (he : e < cands.val.length) (hk : k < cands.val.length),
        e ∉ window L F cands.val limit.val → k ∈ window L F cands.val limit.val →
        isLabeled (labels.val.getD k noLabel) = false →
        cands.val[e].author_exploration_bonus = L.zero →
        cands.val[k].author_exploration_bonus = L.zero →
        oonB w cands.val[e] = oonB w cands.val[k] →
        (∀ j (hj : j < cands.val.length), j ≠ k → cands.val[j].author_id ≠ cands.val[k].author_id) →
        L.le L.zero (F cands.val[e]) →
        L.le (r.1.scores.val.getD e L.zero) (r.1.scores.val.getD k L.zero) ⦄ := by
  apply WP.spec_mono (score_fresh_request_spec L w ctx cands labels limit F B hF hB hpre ho hin hn)
  rintro r ⟨h2, -, lift, hlift, hs⟩ e k he hk hew hkw hkl hbe hbk hoon hsole he0
  set win := window L F cands.val limit.val
  set cs := labelWindow labels.val win cands.val with hcs
  have hl : cs.length = cands.val.length := labelWindow_length _ _ _
  rw [h2] at hlift hs
  -- no post asks for a lift, so there is none
  have hnone : lift = none := by
    rcases lift with _ | ⟨i, q⟩
    · rfl
    · exfalso
      have h1 := hlift.1
      unfold liftRank at h1
      rcases Nat.lt_or_ge i cs.length with hi | hi
      · have hc : (cs[i]'hi).cold_start_lift_to_rank = none :=
          (labelWindow_field (·.cold_start_lift_to_rank) (fun _ _ => rfl) labels.val win cands.val i hi).trans
            (hnolift _ (List.getElem_mem _))
        rw [List.getElem?_eq_getElem hi] at h1
        simp [hc] at h1
      · rw [List.getElem?_eq_none hi] at h1; simp at h1
  subst hnone
  rw [hs]
  have hfield := fun {α : Type} (f : CandidateScoringInputs R → α)
    (hf : ∀ c (ps : PhoenixScores R), f { c with phoenix_scores := ps } = f c) i (hi : i < cs.length) =>
    labelWindow_field f hf labels.val win cands.val i hi
  have hwe : weightedOf w F (cs[e]'(by omega)) = F cands.val[e] := by
    simp only [cs, labelWindow_getElem, hew, ite_false, weightedOf, hfresh _ (List.getElem_mem he)]
  have hwk : weightedOf w F (cs[k]'(by omega)) = F cands.val[k] := by
    simp only [cs, labelWindow_getElem, hkw, ite_true, labelCand_unlabeled hkl, weightedOf,
      hfresh _ (List.getElem_mem hk)]
  apply final_le L w ctx F B cs hB hdiv hf0 hf1 hp hpow hoon0 (by simp only [Slice.length] at hn; omega)
    (by omega) (by omega)
  · rw [hfield (·.author_exploration_bonus) (fun _ _ => rfl) e (by omega)]; exact hbe
  · rw [hfield (·.author_exploration_bonus) (fun _ _ => rfl) k (by omega)]; exact hbk
  · rw [hfield (oonB w) (fun _ _ => rfl) e (by omega), hfield (oonB w) (fun _ _ => rfl) k (by omega)]
    exact hoon
  · intro j hj hjk
    rw [hfield (·.author_id) (fun _ _ => rfl) j hj, hfield (·.author_id) (fun _ _ => rfl) k (by omega)]
    exact hsole j (by omega) hjk
  · rw [hwe]; exact he0
  · rw [hwe, hwk]; exact window_above L F cands.val limit.val he hk hew hkw

end value_model
