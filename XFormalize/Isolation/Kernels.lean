import XFormalize.Isolation.Attention

/-!
# The served attention masks isolate candidates

Inference runs the ranker with `attn_impl=pallas_ranker_attn_infer`
(`phoenix/QUICKSTART.md:147`, `phoenix/xrex/inference/oss_bench/bench.py:96`),
which is `PallasRankerAttentionInference`
(`phoenix/xrex/models/recsys_attention.py:89-150`). It has two arms:

* on H100, the FA3 kernel with the mask `history_candidate_mask`
  (`phoenix/xrex/pallas/ranker_attention_utils.py:16-57`) and the bound
  `(0, P + H, P + H, T)`, where `P + H` is the user-prefix plus history length
  (`recsys_attention.py:110-113`);
* elsewhere, `ranker_attention_v2` with the mask
  `(seg_k == HISTORY or span_q == span_k) and seg_q != PADDING`
  (`ranker_attention_v2.py:131-132`, repeated at 706-707 and 834-835), on the
  segment ids from `attention_segment_ids`
  (`phoenix/xrex/models/recsys_model.py:2852-2863`).

Both masks are transcribed here (Python, so not through Aeneas) and shown to be
no more permissive than `isolationMask` with "history" meaning "before the
first candidate". So `candidate_isolation` applies to X's served kernels: a
candidate's output depends only on the positions before the candidates and on
itself.
-/

namespace XFormalize.Isolation

variable {n : Nat} {α : Type}

/-- `history_candidate_mask` at absolute positions `q_pos`, `kv_pos`
(`ranker_attention_utils.py:46-57`). A kernel tile with bases
`q_seq_base`, `kv_seq_base` reads this at `q_ids + q_seq_base`,
`kv_ids + kv_seq_base` (lines 46-47), so every tile agrees with it. -/
def historyCandidateAt (hl hu cl cu q k : Nat) : Bool :=
  let qHist := decide (hl ≤ q) && decide (q < hu)
  let qCand := decide (cl ≤ q) && decide (q < cu)
  let kHist := decide (hl ≤ k) && decide (k < hu)
  let kCand := decide (cl ≤ k) && decide (k < cu)
  (kHist && (qHist || qCand)) || (qCand && kCand && decide (q = k))

/-- The whole-sequence mask (bases 0, as in the reference at
`ranker_attention_fa3.py:1209-1218`). -/
def historyCandidateMask (hl hu cl cu : Nat) : Mask n :=
  fun q k => historyCandidateAt hl hu cl cu q.val k.val

/-- For any bounds, `history_candidate_mask` lets a query read only keys in the
history interval, and itself. -/
theorem historyCandidateMask_le (hl hu cl cu : Nat) :
    (historyCandidateMask (n := n) hl hu cl cu).le
      (isolationMask fun k => decide (hl ≤ k.val) && decide (k.val < hu)) := by
  intro q k h
  simp only [historyCandidateMask, historyCandidateAt, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  simp only [isolationMask, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rcases h with ⟨hk, _⟩ | h2
  · exact Or.inl hk
  · right; apply Fin.ext; omega

/-- **The H100 kernel isolates candidates.** With the inference bound
`(0, h, h, T)`, any stack of layers respecting the mask gives each candidate an
output that depends only on the positions before `h` and on itself. -/
theorem fa3_isolation (h T : Nat) (fs : List (Seq n α → Seq n α))
    (hfs : ∀ f ∈ fs, RespectsMask (historyCandidateMask 0 h h T) f) (i : Fin n)
    (x y : Seq n α) (hxy : ∀ k : Fin n, k.val < h ∨ k = i → x k = y k) :
    run fs x i = run fs y i :=
  candidate_isolation _ (historyCandidateMask_le 0 h h T) fs hfs i x y
    fun k hk => hxy k (by simpa using hk)

/-- `attention_segment_ids` (`recsys_model.py:2852-2863`): `1` for a valid
non-candidate position, `-1` for a valid candidate, `0` for padding. `valid`
is the padding mask, widened to all non-candidate positions when
`attend_padded_history` is set. -/
def attentionSegmentIds (paddingMask : Fin n → Bool) (offset : Nat) (attendPaddedHistory : Bool) :
    Fin n → Int := fun i =>
  let isCandidate := decide (offset ≤ i.val)
  let valid := paddingMask i || (attendPaddedHistory && !isCandidate)
  if valid then (if isCandidate then -1 else 1) else 0

/-- `ranker_attention_v2`'s mask (`ranker_attention_v2.py:131-132`):
`(seg_k == HISTORY_SEGMENT_ID or span_q == span_k) and seg_q != PADDING_SEGMENT_ID`. -/
def v2Mask (seg : Fin n → Int) : Mask n :=
  fun q k => decide (seg q ≠ 0) && (decide (seg k = 1) || decide (q = k))

theorem attentionSegmentIds_hist {paddingMask : Fin n → Bool} {offset : Nat} {b : Bool}
    {k : Fin n} (h : attentionSegmentIds paddingMask offset b k = 1) : k.val < offset := by
  simp only [attentionSegmentIds] at h
  by_cases hc : offset ≤ k.val
  · simp [hc] at h; split at h <;> simp_all
  · omega

theorem v2Mask_le (paddingMask : Fin n → Bool) (offset : Nat) (b : Bool) :
    (v2Mask (attentionSegmentIds paddingMask offset b)).le
      (isolationMask fun k => decide (k.val < offset)) := by
  intro q k h
  simp only [v2Mask, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  simp only [isolationMask, Bool.or_eq_true, decide_eq_true_eq]
  rcases h.2 with hk | hqk
  · exact Or.inl (attentionSegmentIds_hist hk)
  · exact Or.inr hqk

/-- **The other inference kernel isolates candidates.** On the segment ids
the model builds, any stack of layers respecting `ranker_attention_v2`'s mask
gives each candidate an output that depends only on the positions before
`candidate_start_offset` and on itself. -/
theorem v2_isolation (paddingMask : Fin n → Bool) (offset : Nat) (b : Bool)
    (fs : List (Seq n α → Seq n α))
    (hfs : ∀ f ∈ fs, RespectsMask (v2Mask (attentionSegmentIds paddingMask offset b)) f)
    (i : Fin n) (x y : Seq n α) (hxy : ∀ k : Fin n, k.val < offset ∨ k = i → x k = y k) :
    run fs x i = run fs y i :=
  candidate_isolation _ (v2Mask_le paddingMask offset b) fs hfs i x y
    fun k hk => hxy k (by simpa using hk)

end XFormalize.Isolation
