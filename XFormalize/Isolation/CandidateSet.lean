import XFormalize.Isolation.Attention

/-!
# `candidate_set_attention` breaks isolation

The Dec 3, 2026 snapshot (`f8902ae`) first published `CandidateSetBlock`
(`phoenix/xrex/models/candidate_set_block.py`). When the model config sets
`candidate_set_attention` (default `False`,
`phoenix/xrex/models/recsys_model.py:1746`), the block runs on the candidate
embeddings after the main transformer (`recsys_model.py:5383-5389`). Each
candidate attends to every valid candidate in its set.

Here we transcribe its mask and show that a layer respecting that mask can
make one candidate's output depend on another candidate.
-/

namespace XFormalize.Isolation

variable {n : Nat}

/-- `candidate_set_mask` (`candidate_set_block.py:25-27`):
```
self_mask = jnp.eye(key_mask.shape[1], dtype=jnp.bool_)
return key_mask[:, None, :] | self_mask[None]
```
Positions here are candidates only. The block receives
`out_embeddings[:, candidate_start_offset:, :]`. -/
def candidateSetMask (keyMask : Fin n → Bool) : Mask n :=
  fun q k => keyMask k || decide (q = k)

/-- The diagonal is always allowed, so every softmax row has at least one
finite logit and the `-inf` fill never produces NaN. This is why the code ORs
in `self_mask`. -/
theorem candidateSetMask_self (keyMask : Fin n → Bool) (q : Fin n) :
    candidateSetMask keyMask q q = true := by
  simp [candidateSetMask]

/-- Uniform-weight attention: each query sums the values of the keys it may
read. This stands in for softmax attention with equal logits. -/
def sumAttn (mask : Mask n) (x : Seq n Nat) : Seq n Nat := fun q =>
  (List.finRange n).foldl (fun acc k => if mask q k then acc + x k else acc) 0

theorem foldl_mask_congr (p : Fin n → Bool) (x y : Seq n Nat)
    (h : ∀ k, p k = true → x k = y k) :
    ∀ (l : List (Fin n)) (acc : Nat),
      l.foldl (fun acc k => if p k then acc + x k else acc) acc =
        l.foldl (fun acc k => if p k then acc + y k else acc) acc
  | [], _ => rfl
  | k :: l, acc => by
    cases hpk : p k with
    | false => simpa [List.foldl, hpk] using foldl_mask_congr p x y h l acc
    | true => simpa [List.foldl, hpk, h k hpk] using foldl_mask_congr p x y h l (acc + y k)

/-- `sumAttn` is a legitimate mask-respecting layer. -/
theorem sumAttn_respects (mask : Mask n) : RespectsMask mask (sumAttn mask) := by
  intro x y q _ hk
  exact foldl_mask_congr (mask q) x y hk _ 0

/-- **Counterexample.** Take two valid candidates and one mask-respecting layer
under `candidateSetMask`. Changing only candidate 1 changes candidate 0's
output. The hypothesis of `candidate_isolation` (no history here, so "agree on
history and on candidate 0") holds, and its conclusion fails. -/
theorem candidateSet_breaks_isolation :
    ∃ x y : Seq 2 Nat, x 0 = y 0 ∧
      run [sumAttn (candidateSetMask fun _ => true)] x 0 ≠
        run [sumAttn (candidateSetMask fun _ => true)] y 0 :=
  ⟨fun _ => 0, fun k => k.val, rfl, by decide⟩

/-- So `candidateSetMask` is not covered by `candidate_isolation`. It allows
reads that `isolationMask` forbids whenever two valid candidates exist. -/
theorem candidateSetMask_not_le :
    ¬ (candidateSetMask (n := 2) fun _ => true).le (isolationMask fun _ => false) := by
  intro h
  have := h 0 1 (by decide)
  simp [isolationMask] at this

end XFormalize.Isolation
