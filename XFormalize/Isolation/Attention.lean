/-!
# Masked attention and candidate isolation

README "Key Design Decisions" #2 (x-algorithm @ c0101e4) claims:

> During transformer inference, candidates cannot attend to each other—only to
> the viewer context. This ensures the score for a post doesn't depend on which
> other posts are in the batch.

We state this as noninterference: candidate `i`'s output is a function of the
history positions and of `i`'s own input alone.

Tensors are shallowly embedded as `Fin n → α` and layers as functions on them.
The value type `α` stays abstract, so nothing here depends on real or
floating-point arithmetic. The one modeling assumption is `RespectsMask`: a
masked key contributes nothing to the query's output. In the code, masked
logits are set to `-1e30` (`phoenix/xrex/models/attention.py:310`) or `-inf`
(`phoenix/xrex/models/candidate_set_block.py:55`) before softmax. In floating
point their weight underflows to exactly zero; over the reals it would only be
tiny.
-/

namespace XFormalize.Isolation

variable {n : Nat} {α : Type}

/-- A sequence of `n` token states. -/
abbrev Seq (n : Nat) (α : Type) := Fin n → α

/-- An attention mask: `mask q k = true` means query `q` may read key `k`. -/
abbrev Mask (n : Nat) := Fin n → Fin n → Bool

/-- `m` allows no more than `m'` does. -/
def Mask.le (m m' : Mask n) : Prop :=
  ∀ q k, m q k = true → m' q k = true

/-- `x` and `y` agree at every position satisfying `S`. -/
def AgreeOn (S : Fin n → Prop) (x y : Seq n α) : Prop :=
  ∀ k, S k → x k = y k

/-- Output position `q` of `f` depends only on input `q` and the keys `q` may
read. This is the modeling assumption for one attention layer. -/
def RespectsMask (mask : Mask n) (f : Seq n α → Seq n α) : Prop :=
  ∀ x y q, x q = y q → (∀ k, mask q k = true → x k = y k) → f x q = f y q

theorem RespectsMask.mono {m m' : Mask n} {f : Seq n α → Seq n α}
    (hf : RespectsMask m f) (hle : m.le m') : RespectsMask m' f :=
  fun x y q hq hk => hf x y q hq fun k hmk => hk k (hle q k hmk)

/-- Position-wise maps (FFN, norms, readout) respect every mask. -/
theorem respects_pointwise (mask : Mask n) (g : α → α) :
    RespectsMask mask (fun (x : Seq n α) q => g (x q)) := by
  intro x y q hq _
  simp [hq]

theorem respects_id (mask : Mask n) : RespectsMask mask (id : Seq n α → Seq n α) :=
  fun _ _ _ hq _ => hq

/-- Combining two mask-respecting layers position-wise, as residual connections
do (`x + attn x`), respects the mask. -/
theorem RespectsMask.zipWith {mask : Mask n} {f g : Seq n α → Seq n α}
    (op : α → α → α) (hf : RespectsMask mask f) (hg : RespectsMask mask g) :
    RespectsMask mask (fun x q => op (f x q) (g x q)) := by
  intro x y q hq hk
  simp [hf x y q hq hk, hg x y q hq hk]

/-- `D q` is a dependency cone for `mask`: it contains `q`, everything `q`
reads, and is closed under reading. Stacking layers can never pull in a
position outside the cone. -/
structure Cone (mask : Mask n) (D : Fin n → Fin n → Prop) : Prop where
  refl : ∀ q, D q q
  reads : ∀ q k, mask q k = true → D q k
  trans : ∀ q k j, D q k → D k j → D q j

/-- Run a stack of layers, first to last. -/
def run : List (Seq n α → Seq n α) → Seq n α → Seq n α
  | [], x => x
  | f :: fs, x => run fs (f x)

theorem layer_agree {mask : Mask n} {D : Fin n → Fin n → Prop} (hD : Cone mask D)
    {f : Seq n α → Seq n α} (hf : RespectsMask mask f) {q : Fin n} {x y : Seq n α}
    (hxy : AgreeOn (D q) x y) : AgreeOn (D q) (f x) (f y) := by
  intro k hk
  exact hf x y k (hxy k hk) fun j hj => hxy j (hD.trans q k j hk (hD.reads k j hj))

theorem run_agree {mask : Mask n} {D : Fin n → Fin n → Prop} (hD : Cone mask D)
    {fs : List (Seq n α → Seq n α)} (hfs : ∀ f ∈ fs, RespectsMask mask f) {q : Fin n}
    {x y : Seq n α} (hxy : AgreeOn (D q) x y) : AgreeOn (D q) (run fs x) (run fs y) := by
  induction fs generalizing x y with
  | nil => exact hxy
  | cons f fs ih =>
    exact ih (fun g hg => hfs g (by simp [hg])) (layer_agree hD (hfs f (by simp)) hxy)

/-- Noninterference: output `q` of the whole stack depends only on inputs in
`D q`. -/
theorem run_noninterference {mask : Mask n} {D : Fin n → Fin n → Prop} (hD : Cone mask D)
    {fs : List (Seq n α → Seq n α)} (hfs : ∀ f ∈ fs, RespectsMask mask f) {q : Fin n}
    {x y : Seq n α} (hxy : AgreeOn (D q) x y) : run fs x q = run fs y q :=
  run_agree hD hfs hxy q (hD.refl q)

/-- The README's claim as a mask: every position may read history, and a
candidate may also read itself, but no other candidate. -/
def isolationMask (isHist : Fin n → Bool) : Mask n :=
  fun q k => isHist k || decide (q = k)

/-- Under `isolationMask`, position `q` can only ever depend on history and on
itself. -/
def isolationCone (isHist : Fin n → Bool) (q k : Fin n) : Prop :=
  isHist k = true ∨ k = q

theorem isolationCone_cone (isHist : Fin n → Bool) :
    Cone (isolationMask isHist) (isolationCone isHist) where
  refl _ := Or.inr rfl
  reads q k h := by
    simp only [isolationMask, Bool.or_eq_true, decide_eq_true_eq] at h
    exact h.imp id Eq.symm
  trans q k j hqk hkj := by
    rcases hkj with h | rfl
    · exact Or.inl h
    · exact hqk

/-- **Candidate isolation.** Take any stack of layers that each respect a mask
no more permissive than `isolationMask`. Then two inputs that agree on the
history and on candidate `i` give the same output at `i`, however the other
candidates differ. -/
theorem candidate_isolation (isHist : Fin n → Bool) {mask : Mask n}
    (hle : mask.le (isolationMask isHist)) (fs : List (Seq n α → Seq n α))
    (hfs : ∀ f ∈ fs, RespectsMask mask f) (i : Fin n) (x y : Seq n α)
    (hxy : ∀ k, isHist k = true ∨ k = i → x k = y k) : run fs x i = run fs y i :=
  run_noninterference (isolationCone_cone isHist) (fun f hf => (hfs f hf).mono hle) hxy

end XFormalize.Isolation
