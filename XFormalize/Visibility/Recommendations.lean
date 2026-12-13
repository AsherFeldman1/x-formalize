import XFormalize.Visibility.Claims

/-!
# Recommendations are only ever stricter

Proof of `RecommendationsStricter`, in two parts.

1. *Simulation.* Fold the `TIMELINE_HOME` rules and the recommendations rules
   side by side. Until an extra drop fires, both states agree on the terminal
   verdict and on every decision slot. They can differ only in bookkeeping
   (defaults and experiment exposures), which never feeds back into a
   verdict. Once an extra drop fires, the recommendations state is withheld
   by that drop for good.
2. *Sorting.* `gated` stably re-sorts both levels by severity. Stability
   keeps the `TIMELINE_HOME` rules in the same relative order inside the
   recommendations list, so after sorting the latter is still the former
   with drops inserted.
-/

namespace XFormalize.Visibility

variable {P : Payloads} {Leaf : Type} {E : Row P Leaf → Prop}

/-! ## Part 1: simulation -/

theorem foldFast_terminal (applies : Nat → Bool) (rs : List (Row P Leaf)) (s : Folded P)
    (h : s.terminal.isSome) : foldFast applies rs s = s := by
  cases rs <;> simp [foldFast, h]

theorem finish_verdict (hasMustHave : Hydrators → Bool) (failed : Hydrators) (s : Folded P) :
    (finish hasMustHave failed s).verdict = s.terminal.getD s.decision.finish := by
  unfold finish
  split <;> rfl

/-- Two decisions agree on every slot that can appear in a verdict. -/
def SameSlots (a b : Decision P) : Prop :=
  a.labelInterstitial = b.labelInterstitial ∧ a.media = b.media ∧ a.engagement = b.engagement

theorem SameSlots.refl (a : Decision P) : SameSlots a a := ⟨rfl, rfl, rfl⟩

theorem SameSlots.trans {a b c : Decision P} (h₁ : SameSlots a b) (h₂ : SameSlots b c) :
    SameSlots a c :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.trans h₂.2.2⟩

theorem SameSlots.filled {a b : Decision P} (h : SameSlots a b) : a.filled = b.filled := by
  simp [Decision.filled, h.1, h.2.1, h.2.2]

/-- `t` is a withholding decided by some drop rule in `S` satisfying `E`. -/
def WithheldByDrop (E : Row P Leaf → Prop) (S : List (Row P Leaf)) (t : Option (Verdict P)) :
    Prop :=
  ∃ r ∈ S, E r ∧ r.kind = .drop ∧ ∃ w, t = some (.withheld ⟨w, r.id, r.name⟩)

/-- The recommendations fold state `sr` tracks the `TIMELINE_HOME` state `sh`, or
a drop in `S` satisfying `E` has already withheld the post. -/
def Sim (E : Row P Leaf → Prop) (S : List (Row P Leaf)) (sh sr : Folded P) : Prop :=
  (sh.terminal = sr.terminal ∧ SameSlots sh.decision sr.decision) ∨
    WithheldByDrop E S sr.terminal

/-- `step` reads only the slots, never the accumulated defaults, to decide
its outcome. -/
theorem step_sameSlots {a b : Decision P} (h : SameSlots a b) (id : Nat) (name : String)
    (kind : ActionKind) (truth : Truth) (c : Option (Contribution P)) :
    (a.step id name kind truth c).terminal = (b.step id name kind truth c).terminal ∧
    (a.step id name kind truth c).changed = (b.step id name kind truth c).changed ∧
    SameSlots (a.step id name kind truth c).decision (b.step id name kind truth c).decision := by
  obtain ⟨li, m, en, da⟩ := a
  obtain ⟨li', m', en', db⟩ := b
  obtain ⟨h₁, h₂, h₃⟩ := h
  simp only at h₁ h₂ h₃
  subst h₁ h₂ h₃
  rcases truth with _ | _ | ⟨_ | _, _⟩ <;>
    cases hk : kind.suppressedBy ⟨li.isSome, m.isSome, en.isSome⟩ <;>
    rcases c with _ | (_ | _ | _ | _ | _) <;>
    cases en <;>
    simp only [Option.isSome_none, Option.isSome_some] at hk <;>
    simp [Decision.step, Decision.filled, Truth.resolvesTrue, admitted, hk, SameSlots] <;>
    congr

theorem advance_sameSlots (applies : Nat → Bool) (r : Row P Leaf) (truth : Truth)
    (c : Option (Contribution P)) {sh sr : Folded P}
    (ht : sh.terminal = sr.terminal) (hs : SameSlots sh.decision sr.decision) :
    (advance applies r truth c sh).terminal = (advance applies r truth c sr).terminal ∧
    SameSlots (advance applies r truth c sh).decision
      (advance applies r truth c sr).decision := by
  obtain ⟨h₁, -, h₄⟩ := step_sameSlots hs r.id r.name r.kind truth c
  unfold advance
  cases r.experiment with
  | none =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨by rw [h₁, ht], h₄⟩
  | some e =>
    cases ha : applies e
    · simp only [ha, Bool.not_false, ↓reduceIte]
      exact ⟨ht, hs⟩
    · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by rw [h₁, ht], h₄⟩

/-- An extra drop either leaves the verdict slots alone or withholds the post
itself. -/
theorem advance_drop (applies : Nat → Bool) (r : Row P Leaf) (truth : Truth) (s : Folded P)
    (hkind : r.kind = .drop) {w : P.W} (hw : r.complete = some (.withholding w))
    (hnone : s.terminal = none) :
    ((advance applies r truth
        (if truth.resolvesTrue && !r.kind.suppressedBy s.decision.filled then r.complete
          else none) s).terminal = s.terminal ∧
      SameSlots s.decision (advance applies r truth
        (if truth.resolvesTrue && !r.kind.suppressedBy s.decision.filled then r.complete
          else none) s).decision) ∨
    (advance applies r truth
        (if truth.resolvesTrue && !r.kind.suppressedBy s.decision.filled then r.complete
          else none) s).terminal = some (.withheld ⟨w, r.id, r.name⟩) := by
  unfold advance
  cases hr : truth.resolvesTrue <;> cases hexp : r.experiment with
  | none => simp [Decision.step, hr, hkind, hw, ActionKind.suppressedBy, hnone, SameSlots]
  | some e => cases ha : applies e <;>
      simp [Decision.step, hr, hkind, hw, ActionKind.suppressedBy, hnone, SameSlots, ha]

theorem foldFast_sim (applies : Nat → Bool) (S : List (Row P Leaf)) {home rec : List (Row P Leaf)}
    (hd : DropExtension E home rec) :
    (∀ r ∈ rec, r ∈ S) → ∀ {sh sr : Folded P}, Sim E S sh sr →
      Sim E S (foldFast applies home sh) (foldFast applies rec sr) := by
  induction hd with
  | nil => intro _ _ _ h; exact h
  | keep r _ ih =>
    intro hS sh sr hsim
    have hS' : ∀ x ∈ _, x ∈ S := fun x hx => hS x (List.mem_cons_of_mem r hx)
    rcases hsim with ⟨ht, hs⟩ | ⟨x, hx, hE, hk, w, hv⟩
    · cases htr : sr.terminal with
      | some v =>
        rw [foldFast_terminal _ _ _ (by simp [ht, htr]),
          foldFast_terminal _ _ _ (by simp [htr])]
        exact Or.inl ⟨ht, hs⟩
      | none =>
        have hth : sh.terminal = none := ht.trans htr
        simp only [foldFast, hth, htr, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          hs.filled]
        by_cases hf : r.truthFast = .ff
        · simp only [hf, ↓reduceIte]
          exact ih hS' (Or.inl ⟨ht, hs⟩)
        · simp only [hf, ↓reduceIte]
          obtain ⟨h₁, h₂⟩ := advance_sameSlots applies r r.truthFast
            (if r.truthFast.resolvesTrue && !r.kind.suppressedBy sr.decision.filled then
              r.complete else none) ht hs
          exact ih hS' (Or.inl ⟨h₁, h₂⟩)
    · rw [foldFast_terminal applies (r :: _) sr (by simp [hv])]
      exact Or.inr ⟨x, hx, hE, hk, w, hv⟩
  | extra r hkind hcomp hE _ ih =>
    intro hS sh sr hsim
    have hS' : ∀ x ∈ _, x ∈ S := fun x hx => hS x (List.mem_cons_of_mem r hx)
    obtain ⟨w, hw⟩ := hcomp
    cases htr : sr.terminal with
    | some v =>
      rw [foldFast_terminal applies (r :: _) sr (by simp [htr])]
      rcases hsim with ⟨ht, hs⟩ | hwd
      · rw [foldFast_terminal applies _ sh (by simp [ht, htr])]
        exact Or.inl ⟨ht, hs⟩
      · exact Or.inr hwd
    | none =>
      have hsim' : sh.terminal = sr.terminal ∧ SameSlots sh.decision sr.decision := by
        rcases hsim with h | ⟨_, -, -, -, _, hv⟩
        · exact h
        · simp [htr] at hv
      simp only [foldFast, htr, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      by_cases hf : r.truthFast = .ff
      · simp only [hf, ↓reduceIte]
        exact ih hS' (Or.inl hsim')
      · simp only [hf, ↓reduceIte]
        rcases advance_drop applies r r.truthFast sr hkind hw htr with ⟨h₁, h₂⟩ | h
        · exact ih hS' (Or.inl ⟨hsim'.1.trans h₁.symm, hsim'.2.trans h₂⟩)
        · exact ih hS' (Or.inr ⟨r, hS r (by simp), hE, hkind, w, h⟩)

theorem Sim.verdict {S : List (Row P Leaf)} {sh sr : Folded P} (h : Sim E S sh sr)
    (hasMustHave : Hydrators → Bool) (fh fr : Hydrators) :
    (finish hasMustHave fr sr).verdict = (finish hasMustHave fh sh).verdict ∨
      ∃ r ∈ S, E r ∧ r.kind = .drop ∧
        ∃ w, (finish hasMustHave fr sr).verdict = .withheld ⟨w, r.id, r.name⟩ := by
  simp only [finish_verdict]
  rcases h with ⟨ht, hs⟩ | ⟨r, hr, hE, hk, w, hv⟩
  · left
    rw [← ht]
    simp [Decision.finish, hs.1, hs.2.1, hs.2.2]
  · right
    exact ⟨r, hr, hE, hk, w, by simp [hv]⟩

theorem evaluateFast_eq (applies : Nat → Bool) (hasMustHave : Hydrators → Bool)
    (failed : Hydrators) (user post : List (Row P Leaf)) :
    evaluateFast applies hasMustHave failed user post =
      finish hasMustHave failed (foldFast applies (gated post) (foldFast applies (gated user) {})) := by
  simp only [evaluateFast]
  split
  · next h => rw [foldFast_terminal _ _ _ h]
  · rfl

/-! ## Part 2: the severity sort preserves the extension -/

theorem DropExtension.subset {home rec : List (Row P Leaf)} (h : DropExtension E home rec) :
    ∀ x ∈ home, x ∈ rec := by
  induction h with
  | nil => intro _ hx; exact hx
  | keep r _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem r (ih x hx)
  | extra r _ _ _ _ ih => intro x hx; exact List.mem_cons_of_mem r (ih x hx)

theorem DropExtension.append {a b c d : List (Row P Leaf)} (h₁ : DropExtension E a b)
    (h₂ : DropExtension E c d) : DropExtension E (a ++ c) (b ++ d) := by
  induction h₁ with
  | nil => simpa using h₂
  | keep r _ ih => exact .keep r ih
  | extra r hk hc he _ ih => exact .extra r hk hc he ih

/-- An extra drop may be inserted anywhere. -/
theorem DropExtension.insert_extra (r : Row P Leaf) (hk : r.kind = .drop)
    (hc : ∃ w, r.complete = some (.withholding w)) (he : E r) :
    ∀ (l₁ l₂ : List (Row P Leaf)) {home : List (Row P Leaf)},
      DropExtension E home (l₁ ++ l₂) → DropExtension E home (l₁ ++ r :: l₂)
  | [], _, _, h => .extra r hk hc he h
  | x :: l₁, l₂, _, h => by
    cases h with
    | keep _ h' => exact .keep x (insert_extra r hk hc he l₁ l₂ h')
    | extra _ hk' hc' he' h' => exact .extra x hk' hc' he' (insert_extra r hk hc he l₁ l₂ h')

/-- Split an extension at a threshold. If `p` holds exactly on the prefixes
`A₁` and `B₁`, the prefixes and the suffixes are extensions separately. -/
theorem DropExtension.split (p : Row P Leaf → Prop) {A B : List (Row P Leaf)}
    (hd : DropExtension E A B) :
    ∀ {A₁ A₂ B₁ B₂ : List (Row P Leaf)}, A = A₁ ++ A₂ → B = B₁ ++ B₂ →
      (∀ x ∈ A₁, p x) → (∀ x ∈ A₂, ¬ p x) → (∀ x ∈ B₁, p x) → (∀ x ∈ B₂, ¬ p x) →
      DropExtension E A₁ B₁ ∧ DropExtension E A₂ B₂ := by
  induction hd with
  | nil =>
    intro A₁ A₂ B₁ B₂ hA hB _ _ _ _
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hA.symm
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hB.symm
    exact ⟨.nil, .nil⟩
  | @keep x A' B' hd ih =>
    intro A₁ A₂ B₁ B₂ hA hB pA₁ pA₂ pB₁ pB₂
    cases B₁ with
    | nil =>
      simp only [List.nil_append] at hB
      subst hB
      cases A₁ with
      | nil =>
        simp only [List.nil_append] at hA
        subst hA
        exact ⟨.nil, .keep x hd⟩
      | cons y A₁' =>
        simp only [List.cons_append, List.cons.injEq] at hA
        obtain ⟨rfl, -⟩ := hA
        exact absurd (pA₁ x List.mem_cons_self) (pB₂ x List.mem_cons_self)
    | cons y B₁' =>
      simp only [List.cons_append, List.cons.injEq] at hB
      obtain ⟨rfl, hB'⟩ := hB
      cases A₁ with
      | nil =>
        simp only [List.nil_append] at hA
        subst hA
        exact absurd (pB₁ x List.mem_cons_self) (pA₂ x List.mem_cons_self)
      | cons z A₁' =>
        simp only [List.cons_append, List.cons.injEq] at hA
        obtain ⟨rfl, hA'⟩ := hA
        obtain ⟨h₁, h₂⟩ := ih hA' hB' (fun a ha => pA₁ a (List.mem_cons_of_mem _ ha)) pA₂
          (fun a ha => pB₁ a (List.mem_cons_of_mem _ ha)) pB₂
        exact ⟨.keep x h₁, h₂⟩
  | @extra x A' B' hk hc he hd ih =>
    intro A₁ A₂ B₁ B₂ hA hB pA₁ pA₂ pB₁ pB₂
    cases B₁ with
    | nil =>
      simp only [List.nil_append] at hB
      subst hB
      cases A₁ with
      | nil =>
        simp only [List.nil_append] at hA
        subst hA
        exact ⟨.nil, .extra x hk hc he hd⟩
      | cons y A₁' =>
        have hy : y ∈ A' := by rw [hA]; exact List.mem_cons_self
        exact absurd (pA₁ y List.mem_cons_self)
          (pB₂ y (List.mem_cons_of_mem x (hd.subset y hy)))
    | cons y B₁' =>
      simp only [List.cons_append, List.cons.injEq] at hB
      obtain ⟨rfl, hB'⟩ := hB
      obtain ⟨h₁, h₂⟩ := ih hA hB' pA₁ pA₂ (fun a ha => pB₁ a (List.mem_cons_of_mem _ ha)) pB₂
      exact ⟨.extra x hk hc he h₁, h₂⟩

/-- The comparator `gated` sorts by. -/
def sevLe (a b : Row P Leaf) : Bool := decide (b.kind.severity ≤ a.kind.severity)

theorem gated_def (l : List (Row P Leaf)) : gated l = l.mergeSort sevLe := rfl

theorem sevLe_trans : ∀ a b c : Row P Leaf, sevLe a b = true → sevLe b c = true → sevLe a c = true := by
  intro a b c; simp only [sevLe, decide_eq_true_eq]; omega

theorem sevLe_total : ∀ a b : Row P Leaf, (sevLe a b || sevLe b a) = true := by
  intro a b; simp only [sevLe, Bool.or_eq_true, decide_eq_true_eq]; omega

/-- Where `r` lands when stably sorted into `l`: after every strictly more
severe rule, before every rule at most as severe. -/
theorem gated_cons (r : Row P Leaf) (l : List (Row P Leaf)) :
    ∃ l₁ l₂, gated (r :: l) = l₁ ++ r :: l₂ ∧ gated l = l₁ ++ l₂ ∧
      (∀ b ∈ l₁, r.kind.severity < b.kind.severity) ∧
      (∀ b ∈ l₂, ¬ r.kind.severity < b.kind.severity) := by
  obtain ⟨l₁, l₂, h₁, h₂, h₃⟩ := List.mergeSort_cons sevLe_trans sevLe_total r l
  refine ⟨l₁, l₂, h₁, h₂, ?_, ?_⟩
  · intro b hb
    have := h₃ b hb
    simp only [sevLe, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at this
    omega
  · intro b hb
    have hp := List.pairwise_mergeSort sevLe_trans sevLe_total (r :: l)
    rw [h₁, List.pairwise_append] at hp
    have := (List.pairwise_cons.1 hp.2.1).1 b hb
    simp only [sevLe, decide_eq_true_eq] at this
    omega

theorem DropExtension.gated {home rec : List (Row P Leaf)} (h : DropExtension E home rec) :
    DropExtension E (gated home) (gated rec) := by
  induction h with
  | nil => simp only [gated_def, List.mergeSort_nil]; exact .nil
  | @extra r _ rec' hk hc he _ ih =>
    obtain ⟨l₁, l₂, e₁, e₂, -, -⟩ := gated_cons r rec'
    rw [e₂] at ih
    rw [e₁]
    exact DropExtension.insert_extra r hk hc he l₁ l₂ ih
  | @keep r home' rec' _ ih =>
    obtain ⟨h₁, h₂, eh₁, eh₂, ph₁, ph₂⟩ := gated_cons r home'
    obtain ⟨l₁, l₂, el₁, el₂, pl₁, pl₂⟩ := gated_cons r rec'
    rw [eh₂, el₂] at ih
    obtain ⟨d₁, d₂⟩ := DropExtension.split (fun b => r.kind.severity < b.kind.severity) ih
      rfl rfl ph₁ ph₂ pl₁ pl₂
    rw [eh₁, el₁]
    exact d₁.append (.keep r d₂)

/-! ## The theorem -/

/-- **Recommendations are only ever stricter.** For posts from accounts you
don't follow, the verdict is the one a followed account's post gets
(`TIMELINE_HOME`), or
the post is withheld by one of the inserted drop rules. -/
theorem recommendationsStricter : RecommendationsStricter (P := P) (Leaf := Leaf) := by
  intro E applies hasMustHave failedH failedR userH postH userR postR hu hp
  have hSu : ∀ r ∈ gated userR, r ∈ userR ++ postR := by
    intro r hr
    simp only [gated_def, List.mem_mergeSort] at hr
    exact List.mem_append_left _ hr
  have hSp : ∀ r ∈ gated postR, r ∈ userR ++ postR := by
    intro r hr
    simp only [gated_def, List.mem_mergeSort] at hr
    exact List.mem_append_right _ hr
  have s₁ := foldFast_sim applies (userR ++ postR) hu.gated hSu
    (sh := {}) (sr := {}) (Or.inl ⟨rfl, SameSlots.refl _⟩)
  have s₂ := foldFast_sim applies (userR ++ postR) hp.gated hSp s₁
  simp only [evaluateFast_eq]
  exact s₂.verdict hasMustHave failedH failedR

end XFormalize.Visibility
