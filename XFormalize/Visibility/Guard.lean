/-!
# The compiled rule guards

At `0045f53` the rule engine no longer evaluates every rule. `RuleGuard::compile`
(`visibility-filtering/rules/rule_spec/compiled.rs:96-121`) turns each rule's
condition into a *guard*: bits of a 64-bit fact word that must be set, bits that
must be clear, a post label and an author label that must be present, and an
`exact` flag. Serving (`fold_from`, `rules/engine.rs:236-290`) skips a rule whose
guard rejects the request's facts, and fires a rule whose guard is exact without
evaluating its condition. The readable evaluator (`observed::evaluate_rule`) runs
only in tests.

This file transcribes the compiler and proves, for every condition:

* `compile_sound`: if the condition holds, its guard accepts the facts.
* `compile_exact`: if the guard is exact and accepts the facts, the condition holds.

and the same for whole rules as serving checks them (`rule_sound`, `rule_exact`).
The only assumption is `Agrees`: each leaf's own entry in `compile_leaf`'s table
is right about that leaf. Leaves, labels and the table are left abstract here.
-/

namespace XFormalize.Visibility.Guard

/-- `RuleCond` (`rules/rule_spec/rule.rs`), over an abstract leaf type. -/
inductive Cond (L : Type) where
  | leaf (l : L)
  | all (cs : List (Cond L))
  | any (cs : List (Cond L))
  | not (c : Cond L)
  | named (c : Cond L)

/-- One row of `compile_leaf` (`compiled.rs:241-424`): the leaf's own fact bit
(`exact`, zero if it has none), the facts it implies, and the labels it
requires. -/
structure LeafInfo (T A : Type) where
  exact : BitVec 64
  implied : BitVec 64
  tweetLabel : Option T
  authorLabel : Option A

/-- `GuardAcc` (`compiled.rs:142-150`). -/
structure Acc (T A : Type) where
  mustHold : BitVec 64
  mustNotHold : BitVec 64
  tweetLabel : Option T
  authorLabel : Option A
  unsat : Bool
  exact : Bool

variable {L T A : Type} [DecidableEq T] [DecidableEq A]

namespace Acc

/-- `GuardAcc::TAUTOLOGY`. -/
def taut : Acc T A := ⟨0, 0, none, none, false, true⟩

/-- `GuardAcc::UNSATISFIABLE`. -/
def unsatisfiable : Acc T A := ⟨0, 0, none, none, true, false⟩

/-- `GuardAcc::and` (`compiled.rs:171-189`). -/
def and (a b : Acc T A) : Acc T A :=
  if a.unsat || b.unsat then unsatisfiable
  else
    let tweetConflict := a.tweetLabel.isSome && b.tweetLabel.isSome && a.tweetLabel != b.tweetLabel
    let authorConflict :=
      a.authorLabel.isSome && b.authorLabel.isSome && a.authorLabel != b.authorLabel
    { mustHold := a.mustHold ||| b.mustHold
      mustNotHold := a.mustNotHold ||| b.mustNotHold
      tweetLabel := a.tweetLabel.or b.tweetLabel
      authorLabel := a.authorLabel.or b.authorLabel
      unsat := false
      exact := a.exact && b.exact && !tweetConflict && !authorConflict }

/-- `GuardAcc::or` (`compiled.rs:191-214`). -/
def or (a b : Acc T A) : Acc T A :=
  if a.unsat then b
  else if b.unsat then a
  else
    { mustHold := a.mustHold &&& b.mustHold
      mustNotHold := a.mustNotHold &&& b.mustNotHold
      tweetLabel := if a.tweetLabel = b.tweetLabel then a.tweetLabel else none
      authorLabel := if a.authorLabel = b.authorLabel then a.authorLabel else none
      unsat := false
      exact := false }

end Acc

/-- The tail of `compile_leaf` (`compiled.rs:403-423`). -/
def leafAcc (i : LeafInfo T A) (positive : Bool) : Acc T A :=
  if positive then
    { mustHold := i.exact ||| i.implied
      mustNotHold := 0
      tweetLabel := i.tweetLabel
      authorLabel := i.authorLabel
      unsat := false
      exact := i.exact != 0 || i.tweetLabel.isSome || i.authorLabel.isSome }
  else
    { mustHold := 0
      mustNotHold := i.exact
      tweetLabel := none
      authorLabel := none
      unsat := false
      exact := i.exact != 0 }

mutual
/-- `compile_cond` (`compiled.rs:217-239`). The folds are `andFold` and `orFold`. -/
def compile (info : L → LeafInfo T A) : Cond L → Bool → Acc T A
  | .leaf l, p => leafAcc (info l) p
  | .not c, p => compile info c (!p)
  | .named c, p => compile info c p
  | .all cs, true => andFold info cs true .taut
  | .any cs, false => andFold info cs false .taut
  | .any cs, true => orFold info cs true .unsatisfiable
  | .all cs, false => orFold info cs false .unsatisfiable

def andFold (info : L → LeafInfo T A) : List (Cond L) → Bool → Acc T A → Acc T A
  | [], _, acc => acc
  | c :: cs, p, acc => andFold info cs p (acc.and (compile info c p))

def orFold (info : L → LeafInfo T A) : List (Cond L) → Bool → Acc T A → Acc T A
  | [], _, acc => acc
  | c :: cs, p, acc => orFold info cs p (acc.or (compile info c p))
end

mutual
/-- Two-valued evaluation: `observed::evaluate` when no leaf's data failed. -/
def ev (h : L → Bool) : Cond L → Bool
  | .leaf l => h l
  | .not c => !ev h c
  | .named c => ev h c
  | .all cs => evAll h cs
  | .any cs => evAny h cs

def evAll (h : L → Bool) : List (Cond L) → Bool
  | [] => true
  | c :: cs => ev h c && evAll h cs

def evAny (h : L → Bool) : List (Cond L) → Bool
  | [] => false
  | c :: cs => ev h c || evAny h cs
end

/-- The facts and labels meet the accumulated requirements. -/
structure Meets (facts : BitVec 64) (tl : T → Bool) (al : A → Bool) (a : Acc T A) : Prop where
  hold : a.mustHold &&& facts = a.mustHold
  clear : a.mustNotHold &&& facts = 0
  tweet : ∀ t, a.tweetLabel = some t → tl t = true
  author : ∀ x, a.authorLabel = some x → al x = true

/-- Each leaf's table row is right about it: a leaf that holds meets its positive
requirements; a leaf whose own bit is set holds; and a leaf whose positive
requirements are exact and met holds. -/
structure Agrees (info : L → LeafInfo T A) (h : L → Bool) (facts : BitVec 64)
    (tl : T → Bool) (al : A → Bool) : Prop where
  pos : ∀ l, h l = true → Meets facts tl al (leafAcc (info l) true)
  bit : ∀ l, (info l).exact &&& facts ≠ 0 → h l = true
  suff : ∀ l, (leafAcc (info l) true : Acc T A).exact = true →
    Meets facts tl al (leafAcc (info l) true) → h l = true

/-! ## Bit lemmas, proved bit by bit -/

section bits
variable {a b f e x mh mnh : BitVec 64}

theorem bit_iff {x y : BitVec 64} : x = y ↔ ∀ i (hi : i < 64), x[i] = y[i] :=
  ⟨fun h _ _ => h ▸ rfl, fun h => BitVec.eq_of_getElem_eq h⟩

theorem or_hold (h1 : a &&& f = a) (h2 : b &&& f = b) : (a ||| b) &&& f = a ||| b := by
  rw [bit_iff] at *; intro i hi; have := h1 i hi; have := h2 i hi; simp at *
  cases ha : a[i] <;> cases hb : b[i] <;> cases hf : f[i] <;> simp_all

theorem or_clear (h1 : a &&& f = 0) (h2 : b &&& f = 0) : (a ||| b) &&& f = 0 := by
  rw [bit_iff] at *; intro i hi; have := h1 i hi; have := h2 i hi; simp at *
  cases ha : a[i] <;> cases hb : b[i] <;> cases hf : f[i] <;> simp_all

theorem and_hold_l (h : a &&& f = a) : (a &&& b) &&& f = a &&& b := by
  rw [bit_iff] at *; intro i hi; have := h i hi; simp at *
  cases ha : a[i] <;> cases hb : b[i] <;> cases hf : f[i] <;> simp_all

theorem and_hold_r (h : b &&& f = b) : (a &&& b) &&& f = a &&& b := by
  rw [bit_iff] at *; intro i hi; have := h i hi; simp at *
  cases ha : a[i] <;> cases hb : b[i] <;> cases hf : f[i] <;> simp_all

theorem and_clear_l (h : a &&& f = 0) : (a &&& b) &&& f = 0 := by
  rw [bit_iff] at *; intro i hi; have := h i hi; simp at *
  cases ha : a[i] <;> cases hb : b[i] <;> cases hf : f[i] <;> simp_all

theorem and_clear_r (h : b &&& f = 0) : (a &&& b) &&& f = 0 := by
  rw [bit_iff] at *; intro i hi; have := h i hi; simp at *
  cases ha : a[i] <;> cases hb : b[i] <;> cases hf : f[i] <;> simp_all

theorem or_hold_l (h : (a ||| b) &&& f = a ||| b) : a &&& f = a := by
  rw [bit_iff] at *; intro i hi; have := h i hi; simp at *
  cases ha : a[i] <;> cases hb : b[i] <;> cases hf : f[i] <;> simp_all

theorem or_hold_r (h : (a ||| b) &&& f = a ||| b) : b &&& f = b := by
  rw [bit_iff] at *; intro i hi; have := h i hi; simp at *
  cases ha : a[i] <;> cases hb : b[i] <;> cases hf : f[i] <;> simp_all

theorem or_clear_l (h : (a ||| b) &&& f = 0) : a &&& f = 0 := by
  rw [bit_iff] at *; intro i hi; have := h i hi; simp at *
  cases ha : a[i] <;> cases hb : b[i] <;> cases hf : f[i] <;> simp_all

theorem or_clear_r (h : (a ||| b) &&& f = 0) : b &&& f = 0 := by
  rw [bit_iff] at *; intro i hi; have := h i hi; simp at *
  cases ha : a[i] <;> cases hb : b[i] <;> cases hf : f[i] <;> simp_all

theorem bit_zero (h1 : (e ||| x) &&& f = e ||| x) (h2 : e &&& f = 0) : e = 0 := by
  rw [bit_iff] at *; intro i hi; have := h1 i hi; have := h2 i hi; simp at *
  cases he : e[i] <;> cases hx : x[i] <;> cases hf : f[i] <;> simp_all

/-- The mask check `((facts ^ expected) & mask) == 0`, with `expected = must_hold` and
`mask = must_hold | must_not_hold`, says the facts meet both sets of bits. -/
theorem mask_iff (h : mh &&& mnh = 0) :
    ((f ^^^ mh) &&& (mh ||| mnh) = 0) ↔ (mh &&& f = mh ∧ mnh &&& f = 0) := by
  rw [bit_iff] at h
  simp only [bit_iff]
  constructor
  · intro h1; refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;>
    · have := h i hi; have := h1 i hi; simp at *
      cases hm : mh[i] <;> cases hn : mnh[i] <;> cases hf : f[i] <;> simp_all
  · rintro ⟨h1, h2⟩ i hi
    have := h i hi; have := h1 i hi; have := h2 i hi; simp at *
    cases hm : mh[i] <;> cases hn : mnh[i] <;> cases hf : f[i] <;> simp_all

end bits

/-- A guard that can accept: satisfiable, with its requirements met. -/
def OK (facts : BitVec 64) (tl : T → Bool) (al : A → Bool) (a : Acc T A) : Prop :=
  a.unsat = false ∧ Meets facts tl al a

section lemmas
variable {facts : BitVec 64} {tl : T → Bool} {al : A → Bool}

theorem ok_and {a b : Acc T A} (ha : OK facts tl al a) (hb : OK facts tl al b) :
    OK facts tl al (a.and b) := by
  obtain ⟨hau, ham⟩ := ha
  obtain ⟨hbu, hbm⟩ := hb
  simp only [OK, Acc.and, hau, hbu, Bool.or_false, Bool.false_eq_true, ↓reduceIte, true_and]
  refine ⟨or_hold ham.hold hbm.hold, or_clear ham.clear hbm.clear, ?_, ?_⟩
  · intro t ht
    cases hat : a.tweetLabel with
    | some t' => simp [hat] at ht; subst ht; exact ham.tweet _ hat
    | none => simp [hat] at ht; exact hbm.tweet _ ht
  · intro x hx
    cases hax : a.authorLabel with
    | some x' => simp [hax] at hx; subst hx; exact ham.author _ hax
    | none => simp [hax] at hx; exact hbm.author _ hx

theorem ok_or {a b : Acc T A} (h : OK facts tl al a ∨ OK facts tl al b) :
    OK facts tl al (a.or b) := by
  unfold Acc.or
  by_cases hau : a.unsat = true
  · simp only [hau, ↓reduceIte]
    rcases h with h | h
    · exact absurd h.1 (by simp [hau])
    · exact h
  by_cases hbu : b.unsat = true
  · simp only [hau, hbu, ↓reduceIte, Bool.false_eq_true]
    rcases h with h | h
    · exact h
    · exact absurd h.1 (by simp [hbu])
  simp only [hau, hbu, ↓reduceIte, Bool.false_eq_true]
  refine ⟨rfl, ?_⟩
  rcases h with ⟨-, hm⟩ | ⟨-, hm⟩
  · refine ⟨and_hold_l hm.hold, and_clear_l hm.clear, ?_, ?_⟩
    · intro t ht
      by_cases heq : a.tweetLabel = b.tweetLabel <;> simp [heq] at ht
      exact hm.tweet _ (heq ▸ ht)
    · intro x hx
      by_cases heq : a.authorLabel = b.authorLabel <;> simp [heq] at hx
      exact hm.author _ (heq ▸ hx)
  · refine ⟨and_hold_r hm.hold, and_clear_r hm.clear, ?_, ?_⟩
    · intro t ht
      by_cases heq : a.tweetLabel = b.tweetLabel <;> simp [heq] at ht
      exact hm.tweet _ ht
    · intro x hx
      by_cases heq : a.authorLabel = b.authorLabel <;> simp [heq] at hx
      exact hm.author _ hx

theorem and_exact {a b : Acc T A} (he : (a.and b).exact = true)
    (hm : Meets facts tl al (a.and b)) :
    a.exact = true ∧ b.exact = true ∧ Meets facts tl al a ∧ Meets facts tl al b := by
  unfold Acc.and at he hm
  by_cases hu : (a.unsat || b.unsat) = true
  · simp [hu, Acc.unsatisfiable] at he
  simp only [hu, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true] at he hm
  obtain ⟨⟨⟨hae, hbe⟩, htc⟩, hac⟩ := he
  refine ⟨hae, hbe, ⟨or_hold_l hm.hold, or_clear_l hm.clear, ?_, ?_⟩,
    ⟨or_hold_r hm.hold, or_clear_r hm.clear, ?_, ?_⟩⟩
  · intro t ht; exact hm.tweet t (by simp [ht])
  · intro x hx; exact hm.author x (by simp [hx])
  · intro t ht
    cases hat : a.tweetLabel with
    | none => exact hm.tweet t (by simp [hat, ht])
    | some t' =>
      have : t' = t := by simpa [hat, ht] using htc
      exact hm.tweet t (by simp [hat, this])
  · intro x hx
    cases hax : a.authorLabel with
    | none => exact hm.author x (by simp [hax, hx])
    | some x' =>
      have : x' = x := by simpa [hax, hx] using hac
      exact hm.author x (by simp [hax, this])

theorem or_exact {a b : Acc T A} (he : (a.or b).exact = true)
    (hm : Meets facts tl al (a.or b)) :
    (a.exact = true ∧ Meets facts tl al a) ∨ (b.exact = true ∧ Meets facts tl al b) := by
  unfold Acc.or at he hm
  by_cases hau : a.unsat = true
  · simp only [hau, ↓reduceIte] at he hm; exact .inr ⟨he, hm⟩
  by_cases hbu : b.unsat = true
  · simp only [hau, hbu, ↓reduceIte, Bool.false_eq_true] at he hm; exact .inl ⟨he, hm⟩
  simp [hau, hbu] at he

theorem evAll_true {h : L → Bool} {cs : List (Cond L)} :
    evAll h cs = true ↔ ∀ c ∈ cs, ev h c = true := by
  induction cs with
  | nil => simp [evAll]
  | cons c cs ih => simp [evAll, ih]

theorem evAll_false {h : L → Bool} {cs : List (Cond L)} :
    evAll h cs = false ↔ ∃ c ∈ cs, ev h c = false := by
  induction cs with
  | nil => simp [evAll]
  | cons c cs ih => cases hc : ev h c <;> simp [evAll, hc, ih]

theorem evAny_true {h : L → Bool} {cs : List (Cond L)} :
    evAny h cs = true ↔ ∃ c ∈ cs, ev h c = true := by
  induction cs with
  | nil => simp [evAny]
  | cons c cs ih => simp [evAny, ih]

theorem evAny_false {h : L → Bool} {cs : List (Cond L)} :
    evAny h cs = false ↔ ∀ c ∈ cs, ev h c = false := by
  induction cs with
  | nil => simp [evAny]
  | cons c cs ih => cases hc : ev h c <;> simp [evAny, hc, ih]

end lemmas

section compile
set_option linter.unusedSectionVars false
variable {info : L → LeafInfo T A} {h : L → Bool} {facts : BitVec 64} {tl : T → Bool}
  {al : A → Bool} (hA : Agrees info h facts tl al)
include hA

mutual
/-- **Soundness.** If a condition evaluates to `p`, its guard for `p` accepts. -/
theorem compile_sound : ∀ (c : Cond L) (p : Bool), ev h c = p → OK facts tl al (compile info c p)
  | .leaf l, true, hev => ⟨by simp [compile, leafAcc], hA.pos l hev⟩
  | .leaf l, false, hev => by
    refine ⟨by simp [compile, leafAcc], ⟨by simp [compile, leafAcc], ?_, by simp [compile, leafAcc],
      by simp [compile, leafAcc]⟩⟩
    simp only [compile, leafAcc, Bool.false_eq_true, ↓reduceIte]
    false_or_by_contra
    have := hA.bit l (by assumption)
    simp [ev] at hev
    simp_all
  | .not c, p, hev => by
    simp only [ev] at hev
    simpa [compile] using compile_sound c (!p) (by simp [← hev])
  | .named c, p, hev => by simpa [compile] using compile_sound c p hev
  | .all cs, true, hev =>
    andFold_sound cs true _ ⟨rfl, ⟨by simp [Acc.taut], by simp [Acc.taut], by simp [Acc.taut],
      by simp [Acc.taut]⟩⟩ (evAll_true.1 hev)
  | .any cs, false, hev =>
    andFold_sound cs false _ ⟨rfl, ⟨by simp [Acc.taut], by simp [Acc.taut], by simp [Acc.taut],
      by simp [Acc.taut]⟩⟩ (evAny_false.1 hev)
  | .any cs, true, hev => orFold_sound cs true _ (.inr (evAny_true.1 hev))
  | .all cs, false, hev => orFold_sound cs false _ (.inr (evAll_false.1 hev))

theorem andFold_sound : ∀ (cs : List (Cond L)) (p : Bool) (acc : Acc T A),
    OK facts tl al acc → (∀ c ∈ cs, ev h c = p) → OK facts tl al (andFold info cs p acc)
  | [], _, _, hacc, _ => hacc
  | c :: cs, p, acc, hacc, hall =>
    andFold_sound cs p _ (ok_and hacc (compile_sound c p (hall c (by simp))))
      (fun c' hc' => hall c' (by simp [hc']))

theorem orFold_sound : ∀ (cs : List (Cond L)) (p : Bool) (acc : Acc T A),
    (OK facts tl al acc ∨ ∃ c ∈ cs, ev h c = p) → OK facts tl al (orFold info cs p acc)
  | [], _, _, hacc => by
    rcases hacc with hacc | ⟨_, hc, _⟩
    · exact hacc
    · cases hc
  | c :: cs, p, acc, hacc => by
    apply orFold_sound cs p
    rcases hacc with hacc | ⟨c', hc', hev⟩
    · exact .inl (ok_or (.inl hacc))
    · rcases List.mem_cons.1 hc' with heq | hc'
      · exact .inl (ok_or (.inr (compile_sound c p (heq ▸ hev))))
      · exact .inr ⟨c', hc', hev⟩
end

mutual
/-- **Exactness.** If a guard is exact and its requirements are met, the condition
evaluates to `p`. -/
theorem compile_exact : ∀ (c : Cond L) (p : Bool), (compile info c p).exact = true →
    Meets facts tl al (compile info c p) → ev h c = p
  | .leaf l, true, he, hm => hA.suff l he hm
  | .leaf l, false, he, hm => by
    simp only [compile, leafAcc, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq] at he hm
    have hc := hm.clear
    simp only [ev]
    cases hl : h l
    · rfl
    · have h1 := (hA.pos l hl).hold
      simp only [leafAcc, ↓reduceIte] at h1
      exact absurd (bit_zero h1 hc) he
  | .not c, p, he, hm => by
    simp only [compile] at he hm
    simp [ev, compile_exact c (!p) he hm]
  | .named c, p, he, hm => compile_exact c p he hm
  | .all cs, true, he, hm => evAll_true.2 (andFold_exact cs true _ he hm).2.2
  | .any cs, false, he, hm => evAny_false.2 (andFold_exact cs false _ he hm).2.2
  | .any cs, true, he, hm => by
    rcases orFold_exact cs true _ he hm with ⟨he', -⟩ | hex
    · simp [Acc.unsatisfiable] at he'
    · exact evAny_true.2 hex
  | .all cs, false, he, hm => by
    rcases orFold_exact cs false _ he hm with ⟨he', -⟩ | hex
    · simp [Acc.unsatisfiable] at he'
    · exact evAll_false.2 hex

theorem andFold_exact : ∀ (cs : List (Cond L)) (p : Bool) (acc : Acc T A),
    (andFold info cs p acc).exact = true → Meets facts tl al (andFold info cs p acc) →
    acc.exact = true ∧ Meets facts tl al acc ∧ ∀ c ∈ cs, ev h c = p
  | [], _, _, he, hm => ⟨he, hm, by simp⟩
  | c :: cs, p, acc, he, hm => by
    obtain ⟨he', hm', hrest⟩ := andFold_exact cs p _ he hm
    obtain ⟨hae, hbe, ham, hbm⟩ := and_exact he' hm'
    refine ⟨hae, ham, ?_⟩
    intro c' hc'
    rcases List.mem_cons.1 hc' with heq | hc'
    · exact heq ▸ compile_exact c p hbe hbm
    · exact hrest c' hc'

theorem orFold_exact : ∀ (cs : List (Cond L)) (p : Bool) (acc : Acc T A),
    (orFold info cs p acc).exact = true → Meets facts tl al (orFold info cs p acc) →
    (acc.exact = true ∧ Meets facts tl al acc) ∨ ∃ c ∈ cs, ev h c = p
  | [], _, _, he, hm => .inl ⟨he, hm⟩
  | c :: cs, p, acc, he, hm => by
    rcases orFold_exact cs p _ he hm with ⟨he', hm'⟩ | ⟨c', hc', hev⟩
    · rcases or_exact he' hm' with h1 | ⟨hbe, hbm⟩
      · exact .inl h1
      · exact .inr ⟨c, by simp, compile_exact c p hbe hbm⟩
    · exact .inr ⟨c', by simp [hc'], hev⟩
end

end compile

/-! ## Whole rules, as serving checks them -/

/-- The guard `RuleGuard::compile` (`compiled.rs:96-121`) stores for a rule:
`hot_masks`' `(mask, expected)` and the `RuleGuard`'s labels and `exact`. -/
structure RuleGuard (T A : Type) where
  mask : BitVec 64
  expected : BitVec 64
  tweetLabel : Option T
  authorLabel : Option A
  exact : Bool

/-- `RuleGuard::compile`: the audience and `when` conditions, both positive, and'ed. -/
def compileRule (info : L → LeafInfo T A) (audience when : Cond L) : RuleGuard T A :=
  let acc := (compile info audience true).and (compile info when true)
  if acc.unsat || (acc.mustHold &&& acc.mustNotHold) != 0 then ⟨0, 0, none, none, false⟩
  else ⟨acc.mustHold ||| acc.mustNotHold, acc.mustHold, acc.tweetLabel, acc.authorLabel, acc.exact⟩

/-- What makes `fold_from` skip a rule (`engine.rs:246,256,261`): a fact under the mask
differs from what the guard expects, or a required label is missing
(`RuleGuard::rejects_labels`, `compiled.rs:123-139`). -/
def rejects (facts : BitVec 64) (tl : T → Bool) (al : A → Bool) (g : RuleGuard T A) : Bool :=
  ((facts ^^^ g.expected) &&& g.mask) != 0 ||
    g.tweetLabel.any (fun t => !tl t) || g.authorLabel.any (fun x => !al x)

section rules
variable {info : L → LeafInfo T A} {h : L → Bool} {facts : BitVec 64} {tl : T → Bool}
  {al : A → Bool}

/-- **A rule that holds is never skipped.** -/
theorem rule_sound (hA : Agrees info h facts tl al) (audience when : Cond L)
    (hev : (ev h audience && ev h when) = true) :
    rejects facts tl al (compileRule info audience when) = false := by
  simp only [Bool.and_eq_true] at hev
  have hok := ok_and (compile_sound hA audience true hev.1) (compile_sound hA when true hev.2)
  simp only [compileRule]
  split
  · simp [rejects]
  · rename_i hc
    obtain ⟨-, hm⟩ := hok
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hc
    simp only [rejects, Bool.or_eq_false_iff, bne_eq_false_iff_eq]
    refine ⟨⟨(mask_iff hc.2).2 ⟨hm.hold, hm.clear⟩, ?_⟩, ?_⟩
    · cases ht : (compile info audience true |>.and (compile info when true)).tweetLabel with
      | none => rfl
      | some t => simp [hm.tweet t ht]
    · cases hx : (compile info audience true |>.and (compile info when true)).authorLabel with
      | none => rfl
      | some x => simp [hm.author x hx]

/-- **An exact rule that isn't skipped holds**, so firing it without evaluating its
condition (`engine.rs:265-266`) is right. -/
theorem rule_exact (hA : Agrees info h facts tl al) (audience when : Cond L)
    (he : (compileRule info audience when).exact = true)
    (hr : rejects facts tl al (compileRule info audience when) = false) :
    (ev h audience && ev h when) = true := by
  simp only [compileRule] at he hr
  split at he
  · simp at he
  rename_i hc
  simp only [hc, Bool.false_eq_true, ↓reduceIte] at hr
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hc
  simp only [rejects, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hr
  obtain ⟨⟨hmask, htl⟩, hal⟩ := hr
  have h0 := hc.2
  have hm : Meets facts tl al ((compile info audience true).and (compile info when true)) := by
    refine ⟨((mask_iff h0).1 hmask).1, ((mask_iff h0).1 hmask).2, ?_, ?_⟩
    · intro t ht; simpa [ht] using htl
    · intro x hx; simpa [hx] using hal
  obtain ⟨hae, hwe, ham, hwm⟩ := and_exact he hm
  simp [compile_exact hA audience true hae ham, compile_exact hA when true hwe hwm]

end rules

end XFormalize.Visibility.Guard
