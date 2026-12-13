import Guard.Funs
import XFormalize.Visibility.Guard

/-!
# The extracted guard compiler computes the model

`Guard/Funs.lean` is Aeneas's translation of X's rule-guard compiler
(`compiled.rs`, in `aeneas/guard`). This file proves the extracted
`compile_cond` and `compile_guard` compute exactly the model's `compile` and
`compileRule` (`XFormalize.Visibility.Guard`), with each leaf's bits read from
the extracted `leaf_bits` table. So the model's soundness and exactness
theorems hold of X's compiler.
-/

open Aeneas Aeneas.Std Result
open XFormalize.Visibility.Guard

namespace guard

deriving instance DecidableEq for SafetyLabelType
deriving instance DecidableEq for AuthorLabel

/-! ## Abstraction maps -/

theorem sizeOf_lt_listN {α : Type} [SizeOf α] {n : Nat} (l : Data.ListN.ListN α n) (x : α)
    (h : x ∈ l.toList) : sizeOf x < sizeOf l := by
  induction l with
  | nil => simp [Data.ListN.ListN.toList] at h
  | cons a l ih =>
    simp only [Data.ListN.ListN.toList, List.mem_cons] at h
    rcases h with rfl | h
    · simp; omega
    · have := ih h; simp; omega

theorem sizeOf_lt_vec {α : Type} [SizeOf α] (v : alloc.vec.Vec α) (x : α) (h : x ∈ v.val) :
    sizeOf x < sizeOf v := by
  obtain ⟨⟨n, l, _⟩⟩ := v
  have := sizeOf_lt_listN l x (by simpa [alloc.vec.Vec.val, Slice.val] using h)
  simp; omega

/-- An extracted condition as a model condition; leaves stay X's predicates. -/
def absCond : RuleCond → Cond Predicate
  | .Leaf p => .leaf p
  | .All cs => .all (cs.val.attach.map fun c => absCond c.1)
  | .Any cs => .any (cs.val.attach.map fun c => absCond c.1)
  | .Not c => .not (absCond c)
  | .Named c => .named (absCond c)
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := sizeOf_lt_vec _ _ c.2; omega)

def absAcc (a : GuardAcc) : Acc SafetyLabelType AuthorLabel :=
  ⟨a.must_hold.bv, a.must_not_hold.bv, a.required_tweet_label, a.required_author_label,
    a.unsatisfiable, a.exact⟩

theorem bit_eq (i : U32) (h : i.val < 64) : bit i = ok ⟨(1#u64).bv.shiftLeft i.val⟩ := by
  simp only [bit, HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft]
  split
  · rfl
  · simp_all

theorem leaf_bits_ok (p : Predicate) : ∃ v, leaf_bits p = ok v := by
  rcases p with l | l <;> cases l <;> (try rename_i x; cases x) <;>
    simp (disch := simp) only [leaf_bits, global_simps, bit_eq, lift, bind_ok] <;>
    exact ⟨_, rfl⟩

/-- Every leaf's row of the `leaf_bits` table. -/
noncomputable def info (p : Predicate) : LeafInfo SafetyLabelType AuthorLabel :=
  let v := Classical.choose (leaf_bits_ok p)
  ⟨v.1.bv, v.2.1.bv, v.2.2.1, v.2.2.2⟩

/-! ## The pieces -/

theorem option_eq_spec {T : Type} [DecidableEq T] (inst : core.cmp.PartialEq T T)
    (h : ∀ a b, inst.eq a b = ok (decide (a = b))) (a b : Option T) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq inst a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, h]

theorem tweet_eq (a b : SafetyLabelType) :
    SafetyLabelType.Insts.CoreCmpPartialEqSafetyLabelType.eq a b = ok (decide (a = b)) := by
  simp [SafetyLabelType.Insts.CoreCmpPartialEqSafetyLabelType.eq]

theorem author_eq (a b : AuthorLabel) :
    AuthorLabel.Insts.CoreCmpPartialEqAuthorLabel.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [AuthorLabel.Insts.CoreCmpPartialEqAuthorLabel.eq, AuthorLabel.read_discriminant]

theorem tweet_opt_eq (a b : Option SafetyLabelType) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      SafetyLabelType.Insts.CoreCmpPartialEqSafetyLabelType a b = ok (decide (a = b)) :=
  option_eq_spec _ tweet_eq a b

theorem author_opt_eq (a b : Option AuthorLabel) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      AuthorLabel.Insts.CoreCmpPartialEqAuthorLabel a b = ok (decide (a = b)) :=
  option_eq_spec _ author_eq a b

theorem ite_ok {α} (c : Prop) [Decidable c] (a b : α) :
    (if c then (ok a : Result α) else ok b) = ok (if c then a else b) := by
  split <;> rfl

theorem bne_opt {α} [DecidableEq α] (a b : Option α) : (a != b) = !decide (a = b) := by
  by_cases h : a = b <;> simp [h]

theorem option_or (a b : Option T) : core.option.Option.or a b = ok (a.or b) := by
  cases a <;> rfl

theorem and_spec (a b : GuardAcc) :
    ∃ c, GuardAcc.and a b = ok c ∧ absAcc c = (absAcc a).and (absAcc b) := by
  rcases a with ⟨mh, mnh, tl, al, u, e⟩; rcases b with ⟨mh', mnh', tl', al', u', e'⟩
  cases u <;> cases u' <;> simp [GuardAcc.and, GuardAcc.UNSATISFIABLE, absAcc, Acc.and,
    Acc.unsatisfiable, lift, option_or, core.cmp.PartialEq.ne.trait_default,
    core.cmp.PartialEq.ne.default, tweet_opt_eq, author_opt_eq, ite_ok, bne_opt]
  split_ifs <;> simp_all <;> (cases tl <;> cases tl' <;> cases al <;> cases al' <;> simp_all)

theorem or_spec (a b : GuardAcc) :
    ∃ c, GuardAcc.or a b = ok c ∧ absAcc c = (absAcc a).or (absAcc b) := by
  rcases a with ⟨mh, mnh, tl, al, u, e⟩; rcases b with ⟨mh', mnh', tl', al', u', e'⟩
  cases u <;> cases u' <;> simp [GuardAcc.or, absAcc, Acc.or, lift, tweet_opt_eq,
    author_opt_eq, ite_ok]
  split_ifs <;> simp_all

theorem compile_leaf_spec (p : Predicate) (pos : Bool) :
    ∃ c, compile_leaf p pos = ok c ∧ absAcc c = leafAcc (info p) pos := by
  obtain ⟨⟨e, i, t, a⟩, hv⟩ := leaf_bits_ok p
  have hz : (e = 0#u64) ↔ e.bv = 0#64 := UScalar.eq_equiv_bv_eq e 0#u64
  by_cases h : e = 0#u64
  · subst h
    cases pos <;> simp [compile_leaf, hv, info, leafAcc, absAcc, lift, ite_ok]
    split_ifs <;> simp_all
  · have hb : e.bv ≠ 0#64 := fun h' => h (hz.2 h')
    have hval : e.val ≠ 0 := fun h' => h (UScalar.eq_of_val_eq (by simpa using h'))
    cases pos <;> simp [compile_leaf, hv, info, leafAcc, absAcc, lift, hb, hval]
    rw [Bool.eq_iff_iff]; simp only [bne_iff_ne]; exact ⟨fun _ => hb, fun _ => h⟩

/-! ## The recursion -/

theorem usize_succ (i : Usize) (h : i.val < Usize.max) :
    ∃ j : Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  have hb : UScalar.inBounds UScalarTy.Usize (i.val + 1) := by
    simp [UScalar.inBounds]; scalar_tac
  refine ⟨UScalar.ofNatCore (i.val + 1) hb, ?_, by simp⟩
  simp only [HAdd.hAdd, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt]
  rw [dite_eq_left_of_eq_true (eq_true ((UScalar.check_bounds_eq_inBounds _ _).2 (by simpa using hb)))]
  rfl

theorem drop_map_cons {α β} {l : List α} {i : Nat} (h : i < l.length) (f : α → β) :
    (l.drop i).map f = f l[i] :: (l.drop (i + 1)).map f := by
  rw [List.drop_eq_getElem_cons h]; rfl

theorem absCond_all (cs : alloc.vec.Vec RuleCond) : absCond (.All cs) = .all (cs.val.map absCond) := by
  rw [absCond]; simp

theorem absCond_any (cs : alloc.vec.Vec RuleCond) : absCond (.Any cs) = .any (cs.val.map absCond) := by
  rw [absCond]; simp

@[simp] theorem absAcc_taut : absAcc GuardAcc.TAUTOLOGY = Acc.taut := by
  simp [absAcc, GuardAcc.TAUTOLOGY, Acc.taut]

@[simp] theorem absAcc_unsat : absAcc GuardAcc.UNSATISFIABLE = Acc.unsatisfiable := by
  simp [absAcc, GuardAcc.UNSATISFIABLE, Acc.unsatisfiable]

mutual
/-- **The extracted `compile_cond` computes the model's `compile`.** -/
theorem compile_cond_spec (c : RuleCond) (p : Bool) :
    ∃ r, compile_cond c p = ok r ∧ absAcc r = compile info (absCond c) p := by
  match c with
  | .Leaf q =>
    rw [compile_cond]; simpa [absCond, compile] using compile_leaf_spec q p
  | .Not c =>
    rw [compile_cond]; simpa [absCond, compile] using compile_cond_spec c (!p)
  | .Named c =>
    rw [compile_cond]; simpa [absCond, compile] using compile_cond_spec c p
  | .All cs =>
    rw [compile_cond, absCond_all]
    cases p
    · obtain ⟨r, h1, h2⟩ := or_fold_spec cs 0#usize false GuardAcc.UNSATISFIABLE (by simp)
      exact ⟨r, by simpa using h1, by simpa [compile] using h2⟩
    · obtain ⟨r, h1, h2⟩ := and_fold_spec cs 0#usize true GuardAcc.TAUTOLOGY (by simp)
      exact ⟨r, by simpa using h1, by simpa [compile] using h2⟩
  | .Any cs =>
    rw [compile_cond, absCond_any]
    cases p
    · obtain ⟨r, h1, h2⟩ := and_fold_spec cs 0#usize false GuardAcc.TAUTOLOGY (by simp)
      exact ⟨r, by simpa using h1, by simpa [compile] using h2⟩
    · obtain ⟨r, h1, h2⟩ := or_fold_spec cs 0#usize true GuardAcc.UNSATISFIABLE (by simp)
      exact ⟨r, by simpa using h1, by simpa [compile] using h2⟩
termination_by (sizeOf c, 0)
decreasing_by all_goals simp_wf

theorem and_fold_spec (v : alloc.vec.Vec RuleCond) (i : Usize) (p : Bool) (acc : GuardAcc)
    (hi : i.val ≤ v.length) :
    ∃ r, and_fold v i p acc = ok r ∧
      absAcc r = andFold info ((v.val.drop i.val).map absCond) p (absAcc acc) := by
  rw [and_fold]
  have hl : v.length = v.val.length := rfl
  by_cases h : i.val < v.length
  · obtain ⟨g, hg1, hg2⟩ := compile_cond_spec (v.val[i.val]) p
    obtain ⟨a', ha1, ha2⟩ := and_spec acc g
    obtain ⟨j, hj1, hj2⟩ := usize_succ i (by have := v.property; omega)
    obtain ⟨r, hr1, hr2⟩ := and_fold_spec v j p a' (by omega)
    refine ⟨r, ?_, ?_⟩
    · simp [h, alloc.vec.Vec.index_usize, hg1, ha1, hj1, hr1]
    · rw [hr2, hj2, drop_map_cons h, andFold, ha2, hg2]
  · refine ⟨acc, by simp [h], ?_⟩
    simp [List.drop_eq_nil_of_le (by omega : v.val.length ≤ i.val), List.map_nil, andFold]
termination_by (sizeOf v, v.length - i.val)
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Or.inl (sizeOf_lt_vec _ _ (List.getElem_mem _))
    | omega

theorem or_fold_spec (v : alloc.vec.Vec RuleCond) (i : Usize) (p : Bool) (acc : GuardAcc)
    (hi : i.val ≤ v.length) :
    ∃ r, or_fold v i p acc = ok r ∧
      absAcc r = orFold info ((v.val.drop i.val).map absCond) p (absAcc acc) := by
  rw [or_fold]
  have hl : v.length = v.val.length := rfl
  by_cases h : i.val < v.length
  · obtain ⟨g, hg1, hg2⟩ := compile_cond_spec (v.val[i.val]) p
    obtain ⟨a', ha1, ha2⟩ := or_spec acc g
    obtain ⟨j, hj1, hj2⟩ := usize_succ i (by have := v.property; omega)
    obtain ⟨r, hr1, hr2⟩ := or_fold_spec v j p a' (by omega)
    refine ⟨r, ?_, ?_⟩
    · simp [h, alloc.vec.Vec.index_usize, hg1, ha1, hj1, hr1]
    · rw [hr2, hj2, drop_map_cons h, orFold, ha2, hg2]
  · refine ⟨acc, by simp [h], ?_⟩
    simp [List.drop_eq_nil_of_le (by omega : v.val.length ≤ i.val), List.map_nil, orFold]
termination_by (sizeOf v, v.length - i.val)
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Or.inl (sizeOf_lt_vec _ _ (List.getElem_mem _))
    | omega
end

/-! ## Whole rules -/

/-- The guard `compile_guard` returns, as the model's `RuleGuard`. -/
def absGuard (g : (U64 × U64) × (Option SafetyLabelType × Option AuthorLabel × Bool)) :
    XFormalize.Visibility.Guard.RuleGuard SafetyLabelType AuthorLabel :=
  ⟨g.1.1.bv, g.1.2.bv, g.2.1, g.2.2.1, g.2.2.2⟩

/-- **The extracted `compile_guard` (`RuleGuard::compile`) computes the model's
`compileRule`.** -/
theorem compile_guard_spec (audience when : RuleCond) :
    ∃ g, compile_guard audience when = ok g ∧
      absGuard g = compileRule info (absCond audience) (absCond when) := by
  obtain ⟨g1, h1, e1⟩ := compile_cond_spec audience true
  obtain ⟨g2, h2, e2⟩ := compile_cond_spec when true
  obtain ⟨acc, h3, e3⟩ := and_spec g1 g2
  simp only [compileRule, ← e1, ← e2, ← e3]
  have hz : (acc.must_hold &&& acc.must_not_hold = 0#u64) ↔
      acc.must_hold.bv &&& acc.must_not_hold.bv = 0#64 := by
    rw [UScalar.eq_equiv_bv_eq]; simp
  by_cases hu : acc.unsatisfiable = true
  · simp [compile_guard, h1, h2, h3, hu, absGuard, absAcc]
  · by_cases hm : acc.must_hold &&& acc.must_not_hold = 0#u64
    · have hm' := hz.1 hm
      have hv : acc.must_hold.val &&& acc.must_not_hold.val = 0 := by
        rw [← UScalar.val_and, hm]; rfl
      simp [compile_guard, h1, h2, h3, hu, hm', hv, absGuard, absAcc, lift]
    · have hm' : ¬ acc.must_hold.bv &&& acc.must_not_hold.bv = 0#64 := fun h => hm (hz.2 h)
      have hv : ¬ acc.must_hold.val &&& acc.must_not_hold.val = 0 :=
        fun h => hm (UScalar.eq_of_val_eq (by rw [UScalar.val_and]; simpa using h))
      simp [compile_guard, h1, h2, h3, hu, hm', hv, absGuard, absAcc, lift]

/-! ## The guards X serves are sound and exact

`Agrees` (`XFormalize.Visibility.Guard`) is the one assumption: each leaf's
row in X's `leaf_bits` table matches how the leaf is evaluated and how the
request's facts are filled in. Given it, the guard X's compiler builds for any
rule skips the rule only when the rule is false, and when it is exact, it
fires the rule only when the rule is true. -/

variable {h : Predicate → Bool} {facts : BitVec 64} {tl : SafetyLabelType → Bool}
  {al : AuthorLabel → Bool}

/-- **A rule that holds is never skipped by the guard X compiles for it.** -/
theorem compiled_guard_sound (hA : Agrees info h facts tl al) (audience when : RuleCond)
    (hev : (ev h (absCond audience) && ev h (absCond when)) = true) :
    ∃ g, compile_guard audience when = ok g ∧ rejects facts tl al (absGuard g) = false := by
  obtain ⟨g, hg, he⟩ := compile_guard_spec audience when
  exact ⟨g, hg, he ▸ rule_sound hA _ _ hev⟩

/-- **An exact guard X compiles only fires rules that hold.** -/
theorem compiled_guard_exact (hA : Agrees info h facts tl al) (audience when : RuleCond)
    {g} (hg : compile_guard audience when = ok g) (hx : g.2.2.2 = true)
    (hr : rejects facts tl al (absGuard g) = false) :
    (ev h (absCond audience) && ev h (absCond when)) = true := by
  obtain ⟨g', hg', he⟩ := compile_guard_spec audience when
  obtain rfl : g = g' := Result.ok_injective (hg.symm.trans hg')
  exact rule_exact hA _ _ (by rw [← he]; exact hx) (by rw [← he]; exact hr)

end guard
