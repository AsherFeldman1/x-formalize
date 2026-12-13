import Mute.Funs

/-!
# Muted words: For You checks less than Following

`Mute/Funs.lean` is Aeneas's translation of home-mixer's two muted-keyword
filters (`aeneas/mute`): `for_you_keeps` is For You's
`ViewerMutedKeywordFilter`, `following_keeps` is the Following tab's
`FollowingViewerMutedKeywordFilter`. X's text matcher is not published, so
both are generic in it. Here the matcher is any total one, given by three
functions of its state (`matcherOf`).

For You checks only the post's own text. Following also checks the post it
quotes and the posts it replies to. So, for every matcher, Following drops
everything For You drops (`following_drops_more`), and a quote of a muted post
is dropped from Following but kept in For You (`quote_leaks_into_for_you`);
likewise a reply under one (`reply_leaks_into_for_you`), though For You never
fetches reply-ancestor text, so that one is about the filter alone.

X's claim has two readings, both stated at the end: For You satisfies the narrow
one (`HidesOwnMuted`, a post whose own text has a muted word is dropped) and
breaks the broad one (`HidesMuted`, a post that shows a muted word, in its text or
in the post it quotes, is dropped), which Following satisfies.
-/

open Aeneas Aeneas.Std Result

namespace mute

variable {T M : Type}

/-- The `Matcher` trait instance of three total functions: whether the ASCII
prefilter may reject, the prefilter, and the full match. -/
def matcherOf (pre : M → Bool) (may mat : M → T → Bool) : Matcher M T :=
  ⟨fun m => ok (pre m), fun m t => ok (may m t), fun m t => ok (mat m t)⟩

/-- The `Text` trait instance of an emptiness test. -/
def textOf (empty : T → Bool) : Text T := ⟨fun t => ok (empty t)⟩

section
variable (empty : T → Bool) (pre : M → Bool) (may mat : M → T → Bool) (m : M)

/-- Following's test of one text (`text_matches`). -/
def hit (u : Bool) (t : T) : Bool := !empty t && mat m t && (!u || may m t)

theorem for_you_keeps_eq (nm : Bool) (c : PostCandidate T) :
    for_you_keeps (textOf empty) (matcherOf pre may mat) nm m c =
      ok (nm || !(mat m c.tweet_text && (!pre m || may m c.tweet_text))) := by
  rcases nm with _ | _ <;> rcases hp : pre m <;> rcases hy : may m c.tweet_text <;>
    rcases ht : mat m c.tweet_text <;> simp [for_you_keeps, matcherOf, hp, hy, ht]

theorem text_matches_eq (u : Bool) (t : T) :
    text_matches (textOf empty) (matcherOf pre may mat) m u t = ok (hit empty may mat m u t) := by
  rcases he : empty t <;> rcases u <;> rcases hy : may m t <;> rcases ht : mat m t <;>
    simp [text_matches, textOf, matcherOf, hit, he, hy, ht]

theorem ancestors_match_eq (u : Bool) (v : alloc.vec.Vec (U64 × T)) (i : Usize)
    (hi : i.val ≤ v.length) :
    ancestors_match (textOf empty) (matcherOf pre may mat) m u v i =
      ok ((v.val.drop i.val).any (fun p => hit empty may mat m u p.2)) := by
  rw [ancestors_match]
  have hl : v.length = v.val.length := rfl
  by_cases h : i.val < v.length
  · have hs : ¬ (i ≥ alloc.vec.Vec.len v) := by
      simp only [alloc.vec.Vec.len, ge_iff_le, not_le]; scalar_tac
    have hmax : i.val + 1 ≤ Usize.max := by have := v.property; scalar_tac
    have hb : UScalar.inBounds UScalarTy.Usize (i.val + 1) := by
      simp [UScalar.inBounds]; scalar_tac
    have hj : i + 1#usize = ok (UScalar.ofNatCore (i.val + 1) hb) := by
      simp only [HAdd.hAdd, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt]
      rw [dite_eq_left_of_eq_true (eq_true ((UScalar.check_bounds_eq_inBounds _ _).2 (by simpa using hb)))]
      rfl
    have ih := ancestors_match_eq u v (UScalar.ofNatCore (i.val + 1) hb) (by simp; omega)
    simp only [hs, ite_false]
    simp [alloc.vec.Vec.index_usize, h, text_matches_eq, hj, ih]
    rw [List.drop_eq_getElem_cons (by omega : i.val < v.val.length)]
    generalize v.val[i.val] = x
    rcases x with ⟨_, t⟩
    cases hh : hit empty may mat m u t <;> simp [hh]
  · have hs : i ≥ alloc.vec.Vec.len v := by
      simp only [alloc.vec.Vec.len, ge_iff_le]; scalar_tac
    simp [hs, List.drop_eq_nil_of_le (by omega : v.val.length ≤ i.val)]
termination_by v.length - i.val
decreasing_by simp; omega

theorem candidate_matches_eq (c : PostCandidate T) (u : Bool) :
    candidate_matches (textOf empty) (matcherOf pre may mat) c m u =
      ok (hit empty may mat m u c.tweet_text ||
        c.quoted_tweet_text.any (hit empty may mat m u) ||
        c.ancestor_texts.val.any (fun p => hit empty may mat m u p.2)) := by
  have ha := ancestors_match_eq empty pre may mat m u c.ancestor_texts 0#usize (by simp)
  rw [show ((0#usize : Usize).val) = 0 from rfl, List.drop_zero] at ha
  rw [candidate_matches]
  cases h1 : hit empty may mat m u c.tweet_text <;> cases hq : c.quoted_tweet_text with
  | none => simp [text_matches_eq, h1, ha]
  | some q => cases h2 : hit empty may mat m u q <;> simp [text_matches_eq, h1, h2, ha]

theorem following_keeps_eq (nm : Bool) (c : PostCandidate T) :
    following_keeps (textOf empty) (matcherOf pre may mat) nm m c =
      ok (nm || !(hit empty may mat m (pre m) c.tweet_text ||
        c.quoted_tweet_text.any (hit empty may mat m (pre m)) ||
        c.ancestor_texts.val.any (fun p => hit empty may mat m (pre m) p.2))) := by
  rcases nm with _ | _
  · rw [following_keeps]; simp only [matcherOf, bind_ok]
    rw [← matcherOf, candidate_matches_eq]; simp
  · simp [following_keeps]

/-! ## The theorems -/

/-- **Following drops everything For You drops**, for every matcher that
matches no empty text. -/
theorem following_drops_more (hE : ∀ t, empty t = true → mat m t = false)
    (nm : Bool) (c : PostCandidate T)
    (h : for_you_keeps (textOf empty) (matcherOf pre may mat) nm m c = ok false) :
    following_keeps (textOf empty) (matcherOf pre may mat) nm m c = ok false := by
  rw [for_you_keeps_eq] at h
  have h := Result.ok_injective h
  rw [following_keeps_eq]
  rcases he : empty c.tweet_text
  · simp_all [hit]
  · simp_all

/-- **For You never looks past the post's own text**: if that text is not
matched, For You keeps the post, whatever it quotes or replies to. -/
theorem for_you_reads_own_text (nm : Bool) (c : PostCandidate T)
    (h : mat m c.tweet_text = false) :
    for_you_keeps (textOf empty) (matcherOf pre may mat) nm m c = ok true := by
  simp [for_you_keeps_eq, h]

/-- A prefilter is sound when it never rejects a text the matcher matches. -/
def Sound : Prop := ∀ t, mat m t = true → may m t = true

/-- **A quote of a muted post leaks into For You.** Mutes are set, the
prefilter is sound, the post's own text is not matched, and the post it
quotes is: Following drops it, For You keeps it. -/
theorem quote_leaks_into_for_you (hS : Sound may mat m) (c : PostCandidate T) (q : T)
    (hown : mat m c.tweet_text = false) (hq : c.quoted_tweet_text = some q)
    (hqe : empty q = false) (hqm : mat m q = true) :
    for_you_keeps (textOf empty) (matcherOf pre may mat) false m c = ok true ∧
    following_keeps (textOf empty) (matcherOf pre may mat) false m c = ok false := by
  refine ⟨for_you_reads_own_text empty pre may mat m false c hown, ?_⟩
  rw [following_keeps_eq, hq]
  simp [hit, hqe, hqm, hS q hqm]

/-- **A reply under a muted post leaks into For You**, the same way. -/
theorem reply_leaks_into_for_you (hS : Sound may mat m) (c : PostCandidate T) (id : U64) (a : T)
    (hown : mat m c.tweet_text = false) (ha : (id, a) ∈ c.ancestor_texts.val)
    (hae : empty a = false) (ham : mat m a = true) :
    for_you_keeps (textOf empty) (matcherOf pre may mat) false m c = ok true ∧
    following_keeps (textOf empty) (matcherOf pre may mat) false m c = ok false := by
  refine ⟨for_you_reads_own_text empty pre may mat m false c hown, ?_⟩
  rw [following_keeps_eq]
  have : c.ancestor_texts.val.any (fun p => hit empty may mat m (pre m) p.2) = true :=
    List.any_eq_true.2 ⟨(id, a), ha, by simp [hit, hae, ham, hS a ham]⟩
  simp [this]

end

/-! ## A concrete instance -/

/-- A text as the tokenizer leaves it: a list of words. -/
abbrev Words := List String

/-- A matcher for one muted word: a text matches when it contains the word. Its
pre-check is the full match, so it is sound. -/
def hasWord (w : String) (t : Words) : Bool := t.contains w

/-- A post that says nothing muted, quoting one that says "spoiler". -/
def quotePost : PostCandidate Words :=
  ⟨["great", "episode"], some ["huge", "spoiler", "ahead"], alloc.vec.Vec.new _⟩

/-- **The leak happens.** With "spoiler" muted, For You keeps `quotePost` and
Following drops it. -/
theorem quote_leak_example :
    for_you_keeps (textOf List.isEmpty) (matcherOf (fun _ => true) hasWord hasWord) false
      "spoiler" quotePost = ok true ∧
    following_keeps (textOf List.isEmpty) (matcherOf (fun _ => true) hasWord hasWord) false
      "spoiler" quotePost = ok false :=
  quote_leaks_into_for_you List.isEmpty (fun _ => true) hasWord hasWord "spoiler"
    (fun _ h => h) quotePost _ (by decide) rfl (by decide) (by decide)

/-! ## X's claim, read two ways

X's README: For You's filter removes "posts matching the viewer's muted keywords".
X's Muted words settings page: you won't "see posts with those words in your Home
timeline".

* Narrow: a post whose own text has a muted word is dropped.
* Broad: a post that shows a muted word, in its own text or in the post it quotes, is
  dropped. -/

section
variable (empty : T → Bool) (pre : M → Bool) (may mat : M → T → Bool) (m : M)

/-- The narrow reading, for a filter `keeps`. -/
def HidesOwnMuted (keeps : M → PostCandidate T → Result Bool) : Prop :=
  ∀ c : PostCandidate T, mat m c.tweet_text = true → keeps m c = ok false

/-- The broad reading, for a filter `keeps`. -/
def HidesMuted (keeps : M → PostCandidate T → Result Bool) : Prop :=
  ∀ c : PostCandidate T, (mat m c.tweet_text || c.quoted_tweet_text.any (mat m)) = true →
    keeps m c = ok false

/-- **For You satisfies the narrow reading**, for every matcher with a sound pre-check. -/
theorem for_you_hides_own_muted (hS : Sound may mat m) :
    HidesOwnMuted mat m (for_you_keeps (textOf empty) (matcherOf pre may mat) false) := by
  intro c hc
  simp [for_you_keeps_eq, hc, hS _ hc]

/-- **Following satisfies the broad reading**, for every matcher with a sound pre-check
that matches no empty text. -/
theorem following_hides_muted (hS : Sound may mat m) (hE : ∀ t, empty t = true → mat m t = false) :
    HidesMuted mat m (following_keeps (textOf empty) (matcherOf pre may mat) false) := by
  intro c hc
  have hit_of : ∀ t, mat m t = true → hit empty may mat m (pre m) t = true := by
    intro t ht
    have he : empty t = false := by
      cases h : empty t
      · rfl
      · simp [hE t h] at ht
    simp [hit, he, ht, hS t ht]
  rw [following_keeps_eq]
  simp only [Bool.or_eq_true] at hc
  rcases hc with h | h
  · simp [hit_of _ h]
  · cases hq : c.quoted_tweet_text with
    | none => simp [hq] at h
    | some q => simp [hq] at h; simp [hit_of _ h]

/-- **For You breaks the broad reading**, for every matcher with a sound pre-check that
matches some nonempty text and fails to match some text. -/
theorem for_you_breaks_hides_muted (hS : Sound may mat m) (t q : T)
    (ht : mat m t = false) (hqe : empty q = false) (hq : mat m q = true) :
    ¬ HidesMuted mat m (for_you_keeps (textOf empty) (matcherOf pre may mat) false) := by
  intro h
  have hdrop := h ⟨t, some q, alloc.vec.Vec.new _⟩ (by simp [hq])
  rw [(quote_leaks_into_for_you empty pre may mat m hS ⟨t, some q, alloc.vec.Vec.new _⟩ q
    ht rfl hqe hq).1] at hdrop
  exact absurd (Result.ok_injective hdrop) (by decide)
end

/-- The broad reading fails with a concrete matcher: muting "spoiler". -/
theorem for_you_breaks_hides_muted_example :
    ¬ HidesMuted hasWord "spoiler"
      (for_you_keeps (textOf List.isEmpty) (matcherOf (fun _ => true) hasWord hasWord) false) :=
  for_you_breaks_hides_muted List.isEmpty (fun _ => true) hasWord hasWord "spoiler"
    (fun _ h => h) ["great", "episode"] ["huge", "spoiler", "ahead"]
    (by decide) (by decide) (by decide)

end mute
