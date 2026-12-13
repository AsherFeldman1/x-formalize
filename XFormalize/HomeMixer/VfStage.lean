/-!
# What happens to a post when the visibility check itself fails

X's README: "Whether a post can be shown at all is decided separately, by
visibility-filtering" (`README.md:89`). This file models the path from the
visibility-filtering client to the feed's two visibility filters, and proves:

* `failed_lookup_survives`: a post whose visibility lookup returned an error is
  never removed by `VFFilter` or `AncillaryVFFilter`.
* `outage_keeps_everything`: if every RPC to visibility-filtering fails (the
  service is down, or the deadline passes), the visibility stage removes
  nothing.
* By contrast, `unanswered_post_removed`: if the service answers but leaves a
  post out, the client marks it `NotEvaluated` and `VFFilter` removes it. The
  client fails closed on partial answers and open on failed calls.

The README's sentence has two readings, both stated below: the narrow one
(`VfDecidesWhenAnswered`, a kept post with a verdict was allowed by it) holds
always (`vf_decides_when_answered`); the broad one (`VfDecides`, every kept post
has a verdict allowing it) fails in an outage (`outage_breaks_vf_decides`).

Cited lines are at the pinned commit (`UPSTREAM.md`).

What lies outside the published code: retries happen inside `RetryingChannel`
(`visibility-filtering-client/vf_rpc.rs:324`, from the unpublished
`xai_x_rpc`). The model starts from the result after retries, which is still an
error when they are exhausted or the deadline passes (`vf_rpc.rs:431-440`).
-/

namespace XFormalize.HomeMixer

/-- `Action` (`visibility-filtering-client/models.rs:57-67`), without the drop reason. -/
inductive Action where
  | allow
  | interstitial
  | avoid
  | downrank
  | drop
  | tombstone
  | notEvaluated
  deriving DecidableEq, Repr

/-- `should_drop_action` (`home-mixer/filters/vf_filter.rs:22-27`). -/
def shouldDropAction : Action → Bool
  | .allow | .interstitial | .avoid | .downrank => false
  | .drop | .tombstone | .notEvaluated => true

/-- `TweetVisibility`, reduced to the field the filters read. -/
structure Visibility where
  action : Action
  deriving DecidableEq, Repr

/-- The visibility fields of `PostCandidate` (`home-mixer/models/candidate.rs:166-170`).
The other fields are carried along untouched. -/
structure Candidate (α : Type) where
  tweetId : Nat
  visibilityAction : Option Action
  dropAncillaryPosts : Option Bool
  rest : α

/-- A candidate's visibility fields hold nothing the two filters would drop
when it reaches post-selection hydration. They default to `None`, and only the
two VF hydrators write them, except that a post re-served from the post cache
(`CachedPostsSource`, `cached_posts_query_hydrator.rs:99-100`) carries the
values of the request that cached it. That request cached only candidates that
passed the post-selection filters or never reached them
(`candidate_pipeline.rs:151-184`, `redis_post_candidate_cache_side_effect.rs:43-66`),
so those values never drop either. -/
def Candidate.undropped {α} (c : Candidate α) : Prop :=
  (∀ a, c.visibilityAction = some a → shouldDropAction a = false) ∧
    c.dropAncillaryPosts ≠ some true

/-- The `HashMap<u64, Result<TweetVisibility>>` the client returns, as a lookup. -/
abbrev Results := Nat → Option (Except String Visibility)

/-! ## The client -/

/-- `chunk_results` (`visibility-filtering-client/vf_client.rs:397-432`): within
a successful response, every requested post the service did not answer is
marked `NotEvaluated`. -/
def chunkResults (answered : Nat → Option Visibility) (id : Nat) : Visibility :=
  (answered id).getD ⟨.notEvaluated⟩

/-- `XaiVfClient::get_result` (`vf_client.rs:438-498`). The requested ids are
split into chunks, one RPC each. A chunk's RPC either answers or fails; on
failure every id in the chunk gets an error (`or_insert_with`, lines 486-492).
The model looks a post up in the first chunk containing it. Within one call ids
are deduplicated, so there is only one; the hydrator's two calls are merged
separately, with the in-network answer winning (`vf_candidate_hydrator.rs:108-110`).
The theorems below take the merged result as given, so this does not matter to
them. -/
def getResult (chunks : List (List Nat))
    (rpc : List Nat → Except String (Nat → Option Visibility)) : Results := fun id =>
  match chunks.find? (fun ch => decide (id ∈ ch)) with
  | none => none
  | some ch =>
    match rpc ch with
    | .error e => some (.error e)
    | .ok answered => some (.ok (chunkResults answered id))

/-! ## The hydrators -/

/-- `visibility_fields` (`vf_candidate_hydrator.rs:172-182`). -/
def visibilityFields : Option (Except String Visibility) → Option Action
  | some (.ok v) => some v.action
  | _ => none

/-- `VFCandidateHydrator::hydrate` for one candidate (`vf_candidate_hydrator.rs:113-127`),
followed by `update_all` (`candidate-pipeline/hydrator.rs:60-65`), which skips
`Err` results. `ancillary` is `should_drop_ancillary`, left abstract. -/
def hydrate {α} (r : Results) (ancillary : Candidate α → Bool) (c : Candidate α) :
    Candidate α :=
  match r c.tweetId with
  | some (.error _) => c
  | res => { c with visibilityAction := visibilityFields res,
                    dropAncillaryPosts := some (ancillary c) }

/-- `VFFollowingCandidateHydrator` for one candidate
(`vf_following_candidate_hydrator.rs:76-105`): an error becomes `None`, which
`apply` skips. -/
def hydrateFollowing {α} (r : Results) (ancillary : Candidate α → Bool)
    (c : Candidate α) : Candidate α :=
  let v : Option (Option Action × Bool) :=
    if let some (.error _) := r c.tweetId then none
    else some (visibilityFields (r c.tweetId), ancillary c)
  match v with
  | none => c
  | some (action, anc) => { c with visibilityAction := action, dropAncillaryPosts := some anc }

/-- The For You and Following feeds' hydrators do the same thing per candidate. -/
theorem hydrateFollowing_eq_hydrate {α} : @hydrateFollowing α = @hydrate α := by
  funext r anc c
  unfold hydrateFollowing hydrate
  rcases r c.tweetId with _ | _ | _ <;> rfl

/-! ## The filters -/

/-- `VFFilter` (`home-mixer/filters/vf_filter.rs:9-19`): the kept candidates. -/
def vfFilter {α} (cs : List (Candidate α)) : List (Candidate α) :=
  cs.filter fun c => !(c.visibilityAction.any shouldDropAction)

/-- `AncillaryVFFilter` (`home-mixer/filters/ancillary_vf_filter.rs:8-19`): the kept
candidates. -/
def ancillaryVfFilter {α} (cs : List (Candidate α)) : List (Candidate α) :=
  cs.filter fun c => !(c.dropAncillaryPosts.getD false)

/-- The visibility stage of both feeds: hydrate, then the two VF filters
(`phoenix_candidate_pipeline.rs:569-571`, `reverse_chron_posts_pipeline.rs:176-177`).
No other filter reads a visibility field. -/
def vfStage {α} (r : Results) (ancillary : Candidate α → Bool) (cs : List (Candidate α)) :
    List (Candidate α) :=
  ancillaryVfFilter (vfFilter (cs.map (hydrate r ancillary)))

/-! ## Results -/

variable {α : Type}

theorem Candidate.undropped.keptByVf {c : Candidate α} (h : c.undropped) :
    (!(c.visibilityAction.any shouldDropAction)) = true := by
  rcases hv : c.visibilityAction with _ | a
  · rfl
  · simp [h.1 a hv]

theorem Candidate.undropped.keptByAncillary {c : Candidate α} (h : c.undropped) :
    (!(c.dropAncillaryPosts.getD false)) = true := by
  rcases hd : c.dropAncillaryPosts with _ | _ | _
  · rfl
  · rfl
  · exact absurd hd h.2

/-- **A post whose visibility lookup failed is never removed by the visibility
filters.** It reaches the rest of the pipeline exactly as it was. -/
theorem failed_lookup_survives (r : Results) (ancillary : Candidate α → Bool)
    (cs : List (Candidate α)) (c : Candidate α) (hc : c ∈ cs) (hf : c.undropped)
    (e : String) (he : r c.tweetId = some (.error e)) :
    c ∈ vfStage r ancillary cs := by
  have hh : hydrate r ancillary c = c := by simp [hydrate, he]
  have hm : c ∈ cs.map (hydrate r ancillary) := List.mem_map.mpr ⟨c, hc, hh⟩
  simp only [vfStage, ancillaryVfFilter, vfFilter, List.mem_filter]
  exact ⟨⟨hm, hf.keptByVf⟩, hf.keptByAncillary⟩

/-- A post is looked up with an error whenever every chunk it was requested in
failed. -/
theorem getResult_error (chunks : List (List Nat))
    (rpc : List Nat → Except String (Nat → Option Visibility)) (id : Nat)
    (hreq : ∃ ch ∈ chunks, id ∈ ch)
    (hfail : ∀ ch ∈ chunks, id ∈ ch → ∃ e, rpc ch = .error e) :
    ∃ e, getResult chunks rpc id = some (.error e) := by
  unfold getResult
  match hfind : chunks.find? (fun ch => decide (id ∈ ch)) with
  | none =>
    obtain ⟨ch, hch, hid⟩ := hreq
    exact absurd (List.find?_eq_none.mp hfind ch hch) (by simpa using hid)
  | some ch =>
    have hmem := List.mem_of_find?_eq_some hfind
    have hid : id ∈ ch := by simpa using List.find?_some hfind
    obtain ⟨e, he⟩ := hfail ch hmem hid
    exact ⟨e, by simp [he]⟩

/-- **If visibility-filtering is unreachable, the visibility stage removes
nothing.** Every candidate was requested (`vf_candidate_hydrator.rs:70-84`) and
every RPC failed, so every candidate passes both filters unchanged. -/
theorem outage_keeps_everything (chunks : List (List Nat))
    (rpc : List Nat → Except String (Nat → Option Visibility))
    (ancillary : Candidate α → Bool) (cs : List (Candidate α))
    (hundropped : ∀ c ∈ cs, c.undropped)
    (hreq : ∀ c ∈ cs, ∃ ch ∈ chunks, c.tweetId ∈ ch)
    (hdown : ∀ ch ∈ chunks, ∃ e, rpc ch = .error e) :
    vfStage (getResult chunks rpc) ancillary cs = cs := by
  have hh : ∀ c ∈ cs, hydrate (getResult chunks rpc) ancillary c = c := by
    intro c hc
    obtain ⟨e, he⟩ := getResult_error chunks rpc c.tweetId (hreq c hc)
      (fun ch hch _ => hdown ch hch)
    simp [hydrate, he]
  have h1 : vfFilter cs = cs :=
    List.filter_eq_self.mpr fun c hc => (hundropped c hc).keptByVf
  have h2 : ancillaryVfFilter cs = cs :=
    List.filter_eq_self.mpr fun c hc => (hundropped c hc).keptByAncillary
  rw [vfStage, List.map_congr_left hh, List.map_id', h1, h2]

/-- **By contrast, an answer that leaves a post out removes it.** When the RPC
for the post's chunk succeeds but the service did not answer for the post, the
client marks it `NotEvaluated` (`vf_client.rs:421-430`) and `VFFilter` removes it. -/
theorem unanswered_post_removed (chunks : List (List Nat))
    (rpc : List Nat → Except String (Nat → Option Visibility))
    (ancillary : Candidate α → Bool) (c : Candidate α) (ch : List Nat)
    (hfind : chunks.find? (fun ch => decide (c.tweetId ∈ ch)) = some ch)
    (answered : Nat → Option Visibility) (hok : rpc ch = .ok answered)
    (hmissing : answered c.tweetId = none) :
    vfFilter [hydrate (getResult chunks rpc) ancillary c] = [] := by
  simp [vfFilter, hydrate, getResult, hfind, hok, chunkResults, hmissing, visibilityFields,
    shouldDropAction]

/-! ## X's claim, read two ways

"Whether a post can be shown at all is decided separately, by visibility-filtering."

* Broad: every post the visibility stage keeps was looked up and allowed.
* Narrow: every post the stage keeps whose lookup returned a verdict was allowed by it. -/

/-- The broad reading: every kept post has a verdict, and the verdict allows it. -/
def VfDecides (r : Results) (ancillary : Candidate α → Bool) (cs : List (Candidate α)) : Prop :=
  ∀ c ∈ vfStage r ancillary cs, ∃ v, r c.tweetId = some (.ok v) ∧ shouldDropAction v.action = false

/-- The narrow reading: a kept post with a verdict was allowed by it. -/
def VfDecidesWhenAnswered (r : Results) (ancillary : Candidate α → Bool)
    (cs : List (Candidate α)) : Prop :=
  ∀ c ∈ vfStage r ancillary cs, ∀ v, r c.tweetId = some (.ok v) → shouldDropAction v.action = false

theorem hydrate_tweetId (r : Results) (ancillary : Candidate α → Bool) (c : Candidate α) :
    (hydrate r ancillary c).tweetId = c.tweetId := by
  unfold hydrate; split <;> rfl

/-- **The narrow reading holds**, whatever the service returns. -/
theorem vf_decides_when_answered (r : Results) (ancillary : Candidate α → Bool)
    (cs : List (Candidate α)) : VfDecidesWhenAnswered r ancillary cs := by
  intro c hc v hv
  simp only [vfStage, ancillaryVfFilter, vfFilter, List.mem_filter, List.mem_map] at hc
  obtain ⟨⟨⟨c0, _, rfl⟩, hkeep⟩, _⟩ := hc
  rw [hydrate_tweetId] at hv
  simpa [hydrate, hv, visibilityFields] using hkeep

/-- **The broad reading fails**: when every call fails, the stage keeps posts that
have no verdict at all. -/
theorem outage_breaks_vf_decides (chunks : List (List Nat))
    (rpc : List Nat → Except String (Nat → Option Visibility))
    (ancillary : Candidate α → Bool) (cs : List (Candidate α))
    (hundropped : ∀ c ∈ cs, c.undropped)
    (hreq : ∀ c ∈ cs, ∃ ch ∈ chunks, c.tweetId ∈ ch)
    (hdown : ∀ ch ∈ chunks, ∃ e, rpc ch = .error e) (hne : cs ≠ []) :
    ¬ VfDecides (getResult chunks rpc) ancillary cs := by
  intro h
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil cs hne
  have hkept : c ∈ vfStage (getResult chunks rpc) ancillary cs := by
    rw [outage_keeps_everything chunks rpc ancillary cs hundropped hreq hdown]; exact hc
  obtain ⟨v, hv, _⟩ := h c hkept
  obtain ⟨e, he⟩ := getResult_error chunks rpc c.tweetId (hreq c hc) (fun ch hch _ => hdown ch hch)
  rw [he] at hv
  cases hv

/-- A concrete outage: one post, one chunk, and the call times out. -/
theorem outage_breaks_vf_decides_example :
    ¬ VfDecides (getResult [[0]] (fun _ => .error "deadline exceeded")) (fun _ => false)
      [(⟨0, none, none, ()⟩ : Candidate Unit)] :=
  outage_breaks_vf_decides _ _ _ _
    (by intro c hc; simp at hc; subst hc; exact ⟨by simp, by simp⟩)
    (by intro c hc; simp at hc; subst hc; exact ⟨[0], by simp, by simp⟩)
    (by intro ch hch; exact ⟨_, rfl⟩) (by simp)

end XFormalize.HomeMixer
