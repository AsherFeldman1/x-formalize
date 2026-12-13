# x-formalize

Machine-checked proofs, in Lean 4, about the code X published for its For You feed
([xai-org/x-algorithm](https://github.com/xai-org/x-algorithm), pinned at
[`0045f53`](UPSTREAM.md)).

X's README makes specific promises about how posts are filtered. This repository
turns those promises into theorems about the published code and proves them.
Every claim below is about the published code at the pin, not about what runs
in production.

## What is proved

| X says | Theorem | Where |
|---|---|---|
| Rules for posts from accounts you don't follow "can only drop … The same post is allowed to a follower." | `timelineHomeRecommendations_stricter`: with X's actual rule tables, and given the same request data, the rule engine's verdict for a recommended post is exactly its `TIMELINE_HOME` verdict (the level For You uses for posts from accounts you follow), or the post is withheld by one of the 25 drop rules that `TIMELINE_HOME_RECOMMENDATIONS` adds and `TIMELINE_HOME` does not have (NSFW, spam, impersonation, DMCA, …). `extracted_stricter` states the same about the Aeneas extraction of the Rust engine. | [`Visibility/Levels.lean`](XFormalize/Visibility/Levels.lean), general form in [`Recommendations.lean`](XFormalize/Visibility/Recommendations.lean), extracted in [`Claim.lean`](aeneas/lean/VfEngine/Claim.lean) |
| "Whether a post can be shown at all is decided separately, by visibility-filtering." | **Two readings; one holds.** `VfDecidesWhenAnswered` (a kept post that got a verdict was allowed by it) holds for every lookup result: `vf_decides_when_answered`. `VfDecides` (every kept post has a verdict allowing it) fails when the service is unreachable: `outage_breaks_vf_decides`, with a concrete outage in `outage_breaks_vf_decides_example`. Underneath: `failed_lookup_survives` (a post whose lookup errored is never removed by `VFFilter` or `AncillaryVFFilter`) and `outage_keeps_everything` (if every call fails, those filters remove nothing), while `unanswered_post_removed` shows a post the service *answers around* is dropped. | [`HomeMixer/VfStage.lean`](XFormalize/HomeMixer/VfStage.lean) |
| For You removes "posts matching the viewer's muted keywords." X's Muted words settings page: you won't "see posts with those words in your Home timeline." | **False: posts that quote a muted word get through.** Both filters are extracted by Aeneas, generic in X's unpublished text matcher. `HidesMuted` states the claim: a post that shows a muted word, in its text or the post it quotes, is dropped. Following satisfies it, `following_hides_muted`; For You does not, `for_you_breaks_hides_muted`, with a concrete matcher and post in `for_you_breaks_hides_muted_example`. Underneath: `quote_leaks_into_for_you` (a post quoting a muted post is kept by For You and dropped by Following), and `following_drops_more`. For You fetches the quoted text before filtering, and the app shows such posts. `reply_leaks_into_for_you` is the same for reply ancestors, but For You never fetches their text (`ancestor_texts` is filled only by `ConversationGapAncestorHydrator`, which only the Following pipeline runs), so there it is a statement about the filter alone. | [`Mute/Spec.lean`](aeneas/lean/Mute/Spec.lean) |
| "Candidates cannot attend to each other … the score for a post doesn't depend on which other posts are in the batch." | **True of the quickstart's inference kernels; not of the final score.** `fa3_isolation`, `v2_isolation`: the masks of both arms of the attention X's quickstart runs inference with (`pallas_ranker_attn_infer`: `history_candidate_mask` on H100, `ranker_attention_v2`'s segment mask elsewhere), transcribed from the Python, let a candidate read only the positions before the candidates and itself, so through any stack of layers that respects them a candidate's output depends on nothing else (`candidate_isolation`). `candidateSet_breaks_isolation`: the `candidate_set_attention` option (off by default) lets one candidate's score depend on another's. The final score is not batch-independent: see `more_reports_escape_the_label_window` under "Ranking". The repository's model configs select a third implementation, `cutedsl_ranker_varlen_attn` with candidate-only layers (Blackwell CuTe kernels over packed sequences), which is not transcribed. | [`Isolation/Kernels.lean`](XFormalize/Isolation/Kernels.lean), [`Isolation/`](XFormalize/Isolation/) |

**The "only drops" theorem holds of the Rust engine, not just a model of it.**
A hand-reduced copy of the engine's core (`PostPolicy::fold_post` with the
compiled rule fold, `Decision::step`, `finish` and `relied_on_by` under it;
every change from upstream marked `REWRITE`) is extracted to Lean by
[Aeneas](https://github.com/AeneasVerif/aeneas).
`fold_post_evaluates` ([`Post.lean`](aeneas/lean/VfEngine/Post.lean))
proves the extracted code never fails, given fewer than `usize::MAX` rules, and
computes exactly the model's `evaluateFast`, provided each rule's compiled
guard is sound (see "What is assumed"). `extracted_stricter`
([`Claim.lean`](aeneas/lean/VfEngine/Claim.lean)) composes the two. The
severity sort and condition evaluation are not extracted.
See "The Aeneas check" below.

**The rule-guard compiler is proved correct.** To skip work, `fold_from` does
not evaluate most rules: each rule's condition is compiled ahead of time
(`rules/rule_spec/compiled.rs`) into a guard, a mask of request facts and the
labels the rule needs, plus an `exact` flag that fires the rule without
evaluating it. Serving relies only on these guards; X checks them against the
plain evaluator with randomized tests (`proptest/policy_fold.rs`). The compiler
(`compile_cond`, `compile_leaf` with its table, `GuardAcc::and`/`or`,
`RuleGuard::compile`) is extracted by Aeneas, proved to compute a Lean model
([`Guard/Refines.lean`](aeneas/lean/Guard/Refines.lean)), and the model is
proved sound and exact for every condition
([`Visibility/Guard.lean`](XFormalize/Visibility/Guard.lean)).
`compiled_guard_sound`: the guard X compiles for any rule never skips the rule
when it holds. `compiled_guard_exact`: when an exact guard fires, the rule
holds. Both assume each leaf's row of the table matches how that leaf is
evaluated and how the request's fact bits are filled in (`Agrees`).

## Things the proofs surfaced

- **Muted words don't reach quotes in For You.** For You fetches
  the quoted post's text before filtering
  (`home-mixer/candidate_hydrators/quote_hydrator.rs:279`, run at
  `candidate_pipeline/phoenix_candidate_pipeline.rs:439`), but its muted-keyword
  filter matches only `candidate.tweet_text`
  (`filters/viewer_muted_keyword_filter.rs:45-52`). The Following tab's filter
  matches the post's text, the quoted text and the reply ancestors' text
  (`filters/following_viewer_muted_keyword_filter.rs:54-56`). Visibility
  filtering's own muted-keyword rule is only in the mention-notification level
  (`visibility-filtering/rules/levels.rs:268`), so nothing else on the server
  catches it. Checked on the app: with a word muted, a quote of a post containing it
  appears in For You. History: the two filters are separate copies. Following's has
  read quoted and ancestor text since the first snapshot (2026-08-19); For You began
  fetching quoted text in the 2026-09-08 snapshot, for `content_features.rs`, and its
  filter was not updated. For You never fetches reply-ancestor text
  (`ConversationGapAncestorHydrator` runs only in `reverse_chron_posts_pipeline.rs`).
- **A failed visibility check lets the post through.** When the RPC to
  visibility-filtering fails or times out, every post in that batch gets an
  error (`visibility-filtering-client/vf_client.rs:486-492`). The hydrator
  turns it into a hydration error
  (`home-mixer/candidate_hydrators/vf_candidate_hydrator.rs:119-120`), the
  pipeline drops hydration errors silently (`candidate-pipeline/hydrator.rs:60-65`),
  and `VFFilter` removes a post only when it *has* a drop action
  (`home-mixer/filters/vf_filter.rs:16`). The For You and Following feeds
  behave identically (`hydrateFollowing_eq_hydrate`).

  What still applies: blocks, mutes and the home-mixer filters that don't
  depend on visibility-filtering, including the soft-NSFW and out-of-network
  filters (`phoenix_candidate_pipeline.rs:479-484`). What is skipped:
  visibility-filtering's `TIMELINE_HOME` / `TIMELINE_HOME_RECOMMENDATIONS`
  verdict, with its spam, NSFW, legal-takedown and out-of-network drop rules.

  The fail-closed path exists, used only for partial answers (`chunk_results`,
  whose tests are named `…_fails_closed`), and the server itself turns its own
  failed lookups into drops (`Verdict::lookup_failed`, `models/verdict.rs:354`).
  Only the client's handling of a failed call fails open. The pattern is the
  pipeline framework's: query and candidate hydrators that fail are logged and
  skipped (`candidate-pipeline/candidate_pipeline.rs:265-268`, `hydrator.rs:61-65`),
  so any filter that removes posts only on positive evidence keeps them.

  Caveats. Retries live in the unpublished `xai_x_rpc` library. The service
  also defines a `TIMELINE_HOME_HYDRATION` level (`rules/levels.rs:383`),
  reachable only over the thrift `evaluate_tweets` RPC, which the client
  supports but home-mixer never calls. It carries takedown and author-state drops and may be a later
  check outside this repository. The claim is about the published code.

- **Errors on related posts are ignored too** (read from the code; `ancillary` is abstract in the model, so this is not proved). `should_drop_ancillary` drops a
  candidate when its quoted, retweeted or ancestor post must be dropped, but
  skips a related post whose lookup failed (`vf_candidate_hydrator.rs:148,
  156, 162-164`).
- **Partial evaluations are served like complete ones** (read from the code).
  Over `filter_tweets`, the RPC home-mixer uses, a partial evaluation (a
  must-have data source failed) yields its verdict exactly as a complete one
  does (`Evaluation::verdict`, `models/verdict.rs:388-394`;
  `treatment/rpc.rs:91`). The thrift `evaluate_tweets` path reports it as
  failed instead (`treatment/rpc.rs:257-259`).
- **Rules don't run in the order `levels.rs` lists them.** `Policy::gated`
  stably re-sorts every rule list by severity (`rules/engine.rs:66-70`). The
  model includes the sort, and the recommendations theorem is proved through
  it. In the timeline levels it only moves the blur rules after the drops.
- **The isolation guarantee is no longer unconditional in the code.** The
  `candidate_set_attention` option, first published in the Dec 3, 2026
  snapshot, lets candidates attend to each other. It is off by default, and the
  production configuration is not published.

## How the code is modeled

Two ways, and every theorem says which it is about.

- **Extracted by Aeneas.** Four Rust crates under [`aeneas/`](aeneas/) are
  copies of upstream code, with every change marked `REWRITE`:
  [`vf_engine`](aeneas/vf_engine/src/lib.rs) (the visibility rule engine's
  fold), [`guard`](aeneas/guard/src/lib.rs) (its rule-guard compiler),
  [`value_model`](aeneas/value_model/src/lib.rs) (the ranking step) and
  [`mute`](aeneas/mute/src/lib.rs) (home-mixer's muted-keyword filters).
  Charon and Aeneas translate each into Lean under [`aeneas/lean`](aeneas/lean/);
  each generated function is proved to never fail and to equal a plain Lean
  model, and the claims are proved about the model.
- **Transcribed by hand.** The visibility model
  ([`XFormalize/Visibility`](XFormalize/Visibility/)), the visibility stage of
  home-mixer ([`VfStage.lean`](XFormalize/HomeMixer/VfStage.lean)) and the
  attention masks ([`XFormalize/Isolation`](XFormalize/Isolation/), Python, so
  out of Aeneas's reach). Every definition cites `path:line` at the pin.

Data stays data: [`Tables.lean`](XFormalize/Visibility/Tables.lean) is generated
from `levels.rs` by [`scripts/gen_tables.py`](scripts/gen_tables.py), and CI
checks that regenerating it changes nothing. What a theorem does not depend on
stays abstract and is universally quantified: leaf predicates, drop reasons,
which data sources are must-have, X's unpublished text matcher.

## What is assumed

- **Transcription fidelity.** The Lean definitions are hand transcriptions,
  each citing its source. `fold_post` and everything it calls (`fold_from`,
  `Decision::step`, `finish`, `relied_on_by`, `action_kind.rs`,
  `LimitedEngagement::add`) are additionally checked against an Aeneas
  extraction. Not checked: condition evaluation, and the severity sort in
  `Policy::gated` (Aeneas has no model of `sort_by_key`; the model uses a
  stable merge sort, as `sort_by_key` is stable).
- **Sound guards** (Aeneas check only). `fold_from` skips rules using guards
  compiled from their conditions (`rules/rule_spec/compiled.rs`): a mask of
  request facts, required labels, and an `exact` flag that answers `True`
  without evaluating. The model evaluates every rule, as `fold_uncompiled`
  does. `GuardSound` ([`Fold.lean`](aeneas/lean/VfEngine/Fold.lean)) states
  what the guards must satisfy: when a rule's inputs loaded, a guard that skips
  it only skips a rule that is `False`, and an exact guard that accepts only
  answers for a rule that is `True`. `compiled_guard_sound` and
  `compiled_guard_exact` prove this of the guards X's compiler builds, given
  `Agrees`; the step from them to `GuardSound` (a rule's truth, when its inputs
  loaded, is its condition's two-valued value) is not yet stated in Lean.
- **Leaf table agrees** (guard theorems). `Agrees`: a leaf that holds sets
  its fact bits and labels, a set exact bit means the leaf holds, and an exact
  leaf whose bits and label are present holds. This relates `compile_leaf`'s
  table to `predicates.rs` and to `request_facts`/`candidate_facts`, which are
  not extracted; it was checked by reading them.
- **Muted-word filters** (Aeneas). The matcher (`xai_post_text`) is not
  published, so the extracted filters take it as a parameter: any total
  `ascii_prefilter_can_reject`, `may_match_ascii_text` and `matches`. The
  leak theorems assume only that the prefilter never rejects a text the
  matcher matches, which is what a prefilter is for. The filters are stated
  per candidate (the closure passed to `FilterResult::partition`);
  `ancestor_texts`, a `HashMap` upstream, is a `Vec` of its entries, since the
  filter only asks whether any value matches.
- **Pure context.** Leaf predicates and `action.complete` are functions of the
  request context. A rule shared by two levels sees the same data in both.
- **Scope of the "only drops" theorem.** It compares the two levels' rule
  engines on one request's data. In production the two levels are separate
  RPCs with separate data loading, so a transient failure in one can still
  make it laxer (see the fail-open finding). It covers the rule engine's
  verdict, not retweet merging, not-found or failed lookups, or the conversion
  of the verdict into the client's `Action`.
- **Drops complete to withholdings.** `RespectsKinds`: a drop rule always
  yields a withholding, as `ActionSpec::complete` does (`rule_spec.rs:467-469`).
- **Attention masks are exact** (isolation only). A masked key contributes
  nothing. In floating point, masked logits (`-1e30` or `-inf`) underflow to
  weight exactly 0. Over the reals the weight would only be tiny.
- **Candidates don't arrive pre-dropped** (fail-open theorems only). When a
  post reaches post-selection hydration, its visibility fields hold nothing the
  two filters would drop. They default to `None`, and only the two VF
  hydrators write them, except for posts re-served from the post cache, whose
  values come from a request that cached only posts that passed those filters
  or never reached them (`Candidate.undropped` in `VfStage.lean` cites the
  code).
- **Not modeled:** metrics, `debug_assert!`s, data loading itself, and the
  CuTe attention kernels (`phoenix/xrex/cutedsl/`).

## Visibility engine (Aeneas)

[`aeneas/vf_engine/src/lib.rs`](aeneas/vf_engine/src/lib.rs) is a copy of the
engine's core: `fold_post`, `fold_from` with its compiled guards, `finish`,
`Decision`, `step`, `relied_on_by`, and all of `action_kind.rs`. Function
bodies are copied verbatim except where marked `REWRITE` in the file. The
rewrites are Rust-to-Rust, so they can be checked against upstream by eye:

- `Truth::resolves_true`: a `matches!` written as a `match`.
- `LimitedEngagement::add`: `once(first).chain(rest).any(..)` written as a
  loop. Aeneas has no model of that iterator chain.
- `Defaults::admit`: a `&mut` to the bucket's slot written as an update in
  each arm.
- `step`'s admission of defaults moved into a helper function, unchanged.
  Aeneas can't merge its branches while `self` is mutably borrowed.
- `fold_from`'s loop iterates by index instead of over
  `hot_masks.iter().enumerate()`, and its value-producing branches are split
  into helpers (`skips`, `rule_truth`, `step_rule`, …), each a verbatim piece
  of the original, for the same reason. The guard checks (fact mask,
  `inputs_ok`, `suppressed_by`, `rejects_labels`, `exact`) are kept as
  upstream writes them.
- `Folded::step_gated` takes and returns the fold by value, and
  `discarded.as_mut().unwrap_or(&mut decision)` is written as a branch that
  steps a clone or the original.
- `#[derive(Default)]` and `#[derive(Clone)]` expanded by hand, and
  `finish`'s two `debug_assert!`s dropped.
- `fold_post` takes each context's failed hydrators and request facts instead
  of building contexts, since each rule's truth is an input.

Payload types (drop reasons, notices, …) become `u32` stand-ins that keep
their variants, so `Withholding::kind` and `Notice::kind` are copied as is.
Rule names become an opaque `Name`, and `MUST_HAVE` an arbitrary mask (the
model leaves `has_must_have` abstract). The model treats them as abstract, and
the engine only moves them. Each rule's truth, `action.complete(context)` and
its guard's `rejects_labels(author, post)` are inputs to the fold rather than
computed inside it; upstream computes them lazily, which gives the same result
because all three are pure (see "Pure context" above). Experiments are a list
of the ones that apply plus an exposure log, standing in for `ExperimentSet`.

The refinement theorems assume the engagement reasons and the exposure log stay
shorter than `usize::MAX`, because `Vec::push` fails past that in Rust too.
For `fold_post` this means fewer than `usize::MAX` rules in all and no
exposures recorded before the call.

## Ranking (Aeneas)

[`aeneas/value_model`](aeneas/value_model/src/lib.rs) is all of
`xai-value-model/scoring.rs` except `set_user_video_continuation`, at the
pin: the per-post score (`weighted_terms`, `fuse_heads`,
`offset_score`, class factors, exploration bonus) and the batch step that
applies the new-author lift, author diversity and the out-of-network discount
(`compute_value_scores`). Aeneas has no model of floating point, so `f64` is a
type parameter `R: Real` with `f64`'s operators and the `f64` methods the code
calls. Otherwise bodies are verbatim except where marked `REWRITE`: iterator
chains become index loops, and the two `sort_by` calls become one stable
insertion sort, which agrees with them because both are stable. (The sort
shifts instead of calling `Vec::insert`: Aeneas's model of `insert` rejects
inserting at the end, which Rust allows.)

The crate also models what happens around the scorer on a fresh For You
request (`score_fresh_request`): home-mixer scores every post locally, fetches
safety labels for only the top 200 by that score, and vm-ranker drops the
reply, share or click predictions of a post labeled PROMOTES_REPLIES,
PROMOTES_SHARES or PROMOTES_CLICKS before scoring. `top_by_weighted` and
`exclude_ineligible_heads` are copied from home-mixer and vm-ranker; the
composition is a model, whose assumptions are listed in its doc comment.

It is extracted to [`aeneas/lean/ValueModel`](aeneas/lean/ValueModel/);
`FunsExternal.lean` defines by hand the six std functions Aeneas leaves
opaque (`Option::map_or`, `Option::filter`, `Option`'s `==` and `?`,
`bool`'s `!=`).

[`tests/differential.rs`](aeneas/value_model/tests/differential.rs) compiles the
unmodified upstream files next to the generic copy at `R = f64` and checks
they agree bit for bit: every per-post function on 200,000 random inputs
(signed zeros, infinities and NaN included), the batch functions on 40,000
random feeds, and the fresh-request flow, assembled from the upstream pieces,
on 20,000 random requests. NaNs match any NaN, and feeds with NaN scores are
skipped for the sorts: Rust leaves a NaN's sign unspecified (RFC 3514), so
upstream's own sort order is then unspecified. CI runs it.

Proved on the extracted code:

- [`Laws.lean`](aeneas/lean/ValueModel/Laws.lean) states what the number type
  must satisfy: a total preorder that arithmetic never reverses. Real numbers
  satisfy it, and so does `f64` on runs with no NaN.
  `offset_score_mono`: the squash of negative scores into `[0, 0.001)` keeps
  order.
- [`Negative.lean`](aeneas/lean/ValueModel/Negative.lean),
  `compute_weighted_score_anti`: raising any of the five negative-feedback
  predictions (not interested, block, mute, report, not dwelled) never raises
  a post's weighted score, when their weights are `≤ 0`, as the defaults are.
- [`LabelWindow.lean`](aeneas/lean/ValueModel/LabelWindow.lean),
  `more_reports_escape_the_label_window`: across the whole fresh-request flow
  that guarantee fails. On a 301-post feed with the default weights, raising
  one engagement-bait post's report prediction from 1.0% to 1.2% pushes it out
  of the top 200, so its label is never fetched: its final score goes from
  0.00089 to 1.693 and its rank from 301st to 201st. Checked with
  `native_decide` at `R = Float` (which trusts Lean's compiler); the bits match
  what the differential test prints for X's unmodified code.
- [`Batch.lean`](aeneas/lean/ValueModel/Batch.lean),
  `compute_value_scores_spec`: the whole batch step equals a plain list
  function, `valueScores`, on the default path (multipliers applied after the
  offset, no class factors). Every loop is proved: the insertion sort, the
  per-author counts, the cold-start lift, both multipliers and the final
  product. The per-post `fuse_heads` and `add_exploration_bonus` enter as
  functions `F` and `B`.
- [`Sorted.lean`](aeneas/lean/ValueModel/Sorted.lean): the insertion sort
  lists posts best first, under both comparisons it is used with.
- [`Creators.lean`](aeneas/lean/ValueModel/Creators.lean), read off
  `valueScores`:
  - `valueScores_getD`: final score = adjusted × diversity × oon.
  - `oonFactor_eq`: out-of-network posts take the out-of-network weight (0.75
    by default). In-network replies and reposts take it too when
    `oon_rescore_in_network_replies_retweets` is on (the default). In-network
    originals keep 1.
  - `keeps_floor`: however many of an author's posts rank above it, a post
    keeps at least `author_diversity_floor` (0.25) of its score.
  - `never_passes_first`: two posts by the same author with the same network
    status keep their order. The lower one never ends above the higher one.
    This assumes `decay^k` falls as `k` grows (`PowAnti`), which holds exactly
    for the default decay of 0.5.
  - `cold_start_bounded`: the cold-start lift changes one post. It raises
    that post to at most the score at its requested rank, and every post
    ranked above that rank scores at least as much.
- [`Window.lean`](aeneas/lean/ValueModel/Window.lean), the label window
  itself: how far an escaped post can climb.
  - `score_fresh_request_spec`: the whole fresh request (local scores, the
    top-`limit` window, the label step and the batch step) equals list
    functions.
  - `score_fresh_request_escape`: a post that misses the window ends with a
    score (before the batch step) at most that of every post in the window
    without a label. So escaping only lets a post pass labeled posts.
    `escaped_rank` counts it: if `m` posts in the window were labeled, at
    least `200 - m` posts still score at least as high.
  - `score_fresh_request_escape_final`: the same for the final score, for
    window posts that the batch step treats like the escaped post: no
    cold-start lifts, no exploration bonus, the same network treatment, and an
    author with no other post in the request. The LabelWindow.lean feed meets
    all of these, and its bait post lands exactly at this bound: 201st,
    below all 200 unlabeled window posts.
  - `fuse_heads_total`: `fuse_heads` returns a score for every post with the
    default weights, so the hypothesis the theorems above take holds.

## Checking it yourself

Needs [elan](https://github.com/leanprover/elan). The main project has no
Mathlib; `aeneas/lean` is a separate Lake project that does.

```sh
lake build                          # the hand-transcribed models and their theorems
scripts/check-axioms.sh
(cd aeneas/lean && lake exe cache get && lake build)   # the Aeneas refinements
scripts/check-axioms.sh aeneas
scripts/fetch-upstream.sh           # clone x-algorithm at the pin into vendor/
python3 scripts/gen_tables.py       # regenerate Tables.lean; `git diff` should be empty
(cd aeneas/value_model && cargo test --release --features f64)   # differential test
scripts/extract.sh                  # regenerate the extractions; `git diff` should be empty
```

CI runs all of this except the extraction, which needs Charon and Aeneas
`nightly-2026.12.08-0a8562f` and Rust `nightly-2026-11-25`. Every theorem uses
only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and
there is no `sorry`; `scripts/check-axioms.sh` fails otherwise.

## Layout

```
XFormalize/                 hand transcriptions (main Lake project, no Mathlib)
  Visibility/
    Truth.lean              three-valued logic, condition evaluation
    Engine.lean             Decision::step, the rule fold, finish, the severity sort
    Claims.lean             evaluation accessors, the extension relation
    Recommendations.lean    recommendationsStricter (any levels related by inserted drops)
    Spec.lean               named rules, executable extension check, soundness
    Tables.lean             generated: every PostRules level in levels.rs
    Levels.lean             the claim for TIMELINE_HOME / TIMELINE_HOME_RECOMMENDATIONS
    Guard.lean              the guard compiler's model: compile_sound, compile_exact
  HomeMixer/VfStage.lean    what happens to a post when the visibility check fails
  Isolation/
    Attention.lean          noninterference for masked attention stacks
    CandidateSet.lean       counterexample for candidate_set_attention
    Kernels.lean            the quickstart's attention masks: fa3_isolation, v2_isolation
aeneas/                     Rust copies for Aeneas, one crate each
  vf_engine/                the rule engine's fold_post and everything under it
  guard/                    the rule-guard compiler (compiled.rs)
  value_model/              xai-value-model's scoring, plus the fresh-request flow
    tests/differential.rs   the copy against X's unmodified files, bit for bit
  mute/                     For You's and Following's muted-keyword filters
aeneas/lean/                generated Lean and proofs (separate Lake project, Mathlib)
  VfEngine/                 VfEngine.lean generated; Refines, Fold, Post: refinement;
                            Claim.lean: extracted_stricter
  Guard/                    Funs, Types generated; Refines.lean: compiled_guard_sound, _exact
  ValueModel/               Funs, Types generated; Laws, Negative, LabelWindow, Batch,
                            Sorted, Creators, Window: the ranking theorems
  Mute/                     Funs, Types generated; Spec.lean: the leak theorems
scripts/                    upstream fetch, table generator, extraction, axiom check
```

## Next

- State `GuardSound` from `compiled_guard_sound`/`_exact`, and extract
  `request_facts`/`candidate_facts` to check `Agrees`.
- Extend the Aeneas check to condition evaluation.
- Check mechanically that the bodies not marked `REWRITE` match upstream.
- Transcribe the CuTe attention path the model configs select
  (`cutedsl_ranker_varlen_attn`: the packed block-sparse layout in
  `ranker_attention_varlen_fa4.py`, its diagonal mask in `ranker_fa4/mask.py`,
  and the candidate-only kernel). Read so far, it isolates candidates, and
  viewers packed into one sequence from each other.

Upstream moves almost daily. Results hold at the pinned commit. Moving the pin
means re-checking every cited range and regenerating the tables.

## License

Apache-2.0 ([`LICENSE`](LICENSE)). Parts are derived from
[xai-org/x-algorithm](https://github.com/xai-org/x-algorithm) at `0045f53`,
also Apache-2.0: the Rust in `aeneas/*/src` is copied from it with changes
marked `REWRITE`, the Lean generated from that Rust by Aeneas, and
[`Tables.lean`](XFormalize/Visibility/Tables.lean), generated from its
`levels.rs`. Each copied file names its upstream sources in its header.
