# x-formalize

Machine-checked proofs, in Lean 4, about the code X published for its For You feed
([xai-org/x-algorithm](https://github.com/xai-org/x-algorithm), pinned at
[`c0101e4`](UPSTREAM.md)).

X's README makes specific promises about how posts are filtered. This repository
turns those promises into theorems about the published code and proves them.

## What is proved

| X says | Theorem | Where |
|---|---|---|
| The "why was this hidden" explanation reflects the real decision. X checks this with randomized tests (`proptest/why_differential.rs`). | `why_agrees`: for every rule list, context and experiment assignment, the tracing evaluation behind the explanation returns exactly the evaluation serving uses, with the same verdict, the same fail-open report and the same completeness. | [`Visibility/Why.lean`](XFormalize/Visibility/Why.lean) |
| Rules for posts from accounts you don't follow "can only drop … The same post is allowed to a follower." | `timelineHomeRecommendations_stricter`: with X's actual rule tables, a recommended post gets exactly the verdict it would get in your follow feed, or is withheld by a drop rule. | [`Visibility/Levels.lean`](XFormalize/Visibility/Levels.lean), general form in [`Recommendations.lean`](XFormalize/Visibility/Recommendations.lean) |
| (Not stated by X. The code fails open: a post can be shown even when data it needed failed to load.) | `failOpenReported`: when a post is shown, the reported fail-open defaults are exactly the data sources whose failure some rule papered over. Every fallback is reported. | [`Visibility/FailOpen.lean`](XFormalize/Visibility/FailOpen.lean) |
| "Whether a post can be shown at all is decided separately, by visibility-filtering." | **Not when the check itself fails.** `failed_lookup_survives`: a post whose visibility lookup returned an error is never removed by the feed's visibility filters. `outage_keeps_everything`: if every call to visibility-filtering fails (service down, deadline passed), the visibility stage removes nothing. By contrast, `unanswered_post_removed`: a post the service *answers around* is marked `NotEvaluated` and dropped. | [`HomeMixer/VfStage.lean`](XFormalize/HomeMixer/VfStage.lean) |
| "Candidates cannot attend to each other … the score for a post doesn't depend on which other posts are in the batch." | `candidate_isolation`: any stack of layers whose masks allow at most "history, plus yourself" isolates each candidate. `candidateSet_breaks_isolation`: the mask of the `candidate_set_attention` option added on Dec 3, 2026 (off by default) does not. | [`Isolation/`](XFormalize/Isolation/) |

The isolation result covers the mask logic, not yet the production GPU kernels.
See "What is assumed".

**The engine the "only drops" theorem is about is checked against the Rust
itself.** `PostPolicy::fold_post` as serving runs it (user rules, then post
rules, then `finish`), with the rule fold, `Decision::step` and
`relied_on_by` under it, is extracted from Rust to Lean by
[Aeneas](https://github.com/AeneasVerif/aeneas).
`fold_post_fast_evaluates` ([`Post.lean`](aeneas/lean/VfEngine/Post.lean))
proves the extracted code never fails and computes exactly the model's
`evaluateFast`. The severity sort and condition evaluation are not extracted.
See "The Aeneas check" below.

## Things the proofs surfaced

- **A failed visibility check lets the post through.** Per the published code,
  when the RPC to visibility-filtering fails or times out, every post in that
  batch gets an error (`visibility-filtering-client/vf_client.rs:486-492`).
  The hydrator turns it into a hydration error
  (`home-mixer/candidate_hydrators/vf_candidate_hydrator.rs:119-120`), the
  pipeline drops hydration errors silently (`candidate-pipeline/hydrator.rs:60-65`),
  and `VFFilter` removes a post only when it *has* a drop action
  (`home-mixer/filters/vf_filter.rs:16`). Blocks, mutes and other earlier
  filters still apply; NSFW, spam, legal-takedown and out-of-network rules do
  not. The For You and Following feeds behave identically
  (`hydrateFollowing_eq_hydrate`). The fail-closed path exists, used only for
  partial answers (`chunk_results`, whose tests are named `…_fails_closed`).
  Caveat: retries live in the unpublished `xai_x_rpc` library, and production
  may have safeguards outside this repository. The claim is about the published
  code.

- **The engine fails open, and reports it.** A partial evaluation (a
  must-have data source failed) yields its verdict exactly as a complete one
  does (`Evaluation::verdict`, `visibility-filtering/models/verdict.rs:385-398`).
  What the code guarantees is reporting, which `failOpenReported` proves.
- **Rules don't run in the order `levels.rs` lists them.** `Policy::gated`
  stably re-sorts every rule list by severity (`rules/engine.rs:64`). The
  model includes the sort, and the recommendations theorem is proved through
  it. In the timeline levels it only moves the blur rules after the drops.
- **The isolation guarantee is no longer unconditional in the code.** The
  `candidate_set_attention` option lets candidates attend to each other. It is
  off by default, and the production configuration is not published.

## How the code is modeled

The Rust is transcribed function by function into plain Lean definitions
(a *shallow embedding*). Every definition cites `path:line` at the pinned
commit. Two kinds of code are not transcribed:

- **Data.** Rule conditions and rule tables are data in the Rust, so they are
  data in Lean. [`Tables.lean`](XFormalize/Visibility/Tables.lean) is generated
  from `levels.rs` by [`scripts/gen_tables.py`](scripts/gen_tables.py).
- **What a theorem does not depend on stays abstract.** Theorems quantify over
  it. Leaf predicates (whether a post has a label, whether the viewer blocks
  the author, …), payloads such as drop reasons, and which data sources are
  must-have are all universally quantified. The theorems hold whatever they
  are.

Both evaluation modes of the rule engine, serving (`NoTrace`) and tracing (the
"why" tool), are transcribed separately, so `why_agrees` compares two
transcriptions rather than one definition with itself.

## What is assumed

- **Transcription fidelity.** The Lean definitions are hand transcriptions,
  each citing its source. `fold_post` under `NoTrace` and everything it calls
  (`fold_from`, `Decision::step`, `finish`, `relied_on_by`, `action_kind.rs`,
  `LimitedEngagement::add`) are additionally checked against an Aeneas
  extraction. Not checked: condition evaluation, the tracing fold behind the
  "why" tool, and the severity sort in `Policy::gated` (Aeneas has no model of
  `sort_by_key`; the model uses a stable merge sort, as `sort_by_key` is
  stable).
- **Pure context.** Leaf predicates and `action.complete` are functions of the
  request context. A rule shared by two levels sees the same data in both.
- **Drops complete to withholdings.** `RespectsKinds`: a drop rule always
  yields a withholding, as `ActionSpec::complete` does (`rule_spec.rs:463`).
- **Attention masks are exact** (isolation only). A masked key contributes
  nothing. In floating point, masked logits (`-1e30` or `-inf`) underflow to
  weight exactly 0. Over the reals the weight would only be tiny.
- **Fresh candidates** (fail-open theorems only). A post's visibility fields
  are empty when it reaches post-selection hydration: they default to `None`,
  and only the two VF hydrators write them.
- **Not modeled:** metrics, `debug_assert!`s, hydration itself, and the
  production attention kernels (`phoenix/xrex/cutedsl/`).

## The Aeneas check

[`aeneas/engine/src/lib.rs`](aeneas/engine/src/lib.rs) is a copy of the
engine's core: `fold_post`, `fold_from`, `finish`, `Decision`, `step`,
`relied_on_by`, and all of `action_kind.rs`. Function bodies are copied
verbatim except where marked `REWRITE` in the file. The rewrites are
Rust-to-Rust, so they can be checked against upstream by eye:

- `Truth::resolves_true`: a `matches!` written as a `match`.
- `LimitedEngagement::add`: `once(first).chain(rest).any(..)` written as a
  loop. Aeneas has no model of that iterator chain.
- `step`'s first `match` moved into a helper function, unchanged. Aeneas can't
  merge its branches while `self` is mutably borrowed.
- `fold_from`'s loop body split into helpers (`advance`, `settle`, …), each a
  verbatim piece of the original, for the same reason. The loop iterates by
  index instead of with `for`.
- `discarded.as_mut().unwrap_or(&mut decision)` written as a branch that steps
  a clone or the original.
- `relied_on_by`'s `for bucket in [..]` iterated by index, comparing
  discriminants as the derived `PartialOrd` does.
- `#[derive(Default)]` on `Decision` and `Folded` expanded by hand, and
  `finish`'s two `debug_assert!`s dropped.
- `fold_post` takes the two rule lists and `post_ctx.failed()` instead of
  building contexts, since each rule's truth is an input.

Payload types (drop reasons, notices, …) become `u32` stand-ins that keep
their variants, so `Withholding::kind` and `Notice::kind` are copied as is.
Rule names become an opaque `Name`, and `MUST_HAVE` an arbitrary mask (the
model leaves `has_must_have` abstract). The model treats them as abstract, and the engine only moves
them. Each rule's truth and `action.complete(context)` are inputs to the fold
rather than computed inside it; upstream computes them lazily, which gives the
same result because both are pure (see "Pure context" above). Experiments are a
list of the ones that apply plus an exposure log, standing in for
`ExperimentSet`.

The refinement theorems assume the engagement reasons and the exposure log stay
shorter than `usize::MAX`, because `Vec::push` fails past that in Rust too.
For `fold_post` this means fewer than `usize::MAX` rules in all and no
exposures recorded before the call.

```sh
scripts/extract.sh                  # Rust -> LLBC (Charon) -> Lean (Aeneas)
cd aeneas/lean && lake build        # checks the refinements; pulls Mathlib (~7 GB)
```

`aeneas/lean` is a separate Lake project, so the main build stays free of
Mathlib. It needs Aeneas `nightly-2026.12.08-0a8562f` and Rust
`nightly-2026-11-25` only to regenerate the extraction, not to check it.

## Checking it yourself

Needs [elan](https://github.com/leanprover/elan). No Mathlib.

```sh
lake build                      # checks every proof
scripts/fetch-upstream.sh       # clone x-algorithm at the pin into vendor/
python3 scripts/gen_tables.py   # regenerate Tables.lean; `git diff` should be empty
```

To see what a theorem rests on, run `#print axioms <name>` after
`import XFormalize`. Every theorem here uses only Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`.

## Layout

```
XFormalize/Visibility/
  Truth.lean            three-valued logic, condition evaluation (both modes)
  Engine.lean           Decision::step, both rule folds, finish, the severity sort
  Why.lean              why_agrees
  Claims.lean           statements of the remaining claims
  FailOpen.lean         failOpenReported
  Recommendations.lean  recommendationsStricter (any levels related by inserted drops)
  Spec.lean             named rules, executable extension check, soundness
  Tables.lean           generated: every PostRules level in levels.rs
  Levels.lean           the claim for TIMELINE_HOME / TIMELINE_HOME_RECOMMENDATIONS
XFormalize/HomeMixer/
  VfStage.lean          what happens to a post when the visibility check fails
XFormalize/Isolation/
  Attention.lean        noninterference for masked attention stacks
  CandidateSet.lean     counterexample for candidate_set_attention
aeneas/engine/          Rust: the engine core, cut down for Aeneas
aeneas/lean/VfEngine/
  VfEngine.lean         generated by Aeneas from aeneas/engine
  Refines.lean          step_refines: generated step = hand-written step
  Fold.lean             fold_fast_refines: generated serving fold = foldFast
  Post.lean             fold_post_fast_evaluates: generated fold_post = evaluateFast
scripts/                upstream fetch, table generator, extraction, rule-action lister
```

## Next

- Extend the Aeneas check to condition evaluation and the tracing fold, which
  `why_agrees` rests on.
- Transcribe the production attention kernels' mask logic, to make the
  isolation result unconditional.

Upstream moves almost daily. Results hold at the pinned commit. Moving the pin
means re-checking every cited range and regenerating the tables.
