//! xai-org/x-algorithm's per-post value-model score, at 0045f53, made generic
//! over the number type so Aeneas can extract it. Sources:
//!   xai-value-model/phoenix_scores.rs  (PhoenixScores)
//!   xai-value-model/inputs.rs          (CandidateScoringInputs, ClassFactors, QueryScoringContext)
//!   xai-value-model/weights.rs:1-142   (ValueModelWeights and its sums)
//!   xai-value-model/scoring.rs:8-499 (all but `set_user_video_continuation`)
//!   and the fresh-request flow around it (see the end of the file)
//!
//! Aeneas has no model of floating point, so every `f64` is a type parameter
//! `R: Real` (REWRITE, everywhere): `R` has `f64`'s operators, and the `f64`
//! methods the code calls (`max`, `clamp`, `is_finite`, `powf`) are trait
//! methods of the same name. Literals are trait constants named after their
//! value (`R::zero()` for `0.0`, ...). `impl Real for f64` (below, behind the
//! `f64` feature so Charon never sees it) delegates each one to `f64`, and
//! `tests/differential.rs` checks the generic code at `f64` against the unmodified upstream
//! files, bit for bit.
//!
//! Otherwise, function bodies are copied verbatim except where marked REWRITE.
//! A few functions private upstream are `pub` here so the differential test
//! can call them.
#![allow(dead_code)]

use core::ops::{Add, Div, Mul, Neg, Sub};

/// REWRITE: stands in for `f64`.
pub trait Real:
    Copy
    + PartialEq
    + PartialOrd
    + Add<Output = Self>
    + Sub<Output = Self>
    + Mul<Output = Self>
    + Div<Output = Self>
    + Neg<Output = Self>
{
    /// `0.0`
    fn zero() -> Self;
    /// `1.0`
    fn one() -> Self;
    /// `NEGATIVE_SCORES_OFFSET` (weights.rs:4): `0.001`
    fn negative_scores_offset() -> Self;
    /// `MIN_NOT_DWELLED_POWER_OFFSET` (weights.rs:5): `1e-2`
    fn min_not_dwelled_power_offset() -> Self;
    /// `MIN_SKIP_BASE` (scoring.rs:4): `1e-6`
    fn min_skip_base() -> Self;
    fn max(self, other: Self) -> Self;
    fn clamp(self, min: Self, max: Self) -> Self;
    fn is_finite(self) -> bool;
    fn powf(self, n: Self) -> Self;
    /// REWRITE: `f64::from(k)` for `k: u32`.
    fn from_u32(k: u32) -> Self;
    /// REWRITE: `self.total_cmp(&other) == Ordering::Less`.
    fn total_lt(self, other: Self) -> bool;
}

#[cfg(feature = "f64")]
impl Real for f64 {
    fn zero() -> Self {
        0.0
    }
    fn one() -> Self {
        1.0
    }
    fn negative_scores_offset() -> Self {
        0.001
    }
    fn min_not_dwelled_power_offset() -> Self {
        1e-2
    }
    fn min_skip_base() -> Self {
        1e-6
    }
    fn max(self, other: Self) -> Self {
        f64::max(self, other)
    }
    fn clamp(self, min: Self, max: Self) -> Self {
        f64::clamp(self, min, max)
    }
    fn is_finite(self) -> bool {
        f64::is_finite(self)
    }
    fn powf(self, n: Self) -> Self {
        f64::powf(self, n)
    }
    fn from_u32(k: u32) -> Self {
        f64::from(k)
    }
    fn total_lt(self, other: Self) -> bool {
        self.total_cmp(&other) == core::cmp::Ordering::Less
    }
}

// ---- phoenix_scores.rs -----------------------------------------------------

pub struct PhoenixScores<R> {
    pub favorite_score: Option<R>,
    pub reply_score: Option<R>,
    pub retweet_score: Option<R>,
    pub photo_expand_score: Option<R>,
    pub video_open_score: Option<R>,
    pub click_score: Option<R>,
    pub open_link_score: Option<R>,
    pub profile_click_score: Option<R>,
    pub vqv_score: Option<R>,
    pub share_score: Option<R>,
    pub share_via_dm_score: Option<R>,
    pub share_via_copy_link_score: Option<R>,
    pub dwell_score: Option<R>,
    pub quote_score: Option<R>,
    pub quoted_click_score: Option<R>,
    pub quoted_vqv_score: Option<R>,
    pub follow_author_score: Option<R>,
    pub not_interested_score: Option<R>,
    pub block_author_score: Option<R>,
    pub mute_author_score: Option<R>,
    pub report_score: Option<R>,
    pub not_dwelled_score: Option<R>,
    pub post_unexplored_score: Option<R>,
    pub post_video_score: Option<R>,
    pub grok_analyze_score: Option<R>,
    pub completion_score: Option<R>,
    pub dwell_time: Option<R>,
    pub click_dwell_time: Option<R>,
    pub home_video_continuation_secs: Option<R>,
    pub home_profile_visit_secs: Option<R>,
}

// ---- inputs.rs -------------------------------------------------------------

pub struct CandidateScoringInputs<R> {
    pub phoenix_scores: PhoenixScores<R>,
    pub author_id: u64,
    pub in_network: Option<bool>,
    pub is_reply: bool,
    pub is_retweet: bool,
    pub is_mutual_follow_author: bool,
    pub vqv_eligible: bool,
    pub quoted_vqv_eligible: bool,
    pub min_video_duration_ms: Option<i32>,
    pub cold_start_lift_to_rank: Option<u32>,
    pub weighted_score: Option<R>,
    pub author_exploration_bonus: R,
    pub user_video_continuation_secs: Option<R>,
}

impl<R: Real> CandidateScoringInputs<R> {
    pub fn bidirectional_boost_eligible(&self) -> bool {
        !self.is_reply && !self.is_retweet && self.is_mutual_follow_author
    }
}

#[derive(Clone, Copy)]
pub struct ClassFactors<R> {
    pub engagement: R,
    pub dwell_time: R,
}

pub struct QueryScoringContext<R> {
    pub effective_oon_weight: R,
    pub oon_factors: Option<ClassFactors<R>>,
    pub in_network_factors: Option<ClassFactors<R>>,
}

// ---- weights.rs ------------------------------------------------------------

pub struct ValueModelWeights<R> {
    pub favorite: R,
    pub reply: R,
    pub retweet: R,
    pub photo_expand: R,
    pub video_open: R,
    pub click: R,
    pub open_link: R,
    pub profile_click: R,
    pub vqv: R,
    pub share: R,
    pub share_via_dm: R,
    pub share_via_copy_link: R,
    pub dwell: R,
    pub quote: R,
    pub quoted_click: R,
    pub quoted_vqv: R,
    pub follow_author: R,
    pub post_unexplored: R,
    pub post_unexplored_include_out_of_network: bool,
    pub post_video: R,
    pub grok_analyze: R,
    pub completion: R,
    pub completion_min_video_duration_ms: i32,
    pub not_interested: R,
    pub block_author: R,
    pub mute_author: R,
    pub report: R,
    pub not_dwelled: R,
    pub cont_dwell_time: R,
    pub cont_click_dwell_time: R,
    pub video_continuation: R,
    pub user_video_continuation: R,
    pub profile_visit_secs: R,
    pub min_video_duration_ms: i32,
    pub enable_quoted_vqv_duration_check: bool,
    pub bidirectional_follow_reply_weight_boost: R,
    pub bidirectional_follow_dwell_weight_boost: R,
    pub enable_author_diversity: bool,
    pub author_diversity_decay: R,
    pub author_diversity_floor: R,
    pub oon_rescore_in_network_replies_retweets: bool,
    pub multiplier_pre_offset: bool,
    pub multiplicative: bool,
    pub not_dwelled_power_exponent: R,
    pub not_dwelled_power_offset: R,
    pub engage_bias: R,
}

impl<R: Real> ValueModelWeights<R> {
    fn positive_sum(&self) -> R {
        self.favorite
            + self.reply
            + self.retweet
            + self.photo_expand
            + self.video_open
            + self.click
            + self.open_link
            + self.profile_click
            + self.vqv
            + self.share
            + self.share_via_dm
            + self.share_via_copy_link
            + self.dwell
            + self.quote
            + self.quoted_click
            + self.quoted_vqv
            + self.follow_author
            + self.post_unexplored
            + self.post_video
            + self.grok_analyze
    }

    pub fn negative_sum(&self) -> R {
        -(self.not_interested
            + self.block_author
            + self.mute_author
            + self.report
            + self.not_dwelled)
    }

    pub fn total_sum(&self) -> R {
        self.positive_sum() + self.negative_sum()
    }

    pub fn multiplicative_negative_sum(&self) -> R {
        -(self.not_interested + self.block_author + self.mute_author + self.report)
    }

    pub fn multiplicative_total_sum(&self) -> R {
        self.positive_sum() + self.engage_bias + self.multiplicative_negative_sum()
    }

    pub fn offset_negative_sum(&self) -> R {
        if self.multiplicative {
            self.multiplicative_negative_sum()
        } else {
            self.negative_sum()
        }
    }

    pub fn offset_total_sum(&self) -> R {
        if self.multiplicative {
            self.multiplicative_total_sum()
        } else {
            self.total_sum()
        }
    }

    pub fn reply_weight_for(&self, candidate: &CandidateScoringInputs<R>) -> R {
        if self.bidirectional_follow_reply_weight_boost != R::zero()
            && candidate.bidirectional_boost_eligible()
        {
            return self.reply + self.bidirectional_follow_reply_weight_boost;
        }
        self.reply
    }

    pub fn dwell_weight_for(&self, candidate: &CandidateScoringInputs<R>) -> R {
        if self.bidirectional_follow_dwell_weight_boost != R::zero()
            && candidate.bidirectional_boost_eligible()
        {
            return self.dwell + self.bidirectional_follow_dwell_weight_boost;
        }
        self.dwell
    }
}

// ---- scoring.rs ------------------------------------------------------------

pub struct ValueScores<R> {
    pub weighted: Vec<R>,
    pub scores: Vec<R>,
}

#[derive(Clone, Copy)]
pub struct PostFusionMultiplier<R> {
    pub author_diversity: R,
    pub oon: R,
}

impl<R: Real> PostFusionMultiplier<R> {
    pub fn combined(&self) -> R {
        self.author_diversity * self.oon
    }

    pub fn apply(&self, score: R) -> R {
        score * self.author_diversity * self.oon
    }
}

fn apply<R: Real>(score: Option<R>, weight: R) -> R {
    score.unwrap_or(R::zero()) * weight
}

fn product<R: Real>(probability: Option<R>, conditional_value: Option<R>) -> Option<R> {
    Some(probability? * conditional_value?)
}

pub fn fuse_heads<R: Real>(
    weights: &ValueModelWeights<R>,
    candidate: &CandidateScoringInputs<R>,
) -> R {
    if weights.multiplicative {
        multiplicative_score(weights, candidate)
    } else {
        offset_score(compute_weighted_score(weights, candidate), weights)
    }
}

fn skip_score<R: Real>(weights: &ValueModelWeights<R>, candidate: &CandidateScoringInputs<R>) -> R {
    let Some(p) = candidate.phoenix_scores.not_dwelled_score else {
        return R::one();
    };
    if !p.is_finite() || weights.not_dwelled_power_exponent == R::zero() {
        return R::one();
    }
    (p + weights
        .not_dwelled_power_offset
        .max(R::min_not_dwelled_power_offset()))
    .max(R::min_skip_base())
    .powf(weights.not_dwelled_power_exponent)
}

/// REWRITE: `weighted_terms(..).iter().filter(|(name, _)| *name != "dwell_time"
/// && *name != "not_dwelled").map(|(_, t)| *t).sum()`, unrolled: the terms in
/// order, skipping `dwell_time` (16) and `not_dwelled` (26). `f64`'s `Sum`
/// folds from `-0.0`.
fn engage_sum<R: Real>(weights: &ValueModelWeights<R>, candidate: &CandidateScoringInputs<R>) -> R {
    let [(_, t0), (_, t1), (_, t2), (_, t3), (_, t4), (_, t5), (_, t6), (_, t7), (_, t8), (_, t9), (_, t10), (_, t11), (_, t12), (_, t13), (_, t14), (_, t15), (_, _), (_, t17), (_, t18), (_, t19), (_, t20), (_, t21), (_, t22), (_, t23), (_, t24), (_, t25), (_, _), (_, t27), (_, t28), (_, t29)] =
        weighted_terms(weights, candidate);
    -R::zero()
        + t0
        + t1
        + t2
        + t3
        + t4
        + t5
        + t6
        + t7
        + t8
        + t9
        + t10
        + t11
        + t12
        + t13
        + t14
        + t15
        + t17
        + t18
        + t19
        + t20
        + t21
        + t22
        + t23
        + t24
        + t25
        + t27
        + t28
        + t29
}

fn time_factor<R: Real>(weights: &ValueModelWeights<R>, candidate: &CandidateScoringInputs<R>) -> R {
    R::one() + apply(candidate.phoenix_scores.dwell_time, weights.cont_dwell_time).max(R::zero())
}

fn multiplicative_score<R: Real>(
    weights: &ValueModelWeights<R>,
    candidate: &CandidateScoringInputs<R>,
) -> R {
    let engage = engage_sum(weights, candidate) + weights.engage_bias;
    if engage < R::zero() {
        return offset_score(engage, weights);
    }
    offset_score(
        skip_score(weights, candidate) * engage * time_factor(weights, candidate),
        weights,
    )
}

/// REWRITE: `weighted_terms(..).iter().map(|(_, t)| t).sum()`, unrolled.
pub fn compute_weighted_score<R: Real>(
    weights: &ValueModelWeights<R>,
    candidate: &CandidateScoringInputs<R>,
) -> R {
    let [(_, t0), (_, t1), (_, t2), (_, t3), (_, t4), (_, t5), (_, t6), (_, t7), (_, t8), (_, t9), (_, t10), (_, t11), (_, t12), (_, t13), (_, t14), (_, t15), (_, t16), (_, t17), (_, t18), (_, t19), (_, t20), (_, t21), (_, t22), (_, t23), (_, t24), (_, t25), (_, t26), (_, t27), (_, t28), (_, t29)] =
        weighted_terms(weights, candidate);
    -R::zero()
        + t0
        + t1
        + t2
        + t3
        + t4
        + t5
        + t6
        + t7
        + t8
        + t9
        + t10
        + t11
        + t12
        + t13
        + t14
        + t15
        + t16
        + t17
        + t18
        + t19
        + t20
        + t21
        + t22
        + t23
        + t24
        + t25
        + t26
        + t27
        + t28
        + t29
}

pub fn weighted_terms<R: Real>(
    weights: &ValueModelWeights<R>,
    candidate: &CandidateScoringInputs<R>,
) -> [(&'static str, R); 30] {
    let scores = &candidate.phoenix_scores;

    let completion = scores
        .completion_score
        .filter(|p| {
            p.is_finite()
                && candidate
                    .min_video_duration_ms
                    .is_some_and(|ms| ms > weights.completion_min_video_duration_ms)
        })
        .map_or(R::zero(), |p| p.clamp(R::zero(), R::one()));
    let vqv_weight = if candidate.vqv_eligible {
        weights.vqv
    } else {
        R::zero()
    };
    let quoted_vqv_weight = if candidate.quoted_vqv_eligible {
        weights.quoted_vqv
    } else {
        R::zero()
    };
    let post_unexplored_weight =
        if weights.post_unexplored_include_out_of_network || candidate.in_network == Some(true) {
            weights.post_unexplored
        } else {
            R::zero()
        };

    [
        ("favorite", apply(scores.favorite_score, weights.favorite)),
        (
            "reply",
            apply(scores.reply_score, weights.reply_weight_for(candidate)),
        ),
        ("retweet", apply(scores.retweet_score, weights.retweet)),
        (
            "photo_expand",
            apply(scores.photo_expand_score, weights.photo_expand),
        ),
        (
            "video_open",
            apply(scores.video_open_score, weights.video_open),
        ),
        ("click", apply(scores.click_score, weights.click)),
        (
            "open_link",
            apply(scores.open_link_score, weights.open_link),
        ),
        (
            "profile_click",
            apply(scores.profile_click_score, weights.profile_click),
        ),
        ("vqv", apply(scores.vqv_score, vqv_weight)),
        ("share", apply(scores.share_score, weights.share)),
        (
            "share_via_dm",
            apply(scores.share_via_dm_score, weights.share_via_dm),
        ),
        (
            "share_via_copy_link",
            apply(
                scores.share_via_copy_link_score,
                weights.share_via_copy_link,
            ),
        ),
        (
            "dwell",
            apply(scores.dwell_score, weights.dwell_weight_for(candidate)),
        ),
        ("quote", apply(scores.quote_score, weights.quote)),
        (
            "quoted_click",
            apply(scores.quoted_click_score, weights.quoted_click),
        ),
        (
            "quoted_vqv",
            apply(scores.quoted_vqv_score, quoted_vqv_weight),
        ),
        (
            "dwell_time",
            apply(scores.dwell_time, weights.cont_dwell_time),
        ),
        (
            "click_dwell_time",
            apply(scores.click_dwell_time, weights.cont_click_dwell_time),
        ),
        (
            "video_continuation",
            apply(
                product(scores.video_open_score, scores.home_video_continuation_secs),
                weights.video_continuation,
            ) * (R::one() + weights.completion * completion),
        ),
        (
            "user_video_continuation",
            apply(
                product(
                    scores.video_open_score,
                    candidate.user_video_continuation_secs,
                ),
                weights.user_video_continuation,
            ),
        ),
        (
            "profile_visit_secs",
            apply(
                product(scores.profile_click_score, scores.home_profile_visit_secs),
                weights.profile_visit_secs,
            ),
        ),
        (
            "follow_author",
            apply(scores.follow_author_score, weights.follow_author),
        ),
        (
            "not_interested",
            apply(scores.not_interested_score, weights.not_interested),
        ),
        (
            "block_author",
            apply(scores.block_author_score, weights.block_author),
        ),
        (
            "mute_author",
            apply(scores.mute_author_score, weights.mute_author),
        ),
        ("report", apply(scores.report_score, weights.report)),
        (
            "not_dwelled",
            apply(scores.not_dwelled_score, weights.not_dwelled),
        ),
        (
            "post_unexplored",
            apply(scores.post_unexplored_score, post_unexplored_weight),
        ),
        (
            "post_video",
            apply(scores.post_video_score, weights.post_video),
        ),
        (
            "grok_analyze",
            apply(scores.grok_analyze_score, weights.grok_analyze),
        ),
    ]
}

pub fn offset_score<R: Real>(combined_score: R, w: &ValueModelWeights<R>) -> R {
    let total_sum = w.offset_total_sum();
    if total_sum == R::zero() {
        combined_score.max(R::zero())
    } else if combined_score < R::zero() {
        (combined_score + w.offset_negative_sum()) / total_sum * R::negative_scores_offset()
    } else {
        combined_score + R::negative_scores_offset()
    }
}

pub fn unoffset_score<R: Real>(weighted_score: R, w: &ValueModelWeights<R>) -> R {
    let total_sum = w.offset_total_sum();
    if total_sum == R::zero() {
        weighted_score
    } else if weighted_score < R::negative_scores_offset() {
        weighted_score / R::negative_scores_offset() * total_sum - w.offset_negative_sum()
    } else {
        weighted_score - R::negative_scores_offset()
    }
}

pub fn diversity_multiplier<R: Real>(decay_factor: R, floor: R, exponent: R) -> R {
    (R::one() - floor) * decay_factor.powf(exponent) + floor
}

pub fn oon_applies<R: Real>(weights: &ValueModelWeights<R>, candidate: &CandidateScoringInputs<R>) -> bool {
    match candidate.in_network {
        Some(false) => true,
        Some(true) => {
            weights.oon_rescore_in_network_replies_retweets
                && (candidate.is_reply || candidate.is_retweet)
        }
        None => false,
    }
}

pub fn class_factor_score<R: Real>(
    weights: &ValueModelWeights<R>,
    ctx: &QueryScoringContext<R>,
    candidate: &CandidateScoringInputs<R>,
    score: R,
) -> Option<R> {
    if weights.multiplicative {
        return None;
    }
    let (factors, level) = if candidate.in_network? {
        let level = if oon_applies(weights, candidate) {
            ctx.effective_oon_weight
        } else {
            R::one()
        };
        (ctx.in_network_factors?, level)
    } else {
        (ctx.oon_factors?, R::one())
    };
    let dwell_time = apply(candidate.phoenix_scores.dwell_time, weights.cont_dwell_time);
    let dwell_time = if score >= R::negative_scores_offset() && dwell_time.is_finite() {
        dwell_time.clamp(R::zero(), score)
    } else {
        R::zero()
    };
    Some(level * (factors.engagement * (score - dwell_time) + factors.dwell_time * dwell_time))
}

pub fn add_exploration_bonus<R: Real>(weighted: R, bonus: R, weights: &ValueModelWeights<R>) -> R {
    if bonus == R::zero() {
        return weighted;
    }
    offset_score(unoffset_score(weighted, weights) + bonus, weights)
}

/// A stable insertion sort of the indices of `scores` into descending order:
/// by `<` when `total` is false, by `total_cmp` when it is true. REWRITE for
/// the two `sort_by` calls in scoring.rs, which are stable too, so they agree
/// whenever the comparison is a total preorder: always for `total_cmp`, and
/// for `partial_cmp(..).unwrap_or(Ordering::Equal)` when no score is NaN.
/// It shifts rather than calling `Vec::insert`, whose Aeneas model rejects
/// inserting at the end, which Rust allows.
fn indices_by_score_desc<R: Real>(scores: &[R], total: bool) -> Vec<usize> {
    let mut order: Vec<usize> = Vec::new();
    let mut i = 0;
    while i < scores.len() {
        // Place `i` after every index whose score is at least as large.
        order.push(i);
        let mut pos = order.len() - 1;
        while pos > 0 && score_lt(scores[order[pos - 1]], scores[i], total) {
            order[pos] = order[pos - 1];
            pos -= 1;
        }
        order[pos] = i;
        i += 1;
    }
    order
}

fn score_lt<R: Real>(a: R, b: R, total: bool) -> bool {
    if total { a.total_lt(b) } else { a < b }
}

/// REWRITE: `indexed.sort_by(|(_, a), (_, b)| b.partial_cmp(a).unwrap_or(Ordering::Equal))`
/// is `indices_by_score_desc(.., false)`; the per-author `FxHashMap<u64, u32>`
/// count is a scan of the indices already visited; `vec![0u32; n]` is built
/// by pushing.
pub fn author_pool_counts<R: Real>(author_ids: &[u64], ordering_scores: &[R]) -> Vec<u32> {
    let indexed = indices_by_score_desc(ordering_scores, false);

    let mut counts: Vec<u32> = Vec::new();
    let mut i = 0;
    while i < author_ids.len() {
        counts.push(0);
        i += 1;
    }
    let mut j = 0;
    while j < indexed.len() {
        let idx = indexed[j];
        let author_id = author_ids[idx];
        let mut k = 0u32;
        let mut prev = 0;
        while prev < j {
            if author_ids[indexed[prev]] == author_id {
                k += 1;
            }
            prev += 1;
        }
        counts[idx] = k;
        j += 1;
    }
    counts
}

/// REWRITE: the iterator chains (`map`/`collect`, `vec![1.0; n]`, `zip`) are
/// index loops.
pub fn post_fusion_multipliers<R: Real>(
    weights: &ValueModelWeights<R>,
    ctx: &QueryScoringContext<R>,
    candidates: &[CandidateScoringInputs<R>],
    ordering_scores: &[R],
) -> Vec<PostFusionMultiplier<R>> {
    let mut author_diversity: Vec<R> = Vec::new();
    if weights.enable_author_diversity {
        let mut author_ids: Vec<u64> = Vec::new();
        let mut i = 0;
        while i < candidates.len() {
            author_ids.push(candidates[i].author_id);
            i += 1;
        }
        let counts = author_pool_counts(&author_ids, ordering_scores);
        let mut i = 0;
        while i < counts.len() {
            author_diversity.push(diversity_multiplier(
                weights.author_diversity_decay,
                weights.author_diversity_floor,
                R::from_u32(counts[i]),
            ));
            i += 1;
        }
    } else {
        let mut i = 0;
        while i < candidates.len() {
            author_diversity.push(R::one());
            i += 1;
        }
    }

    let mut out: Vec<PostFusionMultiplier<R>> = Vec::new();
    let mut i = 0;
    while i < candidates.len() && i < author_diversity.len() {
        let c = &candidates[i];
        out.push(PostFusionMultiplier {
            author_diversity: author_diversity[i],
            oon: if oon_applies(weights, c) {
                ctx.effective_oon_weight
            } else {
                R::one()
            },
        });
        i += 1;
    }
    out
}

pub fn compute_value_scores<R: Real>(
    weights: &ValueModelWeights<R>,
    ctx: &QueryScoringContext<R>,
    candidates: &[CandidateScoringInputs<R>],
) -> ValueScores<R> {
    compute_value_scores_with_adjustment(weights, ctx, candidates, |scores| {
        apply_cold_start_decisions(scores, candidates)
    })
}

/// REWRITE: `scores.to_vec()` is a loop, `find_map` is `first_cold_start_lift`,
/// and `ranked.sort_by(|a, b| b.total_cmp(a)); ranked[rank]` is
/// `scores[indices_by_score_desc(scores, true)[rank]]`.
pub fn apply_cold_start_decisions<R: Real>(
    scores: &[R],
    candidates: &[CandidateScoringInputs<R>],
) -> Vec<R> {
    let mut effective: Vec<R> = Vec::new();
    let mut i = 0;
    while i < scores.len() {
        effective.push(scores[i]);
        i += 1;
    }
    let lift = first_cold_start_lift(candidates);
    if let Some((index, rank)) = lift
        && rank < scores.len()
    {
        let ranked = indices_by_score_desc(scores, true);
        effective[index] = effective[index].max(scores[ranked[rank]]);
    }
    effective
}

/// REWRITE: `candidates.iter().enumerate().find_map(|(i, c)|
/// c.cold_start_lift_to_rank.map(|rank| (i, rank as usize)))`, as a loop.
fn first_cold_start_lift<R: Real>(candidates: &[CandidateScoringInputs<R>]) -> Option<(usize, usize)> {
    let mut i = 0;
    while i < candidates.len() && candidates[i].cold_start_lift_to_rank.is_none() {
        i += 1;
    }
    if i < candidates.len() {
        lift_at(i, candidates[i].cold_start_lift_to_rank)
    } else {
        None
    }
}

fn lift_at(i: usize, cold_start_lift_to_rank: Option<u32>) -> Option<(usize, usize)> {
    cold_start_lift_to_rank.map(|rank| (i, rank as usize))
}

/// REWRITE: the iterator chains (`map`/`collect`, `zip`) are index loops.
pub fn compute_value_scores_with_adjustment<R: Real, F>(
    weights: &ValueModelWeights<R>,
    ctx: &QueryScoringContext<R>,
    candidates: &[CandidateScoringInputs<R>],
    adjust_base_scores: F,
) -> ValueScores<R>
where
    F: FnOnce(&[R]) -> Vec<R>,
{
    let mut weighted: Vec<R> = Vec::new();
    let mut i = 0;
    while i < candidates.len() {
        let c = &candidates[i];
        weighted.push(match c.weighted_score {
            Some(weighted) if !weights.multiplicative => weighted,
            _ => fuse_heads(weights, c),
        });
        i += 1;
    }

    if weights.multiplier_pre_offset {
        let multipliers = post_fusion_multipliers(weights, ctx, candidates, &weighted);
        let mut pre_offset_scaled: Vec<R> = Vec::new();
        let mut i = 0;
        while i < weighted.len() && i < candidates.len() && i < multipliers.len() {
            let (weighted, c, m) = (weighted[i], &candidates[i], &multipliers[i]);
            let net = unoffset_score(weighted, weights) + c.author_exploration_bonus;
            let scaled = if net >= R::zero() { m.combined() * net } else { net };
            pre_offset_scaled.push(offset_score(scaled, weights));
            i += 1;
        }
        let scores = adjust_base_scores(&pre_offset_scaled);
        return ValueScores { weighted, scores };
    }

    let mut base: Vec<R> = Vec::new();
    let mut i = 0;
    while i < weighted.len() && i < candidates.len() {
        let (w, c) = (weighted[i], &candidates[i]);
        base.push(add_exploration_bonus(w, c.author_exploration_bonus, weights));
        i += 1;
    }
    let adjusted = adjust_base_scores(&base);
    let multipliers = post_fusion_multipliers(weights, ctx, candidates, &adjusted);
    let mut scores: Vec<R> = Vec::new();
    let mut i = 0;
    while i < adjusted.len() && i < multipliers.len() && i < candidates.len() {
        let (s, m, c) = (adjusted[i], &multipliers[i], &candidates[i]);
        scores.push(match class_factor_score(weights, ctx, c, s) {
            Some(class_score) => class_score * m.author_diversity,
            None => m.apply(s),
        });
        i += 1;
    }
    ValueScores { weighted, scores }
}

// ---- the fresh-request flow around the scorer ------------------------------
//
// On a fresh For You request (no cached scores), home-mixer's VMRanker scores
// every candidate locally, fetches safety labels for only the top
// `EngagementLabelsMaxCandidates` (default 200) by that local score, and sends
// the labels to vm-ranker, which drops the heads a PROMOTES_REPLIES,
// PROMOTES_SHARES or PROMOTES_CLICKS label marks before computing the value
// scores. Sources: home-mixer/scorers/vm_ranker.rs:141-207 and
// vm_ranker_engagement_labels.rs:9-28, vm-ranker/scoring/value_model.rs:186-269.

/// home-mixer/scorers/vm_ranker_engagement_labels.rs:9-14
#[derive(Clone, Copy)]
pub struct EngagementIneligible {
    pub reply: bool,
    pub share: bool,
    pub click: bool,
}

/// home-mixer/scorers/vm_ranker.rs:201-206. REWRITE: the stable `sort_by`
/// with `total_cmp` is `indices_by_score_desc(.., true)`, and `truncate` a
/// loop.
pub fn top_by_weighted<R: Real>(weighted: &[R], limit: usize) -> Vec<usize> {
    let order = indices_by_score_desc(weighted, true);
    let mut top: Vec<usize> = Vec::new();
    let mut i = 0;
    while i < order.len() && i < limit {
        top.push(order[i]);
        i += 1;
    }
    top
}

/// vm-ranker/scoring/value_model.rs:216-240. REWRITE: takes the flags rather
/// than the candidate whose payload carries them (the early returns for an
/// empty or undecodable payload are the all-false flags).
pub fn exclude_ineligible_heads<R>(
    payload: EngagementIneligible,
    scores: &mut PhoenixScores<R>,
) -> [bool; 3] {
    if payload.reply {
        scores.reply_score = None;
    }
    if payload.share {
        scores.share_score = None;
        scores.share_via_dm_score = None;
        scores.share_via_copy_link_score = None;
    }
    if payload.click {
        scores.click_score = None;
        scores.click_dwell_time = None;
    }
    [payload.reply, payload.share, payload.click]
}

/// MODEL of the flow above, for candidates with no cached `weighted_score`:
/// `labels[i]` is what the safety-label store holds for candidate `i`, and
/// only the top `limit` by `fuse_heads` see it. It assumes home-mixer and
/// vm-ranker build the same inputs and weights (by default they read the same
/// parameters, and the weight perturbation is off), and indexes labels by
/// candidate where upstream keys them by source post, so a repost of a
/// top-`limit` post would share its labels upstream.
pub fn score_fresh_request<R: Real>(
    weights: &ValueModelWeights<R>,
    ctx: &QueryScoringContext<R>,
    candidates: &mut [CandidateScoringInputs<R>],
    labels: &[EngagementIneligible],
    limit: usize,
) -> ValueScores<R> {
    let mut local: Vec<R> = Vec::new();
    let mut i = 0;
    while i < candidates.len() {
        local.push(fuse_heads(weights, &candidates[i]));
        i += 1;
    }
    let top = top_by_weighted(&local, limit);
    let mut j = 0;
    while j < top.len() {
        let i = top[j];
        if i < candidates.len() && i < labels.len() {
            exclude_ineligible_heads(labels[i], &mut candidates[i].phoenix_scores);
        }
        j += 1;
    }
    compute_value_scores(weights, ctx, candidates)
}
