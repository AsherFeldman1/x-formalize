//! Differential test: the generic scorer in src/lib.rs, at `R = f64`, against
//! the unmodified upstream xai-value-model files at the ranking pin, bit for
//! bit, on random inputs. Run `scripts/fetch-upstream.sh` first.
#![allow(dead_code, clippy::all)]

#[path = "../../../vendor/x-algorithm-ranking/xai-value-model/inputs.rs"]
mod inputs;
#[path = "../../../vendor/x-algorithm-ranking/xai-value-model/phoenix_scores.rs"]
mod phoenix_scores;
#[path = "../../../vendor/x-algorithm-ranking/xai-value-model/weights.rs"]
mod weights;
mod scoring {
    include!("../../../vendor/x-algorithm-ranking/xai-value-model/scoring.rs");

    // The upstream functions the generic copy has but upstream keeps private.
    pub fn x_class_factor_score(
        w: &ValueModelWeights,
        ctx: &QueryScoringContext,
        c: &CandidateScoringInputs,
        s: f64,
    ) -> Option<f64> {
        class_factor_score(w, ctx, c, s)
    }
    pub fn x_add_exploration_bonus(w: f64, bonus: f64, weights: &ValueModelWeights) -> f64 {
        add_exploration_bonus(w, bonus, weights)
    }
    pub fn x_oon_applies(w: &ValueModelWeights, c: &CandidateScoringInputs) -> bool {
        oon_applies(w, c)
    }
    pub const X_MIN_SKIP_BASE: f64 = MIN_SKIP_BASE;
}

use value_model as g;

// `impl Real for f64` is in src/lib.rs behind the `f64` feature (orphan rule).

/// xorshift64*: no external crates. With `.1` set, `f` never returns an
/// infinity or NaN.
struct Gen(u64, bool);
impl Gen {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545F4914F6CDD1D)
    }
    fn below(&mut self, n: u64) -> u64 { self.next() % n }
    fn unit(&mut self) -> f64 { (self.next() >> 11) as f64 / (1u64 << 53) as f64 }
    /// Mostly ordinary values, with signed zeros, infinities and NaN mixed in.
    fn f(&mut self) -> f64 {
        let pick = self.below(40);
        if self.1 && (2..=4).contains(&pick) {
            return self.unit();
        }
        match pick {
            0 => 0.0,
            1 => -0.0,
            2 => f64::INFINITY,
            3 => f64::NEG_INFINITY,
            4 => f64::NAN,
            5 => 1.0,
            6 => 0.001,
            7 => -0.001,
            8..=19 => self.unit(),
            20..=29 => (self.unit() - 0.5) * 4.0,
            30..=35 => (self.unit() - 0.5) * 600.0,
            _ => (self.unit() - 0.5) * 1e-6,
        }
    }
    fn opt_f(&mut self) -> Option<f64> { if self.below(5) == 0 { None } else { Some(self.f()) } }
    fn b(&mut self) -> bool { self.below(2) == 0 }
    fn opt_b(&mut self) -> Option<bool> { match self.below(3) { 0 => None, 1 => Some(false), _ => Some(true) } }
    fn i32(&mut self) -> i32 { self.below(60_000) as i32 - 5_000 }
    fn opt_i32(&mut self) -> Option<i32> { if self.below(4) == 0 { None } else { Some(self.i32()) } }
    fn opt_u32(&mut self) -> Option<u32> { if self.below(4) == 0 { None } else { Some(self.below(300) as u32) } }
    fn u64(&mut self) -> u64 { self.below(8) }
}

fn random_phoenix(g: &mut Gen) -> phoenix_scores::PhoenixScores {
    phoenix_scores::PhoenixScores {
        favorite_score: g.opt_f(),
        reply_score: g.opt_f(),
        retweet_score: g.opt_f(),
        photo_expand_score: g.opt_f(),
        video_open_score: g.opt_f(),
        click_score: g.opt_f(),
        open_link_score: g.opt_f(),
        profile_click_score: g.opt_f(),
        vqv_score: g.opt_f(),
        share_score: g.opt_f(),
        share_via_dm_score: g.opt_f(),
        share_via_copy_link_score: g.opt_f(),
        dwell_score: g.opt_f(),
        quote_score: g.opt_f(),
        quoted_click_score: g.opt_f(),
        quoted_vqv_score: g.opt_f(),
        follow_author_score: g.opt_f(),
        not_interested_score: g.opt_f(),
        block_author_score: g.opt_f(),
        mute_author_score: g.opt_f(),
        report_score: g.opt_f(),
        not_dwelled_score: g.opt_f(),
        post_unexplored_score: g.opt_f(),
        post_video_score: g.opt_f(),
        grok_analyze_score: g.opt_f(),
        completion_score: g.opt_f(),
        dwell_time: g.opt_f(),
        click_dwell_time: g.opt_f(),
        home_video_continuation_secs: g.opt_f(),
        home_profile_visit_secs: g.opt_f(),
    }
}

fn to_generic_phoenix(s: &phoenix_scores::PhoenixScores) -> g::PhoenixScores<f64> {
    g::PhoenixScores {
        favorite_score: s.favorite_score,
        reply_score: s.reply_score,
        retweet_score: s.retweet_score,
        photo_expand_score: s.photo_expand_score,
        video_open_score: s.video_open_score,
        click_score: s.click_score,
        open_link_score: s.open_link_score,
        profile_click_score: s.profile_click_score,
        vqv_score: s.vqv_score,
        share_score: s.share_score,
        share_via_dm_score: s.share_via_dm_score,
        share_via_copy_link_score: s.share_via_copy_link_score,
        dwell_score: s.dwell_score,
        quote_score: s.quote_score,
        quoted_click_score: s.quoted_click_score,
        quoted_vqv_score: s.quoted_vqv_score,
        follow_author_score: s.follow_author_score,
        not_interested_score: s.not_interested_score,
        block_author_score: s.block_author_score,
        mute_author_score: s.mute_author_score,
        report_score: s.report_score,
        not_dwelled_score: s.not_dwelled_score,
        post_unexplored_score: s.post_unexplored_score,
        post_video_score: s.post_video_score,
        grok_analyze_score: s.grok_analyze_score,
        completion_score: s.completion_score,
        dwell_time: s.dwell_time,
        click_dwell_time: s.click_dwell_time,
        home_video_continuation_secs: s.home_video_continuation_secs,
        home_profile_visit_secs: s.home_profile_visit_secs,
    }
}

fn random_candidate(g: &mut Gen) -> inputs::CandidateScoringInputs {
    inputs::CandidateScoringInputs {
        phoenix_scores: random_phoenix(g),
        author_id: g.u64(),
        in_network: g.opt_b(),
        is_reply: g.b(),
        is_retweet: g.b(),
        is_mutual_follow_author: g.b(),
        vqv_eligible: g.b(),
        quoted_vqv_eligible: g.b(),
        min_video_duration_ms: g.opt_i32(),
        cold_start_lift_to_rank: g.opt_u32(),
        weighted_score: g.opt_f(),
        author_exploration_bonus: g.f(),
        user_video_continuation_secs: g.opt_f(),
    }
}

fn to_generic_candidate(c: &inputs::CandidateScoringInputs) -> g::CandidateScoringInputs<f64> {
    g::CandidateScoringInputs {
        phoenix_scores: to_generic_phoenix(&c.phoenix_scores),
        author_id: c.author_id,
        in_network: c.in_network,
        is_reply: c.is_reply,
        is_retweet: c.is_retweet,
        is_mutual_follow_author: c.is_mutual_follow_author,
        vqv_eligible: c.vqv_eligible,
        quoted_vqv_eligible: c.quoted_vqv_eligible,
        min_video_duration_ms: c.min_video_duration_ms,
        cold_start_lift_to_rank: c.cold_start_lift_to_rank,
        weighted_score: c.weighted_score,
        author_exploration_bonus: c.author_exploration_bonus,
        user_video_continuation_secs: c.user_video_continuation_secs,
    }
}

fn random_weights(g: &mut Gen) -> weights::ValueModelWeights {
    weights::ValueModelWeights {
        favorite: g.f(),
        reply: g.f(),
        retweet: g.f(),
        photo_expand: g.f(),
        video_open: g.f(),
        click: g.f(),
        open_link: g.f(),
        profile_click: g.f(),
        vqv: g.f(),
        share: g.f(),
        share_via_dm: g.f(),
        share_via_copy_link: g.f(),
        dwell: g.f(),
        quote: g.f(),
        quoted_click: g.f(),
        quoted_vqv: g.f(),
        follow_author: g.f(),
        post_unexplored: g.f(),
        post_unexplored_include_out_of_network: g.b(),
        post_video: g.f(),
        grok_analyze: g.f(),
        completion: g.f(),
        completion_min_video_duration_ms: g.i32(),
        not_interested: g.f(),
        block_author: g.f(),
        mute_author: g.f(),
        report: g.f(),
        not_dwelled: g.f(),
        cont_dwell_time: g.f(),
        cont_click_dwell_time: g.f(),
        video_continuation: g.f(),
        user_video_continuation: g.f(),
        profile_visit_secs: g.f(),
        min_video_duration_ms: g.i32(),
        enable_quoted_vqv_duration_check: g.b(),
        bidirectional_follow_reply_weight_boost: g.f(),
        bidirectional_follow_dwell_weight_boost: g.f(),
        enable_author_diversity: g.b(),
        author_diversity_decay: g.f(),
        author_diversity_floor: g.f(),
        oon_rescore_in_network_replies_retweets: g.b(),
        multiplier_pre_offset: g.b(),
        multiplicative: g.b(),
        not_dwelled_power_exponent: g.f(),
        not_dwelled_power_offset: g.f(),
        engage_bias: g.f(),
    }
}

fn to_generic_weights(w: &weights::ValueModelWeights) -> g::ValueModelWeights<f64> {
    g::ValueModelWeights {
        favorite: w.favorite,
        reply: w.reply,
        retweet: w.retweet,
        photo_expand: w.photo_expand,
        video_open: w.video_open,
        click: w.click,
        open_link: w.open_link,
        profile_click: w.profile_click,
        vqv: w.vqv,
        share: w.share,
        share_via_dm: w.share_via_dm,
        share_via_copy_link: w.share_via_copy_link,
        dwell: w.dwell,
        quote: w.quote,
        quoted_click: w.quoted_click,
        quoted_vqv: w.quoted_vqv,
        follow_author: w.follow_author,
        post_unexplored: w.post_unexplored,
        post_unexplored_include_out_of_network: w.post_unexplored_include_out_of_network,
        post_video: w.post_video,
        grok_analyze: w.grok_analyze,
        completion: w.completion,
        completion_min_video_duration_ms: w.completion_min_video_duration_ms,
        not_interested: w.not_interested,
        block_author: w.block_author,
        mute_author: w.mute_author,
        report: w.report,
        not_dwelled: w.not_dwelled,
        cont_dwell_time: w.cont_dwell_time,
        cont_click_dwell_time: w.cont_click_dwell_time,
        video_continuation: w.video_continuation,
        user_video_continuation: w.user_video_continuation,
        profile_visit_secs: w.profile_visit_secs,
        min_video_duration_ms: w.min_video_duration_ms,
        enable_quoted_vqv_duration_check: w.enable_quoted_vqv_duration_check,
        bidirectional_follow_reply_weight_boost: w.bidirectional_follow_reply_weight_boost,
        bidirectional_follow_dwell_weight_boost: w.bidirectional_follow_dwell_weight_boost,
        enable_author_diversity: w.enable_author_diversity,
        author_diversity_decay: w.author_diversity_decay,
        author_diversity_floor: w.author_diversity_floor,
        oon_rescore_in_network_replies_retweets: w.oon_rescore_in_network_replies_retweets,
        multiplier_pre_offset: w.multiplier_pre_offset,
        multiplicative: w.multiplicative,
        not_dwelled_power_exponent: w.not_dwelled_power_exponent,
        not_dwelled_power_offset: w.not_dwelled_power_offset,
        engage_bias: w.engage_bias,
    }
}

fn random_factors(g: &mut Gen) -> Option<inputs::ClassFactors> {
    if g.below(3) == 0 { None } else { Some(inputs::ClassFactors { engagement: g.f(), dwell_time: g.f() }) }
}
fn to_generic_factors(f: &Option<inputs::ClassFactors>) -> Option<g::ClassFactors<f64>> {
    f.map(|f| g::ClassFactors { engagement: f.engagement, dwell_time: f.dwell_time })
}

/// Identical bits, so `-0.0` differs from `0.0`. Any NaN matches any NaN:
/// Rust leaves the sign and payload of a NaN result unspecified (RFC 3514), and
/// on x86 the compiler may commute operands so a different NaN propagates.
fn same(a: f64, b: f64) -> bool { a.to_bits() == b.to_bits() || (a.is_nan() && b.is_nan()) }

#[test]
fn constants_match_upstream() {
    use g::Real;
    assert!(same(f64::negative_scores_offset(), weights::NEGATIVE_SCORES_OFFSET));
    assert!(same(f64::min_not_dwelled_power_offset(), weights::MIN_NOT_DWELLED_POWER_OFFSET));
    assert!(same(f64::min_skip_base(), scoring::X_MIN_SKIP_BASE));
}

#[test]
fn generic_scoring_matches_upstream() {
    let mut state = Gen(0x9E3779B97F4A7C15, false);
    for case in 0..200_000 {
        let rng = &mut state;
        let mut w = random_weights(rng);
        // Exercise the `total_sum == 0` branches: all weights zero.
        if rng.below(50) == 0 {
            w = weights::ValueModelWeights { multiplicative: w.multiplicative, ..Default::default() };
        }
        let c = random_candidate(rng);
        let ctx = inputs::QueryScoringContext {
            effective_oon_weight: rng.f(),
            oon_factors: random_factors(rng),
            in_network_factors: random_factors(rng),
        };
        let (gw, gc) = (to_generic_weights(&w), to_generic_candidate(&c));
        let gctx = g::QueryScoringContext {
            effective_oon_weight: ctx.effective_oon_weight,
            oon_factors: to_generic_factors(&ctx.oon_factors),
            in_network_factors: to_generic_factors(&ctx.in_network_factors),
        };
        let x = rng.f();
        let y = rng.f();
        let k = rng.below(6) as f64;

        let ut = scoring::weighted_terms(&w, &c);
        let gt = g::weighted_terms(&gw, &gc);
        for i in 0..30 {
            assert_eq!(ut[i].0, gt[i].0, "case {case}: term name {i}");
            assert!(same(ut[i].1, gt[i].1), "case {case}: term {}: {} vs {}", ut[i].0, ut[i].1, gt[i].1);
        }
        let pairs = [
            ("compute_weighted_score", scoring::compute_weighted_score(&w, &c), g::compute_weighted_score(&gw, &gc)),
            ("fuse_heads", scoring::fuse_heads(&w, &c), g::fuse_heads(&gw, &gc)),
            ("offset_score", scoring::offset_score(x, &w), g::offset_score(x, &gw)),
            ("unoffset_score", scoring::unoffset_score(x, &w), g::unoffset_score(x, &gw)),
            ("diversity_multiplier", scoring::diversity_multiplier(x, y, k), g::diversity_multiplier(x, y, k)),
            ("total_sum", w.total_sum(), gw.total_sum()),
            ("offset_total_sum", w.offset_total_sum(), gw.offset_total_sum()),
            ("offset_negative_sum", w.offset_negative_sum(), gw.offset_negative_sum()),
            ("reply_weight_for", w.reply_weight_for(&c), gw.reply_weight_for(&gc)),
            ("dwell_weight_for", w.dwell_weight_for(&c), gw.dwell_weight_for(&gc)),
            ("add_exploration_bonus", scoring::x_add_exploration_bonus(x, y, &w), g::add_exploration_bonus(x, y, &gw)),
        ];
        for (name, u, v) in pairs {
            assert!(same(u, v), "case {case}: {name}: {u} vs {v}");
        }
        let u = scoring::x_class_factor_score(&w, &ctx, &c, x);
        let v = g::class_factor_score(&gw, &gctx, &gc, x);
        assert_eq!(u.is_some(), v.is_some(), "case {case}: class_factor_score");
        if let (Some(u), Some(v)) = (u, v) {
            assert!(same(u, v), "case {case}: class_factor_score: {u} vs {v}");
        }
        assert_eq!(scoring::x_oon_applies(&w, &c), g::oon_applies(&gw, &gc), "case {case}: oon_applies");
    }
}

/// Finite values only: `author_pool_counts` sorts with `partial_cmp`, which
/// treats NaN as equal to everything, so its order is unspecified with NaN.
fn finite(rng: &mut Gen) -> f64 {
    let x = rng.f();
    if x.is_finite() { x } else { rng.unit() }
}

#[test]
fn batch_scoring_matches_upstream() {
    let mut state = Gen(0xD1B54A32D192ED03, false);
    let mut compared = 0;
    for case in 0..40_000 {
        let rng = &mut state;
        // Half the batches without infinities or NaN, so the full pipeline
        // comparison below is rarely skipped.
        rng.1 = case % 2 == 0;
        let n = rng.below(12) as usize;
        let mut w = random_weights(rng);
        if rng.below(50) == 0 {
            w = weights::ValueModelWeights { multiplicative: w.multiplicative, ..Default::default() };
        }
        let mut cs: Vec<inputs::CandidateScoringInputs> = (0..n).map(|_| random_candidate(rng)).collect();
        // Few authors, so diversity counts repeat; at most one lift, as upstream assumes.
        let lifted = rng.below(n as u64 + 2) as usize;
        for (i, c) in cs.iter_mut().enumerate() {
            c.author_id = rng.below(3);
            c.cold_start_lift_to_rank = if i == lifted { Some(rng.below(n as u64 + 2) as u32) } else { None };
        }
        let ctx = inputs::QueryScoringContext {
            effective_oon_weight: rng.f(),
            oon_factors: random_factors(rng),
            in_network_factors: random_factors(rng),
        };
        let gw = to_generic_weights(&w);
        let gcs: Vec<_> = cs.iter().map(to_generic_candidate).collect();
        let gctx = g::QueryScoringContext {
            effective_oon_weight: ctx.effective_oon_weight,
            oon_factors: to_generic_factors(&ctx.oon_factors),
            in_network_factors: to_generic_factors(&ctx.in_network_factors),
        };

        // Sorting-dependent pieces on their own, with NaN-free scores.
        let ordering: Vec<f64> = (0..n).map(|_| finite(rng)).collect();
        let ids: Vec<u64> = cs.iter().map(|c| c.author_id).collect();
        assert_eq!(scoring::author_pool_counts(&ids, &ordering), g::author_pool_counts(&ids, &ordering), "case {case}: author_pool_counts");
        let u = scoring::post_fusion_multipliers(&w, &ctx, &cs, &ordering);
        let v = g::post_fusion_multipliers(&gw, &gctx, &gcs, &ordering);
        assert_eq!(u.len(), v.len());
        for (a, b) in u.iter().zip(&v) {
            assert!(same(a.author_diversity, b.author_diversity) && same(a.oon, b.oon), "case {case}: post_fusion_multipliers");
        }
        // The cold-start lift sorts with `total_cmp`, which orders NaNs by
        // their sign, and that sign is unspecified (see `same`): NaN-free.
        let any: Vec<f64> = (0..n).map(|_| finite(rng)).collect();
        let u = scoring::apply_cold_start_decisions(&any, &cs);
        let v = g::apply_cold_start_decisions(&any, &gcs);
        assert!(u.len() == v.len() && u.iter().zip(&v).all(|(a, b)| same(*a, *b)), "case {case}: apply_cold_start_decisions: {u:?} vs {v:?}");

        // The whole batch. The lift and diversity both sort the scores, so
        // compare only when none is NaN.
        let u = scoring::compute_value_scores(&w, &ctx, &cs);
        if u.weighted.iter().chain(&u.scores).any(|x| x.is_nan()) {
            continue;
        }
        let v = g::compute_value_scores(&gw, &gctx, &gcs);
        assert!(u.weighted.len() == v.weighted.len() && u.weighted.iter().zip(&v.weighted).all(|(a, b)| same(*a, *b)), "case {case}: weighted");
        assert!(u.scores.len() == v.scores.len() && u.scores.iter().zip(&v.scores).all(|(a, b)| same(*a, *b)), "case {case}: scores: {:?} vs {:?}", u.scores, v.scores);
        compared += 1;
    }
    assert!(compared > 15_000, "only {compared} full batches compared");
}

// ---- the fresh-request flow -------------------------------------------------

/// home-mixer/scorers/vm_ranker.rs:201-206, verbatim.
fn top_by_weighted(weighted: &[f64], limit: usize) -> Vec<usize> {
    let mut order: Vec<usize> = (0..weighted.len()).collect();
    order.sort_by(|&a, &b| weighted[b].total_cmp(&weighted[a]));
    order.truncate(limit);
    order
}

/// vm-ranker/scoring/value_model.rs:223-239, verbatim after the payload decode.
fn exclude_ineligible_heads(payload: g::EngagementIneligible, scores: &mut phoenix_scores::PhoenixScores) -> [bool; 3] {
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

/// The flow `g::score_fresh_request` models, assembled from the upstream
/// pieces: local `fuse_heads`, labels for the top `limit`, heads dropped,
/// `compute_value_scores`.
fn fresh_request_upstream(
    w: &weights::ValueModelWeights,
    ctx: &inputs::QueryScoringContext,
    cands: &mut [inputs::CandidateScoringInputs],
    labels: &[g::EngagementIneligible],
    limit: usize,
) -> scoring::ValueScores {
    let local: Vec<f64> = cands.iter().map(|c| scoring::fuse_heads(w, c)).collect();
    for i in top_by_weighted(&local, limit) {
        exclude_ineligible_heads(labels[i], &mut cands[i].phoenix_scores);
    }
    scoring::compute_value_scores(w, ctx, cands)
}

#[test]
fn fresh_request_matches_upstream() {
    let mut rng = Gen(0x5eed_f00d_cafe_0001, true);
    let mut compared = 0;
    for case in 0..20_000 {
        let n = rng.below(12) as usize;
        let w = random_weights(&mut rng);
        let ctx = inputs::QueryScoringContext {
            effective_oon_weight: finite(&mut rng),
            oon_factors: random_factors(&mut rng),
            in_network_factors: random_factors(&mut rng),
        };
        let mut cs: Vec<inputs::CandidateScoringInputs> = (0..n)
            .map(|_| inputs::CandidateScoringInputs { weighted_score: None, cold_start_lift_to_rank: None, ..random_candidate(&mut rng) })
            .collect();
        let labels: Vec<g::EngagementIneligible> = (0..n)
            .map(|_| g::EngagementIneligible { reply: rng.b(), share: rng.b(), click: rng.b() })
            .collect();
        let limit = rng.below(n as u64 + 2) as usize;

        let local: Vec<f64> = (0..n).map(|_| finite(&mut rng)).collect();
        assert_eq!(top_by_weighted(&local, limit), g::top_by_weighted(&local, limit), "case {case}");

        let mut gcs: Vec<g::CandidateScoringInputs<f64>> = cs.iter().map(to_generic_candidate).collect();
        let (gw, gctx) = (to_generic_weights(&w), g::QueryScoringContext {
            effective_oon_weight: ctx.effective_oon_weight,
            oon_factors: to_generic_factors(&ctx.oon_factors),
            in_network_factors: to_generic_factors(&ctx.in_network_factors),
        });
        let u = fresh_request_upstream(&w, &ctx, &mut cs, &labels, limit);
        if u.weighted.iter().chain(&u.scores).any(|x| x.is_nan()) {
            continue;
        }
        let v = g::score_fresh_request(&gw, &gctx, &mut gcs, &labels, limit);
        for (a, b) in u.scores.iter().zip(&v.scores).chain(u.weighted.iter().zip(&v.weighted)) {
            assert!(same(*a, *b), "case {case}: {:?} vs {:?}", u.scores, v.scores);
        }
        assert_eq!(u.scores.len(), v.scores.len());
        compared += 1;
    }
    assert!(compared > 10_000, "only {compared} requests compared");
}

/// vm-ranker's default weights (vm-ranker/params.rs; the 30 head weights have
/// the same defaults in home-mixer/params/param.rs) and query context.
pub fn default_weights() -> weights::ValueModelWeights {
    weights::ValueModelWeights {
        favorite: 0.708, reply: 5.0, retweet: 1.0, photo_expand: 0.05, video_open: 0.0,
        click: 0.274, open_link: 0.2, profile_click: 0.0, vqv: 0.0, share: 2.118,
        share_via_dm: 5.0, share_via_copy_link: 20.0, dwell: 0.05, quote: 5.0,
        quoted_click: 0.05, quoted_vqv: 0.0, follow_author: 4.0, post_unexplored: 0.015,
        post_video: 0.0, grok_analyze: 0.0, completion: 0.0,
        completion_min_video_duration_ms: 30_000, not_interested: -55.72, block_author: -31.2,
        mute_author: -58.8, report: -234.0, not_dwelled: -0.02, cont_dwell_time: 0.0075,
        cont_click_dwell_time: 0.385, min_video_duration_ms: 10_000,
        bidirectional_follow_reply_weight_boost: 15.0,
        enable_author_diversity: true, author_diversity_decay: 0.5, author_diversity_floor: 0.25,
        oon_rescore_in_network_replies_retweets: true,
        ..Default::default()
    }
}

/// A feed of 301 in-network posts from 301 different authors: 199 strong
/// posts, one pivot, the bait post, and 100 weak posts. Only the bait post
/// carries a PROMOTES_REPLIES label, and its report prediction is `report`.
pub fn label_window_feed(report: f64) -> (Vec<inputs::CandidateScoringInputs>, Vec<g::EngagementIneligible>, usize) {
    let post = |author: u64, reply: f64, report: Option<f64>| inputs::CandidateScoringInputs {
        phoenix_scores: phoenix_scores::PhoenixScores { reply_score: Some(reply), report_score: report, ..Default::default() },
        author_id: author,
        in_network: Some(true),
        ..Default::default()
    };
    let mut cs = Vec::new();
    let mut labels = Vec::new();
    let none = g::EngagementIneligible { reply: false, share: false, click: false };
    for a in 0..199 {
        cs.push(post(a, 0.8, None));
        labels.push(none);
    }
    cs.push(post(199, 0.4, None));
    labels.push(none);
    cs.push(post(200, 0.9, Some(report)));
    labels.push(g::EngagementIneligible { reply: true, ..none });
    for a in 201..301 {
        cs.push(post(a, 0.2, None));
        labels.push(none);
    }
    (cs, labels, 200)
}

fn rank_of(scores: &[f64], i: usize) -> usize {
    1 + scores.iter().filter(|&&s| s > scores[i]).count()
}

/// The bait post's report prediction goes from 1.0% to 1.2%. Its local score
/// drops below the pivot's, out of the top 200, so its label is never fetched
/// and its reply prediction counts: its final score rises from ~0.0009 to
/// ~1.69, from last place to 201st. Upstream and the generic copy agree.
#[test]
fn more_reports_escape_the_label_window() {
    let w = default_weights();
    let ctx = inputs::QueryScoringContext { effective_oon_weight: 0.75, ..Default::default() };
    let gw = to_generic_weights(&w);
    let gctx = g::QueryScoringContext { effective_oon_weight: 0.75, oon_factors: None, in_network_factors: None };
    let bait = 200;
    let mut out = Vec::new();
    for report in [0.010, 0.012] {
        let (mut cs, labels, limit) = label_window_feed(report);
        let mut gcs: Vec<_> = cs.iter().map(to_generic_candidate).collect();
        let u = fresh_request_upstream(&w, &ctx, &mut cs, &labels, limit);
        let v = g::score_fresh_request(&gw, &gctx, &mut gcs, &labels, limit);
        assert!(u.scores.iter().zip(&v.scores).all(|(a, b)| same(*a, *b)));
        eprintln!("report {report}: score {} ({:#018x}) rank {} of {}", u.scores[bait], u.scores[bait].to_bits(), rank_of(&u.scores, bait), u.scores.len());
        out.push((u.scores[bait], rank_of(&u.scores, bait)));
    }
    assert!(out[1].0 > 1000.0 * out[0].0);
    assert_eq!((out[0].1, out[1].1), (301, 201));
}
