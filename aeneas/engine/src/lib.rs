//! The core of xai-org/x-algorithm's visibility rule engine, at c0101e4, cut
//! down to what Aeneas extracts. Sources:
//!   visibility-filtering/rules/action_kind.rs  (ActionKind, Filled, Effect, Bucket, Defaults)
//!   visibility-filtering/rules/engine.rs:120-232  (Folded, fold_from, finish)
//!   visibility-filtering/rules/engine.rs:371-399  (PostPolicy::fold_post)
//!   visibility-filtering/hydration/hydrator.rs:774-780  (must_have, has_must_have)
//!   visibility-filtering/rules/engine.rs:234-321  (Decision, step, finish)
//!   visibility-filtering/rules/rule_spec/observed.rs:46-70  (Observer, NoTrace)
//!   visibility-filtering/rules/rule_spec.rs:514-524  (Truth, resolves_true)
//!   visibility-filtering/models/verdict.rs:40-47,140-158,198-222,364-373
//!     (Notice::kind, Withholding::kind, Decided, LimitedEngagement, Evaluation)
//!
//! Function bodies are copied verbatim except where marked REWRITE. Payload
//! types (drop reasons, notices, ...) and rule names are stand-ins: the Lean
//! model treats them as abstract, and the engine only moves them around.
#![allow(dead_code)]

// ---- stand-ins -------------------------------------------------------------

/// `hydration::Hydrators`: a bitset of hydrators.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub struct Hydrators(pub u64);

impl Hydrators {
    pub const fn empty() -> Self {
        Self(0)
    }
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }
    pub const fn intersection(self, other: Self) -> Self {
        Self(self.0 & other.0)
    }

    pub(crate) const fn must_have(self) -> Self {
        self.intersection(MUST_HAVE)
    }

    pub(crate) const fn has_must_have(self) -> bool {
        !self.must_have().is_empty()
    }
}

/// `MUST_HAVE` (hydrator.rs:744-754): the hydrators that are not best-effort.
/// Upstream computes it from the hydrator list; the proofs never inspect it.
pub const MUST_HAVE: Hydrators = Hydrators(0x0000_0000_ffff_ffff);

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct RuleId(pub u32);

/// A rule's `&'static str` name. Names are only copied into verdicts, never
/// inspected, and Aeneas cannot extract a `&'static str` inside a borrowed
/// slice, so they are an opaque `Copy` stand-in.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Name(pub u32);

/// `Withholding` with its two variants, so `kind` can be copied; the reasons
/// themselves are stand-ins.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Withholding {
    Drop(u32),
    Tombstone(u32),
}

impl Withholding {
    pub(crate) const fn kind(&self) -> ActionKind {
        match self {
            Self::Drop(_) => ActionKind::Drop,
            Self::Tombstone(_) => ActionKind::Tombstone,
        }
    }
}

/// `Notice` with its two variants (`Appealable` is a struct variant upstream).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Notice {
    SoftIntervention(u32),
    Appealable(u32),
}

impl Notice {
    pub(crate) const fn kind(&self) -> ActionKind {
        match self {
            Self::SoftIntervention(_) => ActionKind::SoftIntervention,
            Self::Appealable(_) => ActionKind::Appealable,
        }
    }
}
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct LabelInterstitial(pub u32);
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct MediaRestriction(pub u32);
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct LimitedEngagementReason(pub u32);

// ---- rule_spec.rs ----------------------------------------------------------

// Derives that `step` does not use are dropped (Aeneas would emit them as axioms).
#[derive(Clone, Copy)]
pub enum Truth {
    True,
    False,
    Unknown { default: bool, failed: Hydrators },
}

impl Truth {
    pub fn resolves_true(self) -> bool {
        // REWRITE: `matches!(self, Truth::True | Truth::Unknown { default: true, .. })`
        match self {
            Truth::True => true,
            Truth::Unknown { default, .. } => default,
            Truth::False => false,
        }
    }
}

#[derive(Clone, Copy)]
pub enum Contribution {
    Withholding(Withholding),
    Media(MediaRestriction),
    Engagement(LimitedEngagementReason),
    Notice(Notice),
    LabelInterstitial(LabelInterstitial),
}

// ---- models/verdict.rs -----------------------------------------------------

#[derive(Clone)]
pub struct Decided<T> {
    pub value: T,
    pub id: RuleId,
    pub by: Name,
}

#[derive(Clone)]
pub struct LimitedEngagement {
    first: LimitedEngagementReason,
    rest: Vec<LimitedEngagementReason>,
}

impl LimitedEngagement {
    pub fn new(reason: LimitedEngagementReason) -> Self {
        Self {
            first: reason,
            rest: Vec::new(),
        }
    }

    pub fn add(&mut self, reason: LimitedEngagementReason) -> bool {
        // REWRITE: `!self.reasons().any(|held| held == reason)`, where
        // `reasons()` is `once(self.first).chain(self.rest.iter().copied())`.
        let mut added = self.first != reason;
        let mut i = 0;
        while i < self.rest.len() {
            if self.rest[i] == reason {
                added = false;
            }
            i += 1;
        }
        if added {
            self.rest.push(reason);
        }
        added
    }
}

pub enum Verdict {
    Withheld(Decided<Withholding>),
    Fosnr(Decided<Notice>),
    Shown {
        label_interstitial: Option<Decided<LabelInterstitial>>,
        media: Option<Decided<MediaRestriction>>,
        engagement: Option<Decided<LimitedEngagement>>,
    },
}

// ---- action_kind.rs --------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ActionKind {
    Appealable,
    Drop,
    Tombstone,
    LabelInterstitial,
    MediaRestriction,
    SoftIntervention,
    LimitedEngagement,
}

#[derive(Clone, Copy)]
pub struct Filled {
    pub label_interstitial: bool,
    pub media: bool,
    pub engagement: bool,
}

impl ActionKind {
    pub const fn severity(self) -> u8 {
        match self {
            Self::Appealable => 18,
            Self::Drop => 17,
            Self::Tombstone => 16,
            Self::LabelInterstitial => 11,
            Self::MediaRestriction => 10,
            Self::SoftIntervention => 8,
            Self::LimitedEngagement => 6,
        }
    }

    pub const fn kept_by(self, filled: Filled) -> Option<Effect> {
        match self {
            Self::LabelInterstitial if filled.label_interstitial => {
                Some(Effect::KeptEarlierLabelInterstitial)
            }
            Self::MediaRestriction if filled.media => Some(Effect::KeptEarlierMedia),
            Self::SoftIntervention if filled.label_interstitial => {
                Some(Effect::KeptEarlierLabelInterstitial)
            }
            Self::SoftIntervention if filled.media => Some(Effect::KeptEarlierMediaInsteadOfFosnr),
            Self::Appealable
            | Self::Drop
            | Self::Tombstone
            | Self::LabelInterstitial
            | Self::MediaRestriction
            | Self::SoftIntervention
            | Self::LimitedEngagement => None,
        }
    }

    pub const fn admits_defaults(self, filled: Filled) -> bool {
        let own_slot_filled = match self {
            Self::LabelInterstitial => filled.label_interstitial,
            Self::MediaRestriction => filled.media,
            Self::LimitedEngagement => filled.engagement,
            Self::Appealable | Self::Drop | Self::Tombstone | Self::SoftIntervention => false,
        };
        !own_slot_filled && self.kept_by(filled).is_none()
    }

    pub const fn bucket(self) -> Bucket {
        match self {
            Self::Appealable | Self::Drop | Self::Tombstone => Bucket::Withholding,
            Self::LabelInterstitial | Self::MediaRestriction | Self::SoftIntervention => {
                Bucket::Media
            }
            Self::LimitedEngagement => Bucket::Engagement,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Effect {
    DidNotApply,
    Decided,
    AfterTerminal,
    FilledMedia,
    KeptEarlierMedia,
    KeptEarlierMediaInsteadOfFosnr,
    FilledLabelInterstitial,
    KeptEarlierLabelInterstitial,
    FilledEngagement,
    AddedEngagementReason,
    DuplicateEngagementReason,
    SkippedByExperiment,
}

impl Effect {
    pub const fn changes_verdict(self) -> bool {
        match self {
            Self::Decided
            | Self::FilledMedia
            | Self::FilledLabelInterstitial
            | Self::FilledEngagement
            | Self::AddedEngagementReason => true,
            Self::DidNotApply
            | Self::AfterTerminal
            | Self::KeptEarlierMedia
            | Self::KeptEarlierMediaInsteadOfFosnr
            | Self::KeptEarlierLabelInterstitial
            | Self::DuplicateEngagementReason
            | Self::SkippedByExperiment => false,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum Bucket {
    Withholding = 0,
    Media = 1,
    Engagement = 2,
}

#[derive(Clone, Copy, Default)]
pub struct Defaults([Hydrators; 3]);

impl Defaults {
    pub fn get(self, bucket: Bucket) -> Hydrators {
        self.0[bucket as usize]
    }

    pub fn admit(&mut self, bucket: Bucket, reads: Hydrators) {
        self.0[bucket as usize] = self.0[bucket as usize].union(reads);
    }

    pub fn relied_on_by(self, verdict: &Verdict) -> Self {
        let keep = match verdict {
            Verdict::Withheld(decided) => decided.value.kind().bucket(),
            Verdict::Fosnr(decided) => decided.value.kind().bucket(),
            Verdict::Shown { .. } => return self,
        };
        let mut retained = Self::default();
        // REWRITE: `for bucket in [Bucket::Withholding, Bucket::Media, Bucket::Engagement]`,
        // iterated by index; `bucket <= keep` compares discriminants, as the
        // derived `PartialOrd` does.
        let buckets = [Bucket::Withholding, Bucket::Media, Bucket::Engagement];
        let mut i = 0;
        while i < 3 {
            let bucket = buckets[i];
            if bucket as u8 <= keep as u8 {
                retained.admit(bucket, self.get(bucket));
            }
            i += 1;
        }
        retained
    }

    pub fn all(self) -> Hydrators {
        self.0[0].union(self.0[1]).union(self.0[2])
    }
}

// ---- experiments, observer: stand-ins ----------------------------------------

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Experiment(pub u32);

/// `ExperimentSet` as the fold sees it through `context.experiments()`
/// (rules/experiment.rs:118-126): which experiments apply to this request, and
/// the exposures recorded so far. REWRITE: upstream records exposures in an
/// atomic bitset; here they are a log.
pub struct Experiments {
    pub on: Vec<Experiment>,
    pub exposed: Vec<Experiment>,
}

impl Experiments {
    pub fn applies(&self, experiment: Experiment) -> bool {
        let mut found = false;
        let mut i = 0;
        while i < self.on.len() {
            if self.on[i] == experiment {
                found = true;
            }
            i += 1;
        }
        found
    }

    pub fn expose(&mut self, experiment: Experiment) {
        self.exposed.push(experiment);
    }
}

/// `observed::Observer`, reduced to what `fold_from` uses.
pub trait Observer {
    const TOTAL: bool;
    fn row(&mut self, by: Name, truth: Truth, effect: Effect, kind: ActionKind,
           defaults_admitted: Hydrators, diagnostic: Option<Option<Contribution>>);
    fn retained(&mut self, defaults: Defaults);
}

/// `observed::NoTrace` (observed.rs:46-70): the observer serving uses.
pub struct NoTrace;

impl Observer for NoTrace {
    const TOTAL: bool = false;
    fn row(&mut self, _: Name, _: Truth, _: Effect, _: ActionKind, _: Hydrators,
           _: Option<Option<Contribution>>) {}
    fn retained(&mut self, _: Defaults) {}
}

/// A wired rule, with its evaluation in this request precomputed: `truth` is
/// `observed::evaluate_rule(rule, context, ..).0` and `complete` is
/// `action.complete(context).0`. Both are pure functions of the rule and the
/// request, so the fold may read them as fields.
#[derive(Clone, Copy)]
pub struct Rule {
    pub id: RuleId,
    pub kind: ActionKind,
    pub truth: Truth,
    pub complete: Option<Contribution>,
}

// ---- engine.rs -------------------------------------------------------------

/// The condition under which `fold_from` completes a rule's action
/// (engine.rs:150-152).
fn completes(total: bool, truth: Truth, after: bool, kind: ActionKind, filled: Filled) -> bool {
    truth.resolves_true() && (total || (!after && kind.kept_by(filled).is_none()))
}

/// `experiment.is_some_and(|experiment| !context.experiments().applies(experiment))`
/// (engine.rs:158-159).
fn skipped(experiment: Option<Experiment>, experiments: &Experiments) -> bool {
    match experiment {
        Some(experiment) => !experiments.applies(experiment),
        None => false,
    }
}

/// `discarded.as_mut().unwrap_or(&mut decision).step(..)` where `discarded` is
/// `skipped.then(|| decision.clone())` (engine.rs:160-163): step a throwaway
/// copy when the rule's experiment does not apply. Aeneas cannot extract
/// `as_mut().unwrap_or(&mut ..)`, so it is written as a branch.
fn step_on(
    decision: &mut Decision,
    skipped: bool,
    id: RuleId,
    by: Name,
    kind: ActionKind,
    truth: Truth,
    contribution: Option<Contribution>,
) -> (Option<Verdict>, Effect, Hydrators) {
    if skipped {
        let mut discarded = decision.clone();
        discarded.step(id, by, kind, truth, contribution)
    } else {
        decision.step(id, by, kind, truth, contribution)
    }
}

/// `cond.then(|| action.complete(context))`, with the completion precomputed.
fn completed_if(cond: bool, complete: Option<Contribution>) -> Option<Option<Contribution>> {
    cond.then(|| complete)
}

fn is_false(truth: Truth) -> bool {
    match truth {
        Truth::False => true,
        Truth::True | Truth::Unknown { .. } => false,
    }
}

/// REWRITE: `#[derive(Clone)]` for `Decision`, expanded by hand: Aeneas has no model of
/// `Option::clone`, so the `Option` layer is a `match`.
fn clone_option<T: Clone>(o: &Option<T>) -> Option<T> {
    match o {
        Some(v) => Some(v.clone()),
        None => None,
    }
}

impl Decision {
    pub fn clone(&self) -> Decision {
        Decision {
            label_interstitial: clone_option(&self.label_interstitial),
            media: clone_option(&self.media),
            engagement: clone_option(&self.engagement),
            defaults: self.defaults,
        }
    }
}

pub struct Folded {
    pub decision: Decision,
    pub terminal: Option<Verdict>,
}

/// REWRITE: `#[derive(Default)]` for `Folded`, expanded by hand: Aeneas has no model of
/// `Option::default`.
impl Default for Folded {
    fn default() -> Self {
        Folded {
            decision: Decision::default(),
            terminal: None,
        }
    }
}

/// `fold_from` (engine.rs:126-198). REWRITE: Aeneas cannot merge branches
/// inside this loop while `experiments` and `observer` are mutably borrowed, so
/// every value-producing branch of the loop body is moved into a helper
/// (`advance`, `settle`, ...), each a verbatim piece of the original body.
pub fn fold_from<O: Observer>(
    rules: &[(Name, Rule, Option<Experiment>)],
    experiments: &mut Experiments,
    observer: &mut O,
    Folded {
        mut decision,
        mut terminal,
    }: Folded,
) -> Folded {
    // REWRITE: `for (by, rule, experiment) in rules`, iterated by index.
    let mut i = 0;
    while i < rules.len() {
        let (by, rule, experiment) = rules[i];
        i += 1;
        let after = terminal.is_some();
        if after && !O::TOTAL {
            break;
        }
        // REWRITE: `let (truth, root) = observed::evaluate_rule(rule, context, observer, after);`
        let truth = rule.truth;
        // REWRITE: `truth == Truth::False`, matched in a helper.
        if !O::TOTAL && is_false(truth) {
            continue;
        }
        // `.then(|| action.complete(context))` is `completed_if`; the pure
        // `decision.filled()` is evaluated eagerly.
        let completed =
            completed_if(completes(O::TOTAL, truth, after, rule.kind, decision.filled()), rule.complete);
        let diagnostic = diagnostic_of(O::TOTAL, completed);
        let (effect, defaults_admitted) = advance(
            after, completed, by, rule, experiment, experiments, &mut decision, &mut terminal,
        );
        // REWRITE: the trace `root` argument is dropped.
        observer.row(by, truth, effect, rule.kind, defaults_admitted, diagnostic);
    }
    Folded { decision, terminal }
}

/// `let diagnostic = if O::TOTAL { completed.clone() } else { None };` (engine.rs:153).
fn diagnostic_of(total: bool, completed: Option<Option<Contribution>>) -> Option<Option<Contribution>> {
    if total { completed } else { None }
}

/// `completed.and_then(|(contribution, _)| contribution)` (engine.rs:158).
fn flatten(completed: Option<Option<Contribution>>) -> Option<Contribution> {
    match completed {
        Some(contribution) => contribution,
        None => None,
    }
}

/// `effect.changes_verdict() || !admitted.is_empty()` (engine.rs:166).
fn exposes(effect: Effect, admitted: Hydrators) -> bool {
    effect.changes_verdict() || !admitted.is_empty()
}

/// `if let Some(experiment) = *experiment && exposes { .. expose(experiment) }`
/// (engine.rs:167-172).
fn expose_if(experiments: &mut Experiments, experiment: Option<Experiment>, exposes: bool) {
    match experiment {
        Some(experiment) => {
            if exposes {
                experiments.expose(experiment);
            }
        }
        None => {}
    }
}

/// `if exposes { Effect::SkippedByExperiment } else { effect }` (engine.rs:174-178).
fn skipped_effect(exposes: bool, effect: Effect) -> Effect {
    if exposes { Effect::SkippedByExperiment } else { effect }
}

/// The tail of the `else` branch (engine.rs:173-185).
fn settle(
    skipped: bool,
    exposes: bool,
    effect: Effect,
    admitted: Hydrators,
    selected: Option<Verdict>,
    terminal: &mut Option<Verdict>,
) -> (Effect, Hydrators) {
    if skipped {
        return (skipped_effect(exposes, effect), Hydrators::empty());
    }
    match selected {
        Some(verdict) => {
            *terminal = Some(verdict);
            (effect, admitted)
        }
        None => (effect, admitted),
    }
}

/// `let (effect, defaults_admitted) = if after { .. } else { .. };`
/// (engine.rs:154-186).
fn advance(
    after: bool,
    completed: Option<Option<Contribution>>,
    by: Name,
    rule: Rule,
    experiment: Option<Experiment>,
    experiments: &mut Experiments,
    decision: &mut Decision,
    terminal: &mut Option<Verdict>,
) -> (Effect, Hydrators) {
    if after {
        return (Effect::AfterTerminal, Hydrators::empty());
    }
    let contribution = flatten(completed);
    // REWRITE: `experiment.is_some_and(|experiment| !context.experiments().applies(experiment))`
    let skipped = skipped(experiment, experiments);
    // REWRITE: `discarded.as_mut().unwrap_or(&mut decision).step(..)`; see `step_on`.
    let (selected, effect, admitted) =
        step_on(decision, skipped, rule.id, by, rule.kind, rule.truth, contribution);
    let exposes = exposes(effect, admitted);
    expose_if(experiments, experiment, exposes);
    settle(skipped, exposes, effect, admitted, selected, terminal)
}

/// `fold_from` as serving runs it (`Policy::evaluate`, engine.rs:113-115).
pub fn fold_fast(
    rules: &[(Name, Rule, Option<Experiment>)],
    experiments: &mut Experiments,
    start: Folded,
) -> Folded {
    fold_from(rules, experiments, &mut NoTrace, start)
}

pub enum Evaluation {
    Complete {
        verdict: Verdict,
        fail_open_defaults: Hydrators,
    },
    Partial {
        verdict: Verdict,
        fail_open_defaults: Hydrators,
    },
}

/// `finish` (engine.rs:200-232). REWRITE: the two `debug_assert!`s are dropped.
pub fn finish<O: Observer>(
    Folded { decision, terminal }: Folded,
    failed: Hydrators,
    observer: &mut O,
) -> Evaluation {
    let admitted = decision.defaults;
    let verdict = match terminal {
        Some(verdict) => verdict,
        None => decision.finish(),
    };
    let defaults = admitted.relied_on_by(&verdict);
    observer.retained(defaults);
    let fail_open_defaults = defaults.all();
    if failed.has_must_have() {
        Evaluation::Partial {
            verdict,
            fail_open_defaults,
        }
    } else {
        Evaluation::Complete {
            verdict,
            fail_open_defaults,
        }
    }
}

/// `PostPolicy::fold_post` (engine.rs:371-399). The rule lists are the user
/// and post policies' `rules`, already in `gated` order; `failed` is
/// `post_ctx.failed()`. REWRITE: the contexts are dropped, since each rule's
/// truth is precomputed.
pub fn fold_post<O: Observer>(
    user: &[(Name, Rule, Option<Experiment>)],
    post: &[(Name, Rule, Option<Experiment>)],
    experiments: &mut Experiments,
    failed: Hydrators,
    observer: &mut O,
) -> Evaluation {
    let user = fold_from(user, experiments, observer, Folded::default());
    let folded = if user.terminal.is_some() && !O::TOTAL {
        user
    } else {
        fold_from(post, experiments, observer, user)
    };
    finish(folded, failed, observer)
}

/// `fold_post` as serving runs it.
pub fn fold_post_fast(
    user: &[(Name, Rule, Option<Experiment>)],
    post: &[(Name, Rule, Option<Experiment>)],
    experiments: &mut Experiments,
    failed: Hydrators,
) -> Evaluation {
    fold_post(user, post, experiments, failed, &mut NoTrace)
}

/// The first statement of `Decision::step` after `filled` (engine.rs:261-264).
fn reads(truth: Truth, kind: ActionKind, filled: Filled) -> Hydrators {
    match truth {
        Truth::Unknown { failed, .. } if kind.admits_defaults(filled) => failed,
        Truth::Unknown { .. } | Truth::True | Truth::False => Hydrators::empty(),
    }
}

pub struct Decision {
    label_interstitial: Option<Decided<LabelInterstitial>>,
    media: Option<Decided<MediaRestriction>>,
    engagement: Option<Decided<LimitedEngagement>>,
    defaults: Defaults,
}

/// REWRITE: `#[derive(Default)]` for `Decision`, expanded by hand (see `Folded`).
impl Default for Decision {
    fn default() -> Self {
        Decision {
            label_interstitial: None,
            media: None,
            engagement: None,
            defaults: Defaults::default(),
        }
    }
}

impl Decision {
    pub fn filled(&self) -> Filled {
        Filled {
            label_interstitial: self.label_interstitial.is_some(),
            media: self.media.is_some(),
            engagement: self.engagement.is_some(),
        }
    }

    pub fn step(
        &mut self,
        id: RuleId,
        by: Name,
        kind: ActionKind,
        truth: Truth,
        contribution: Option<Contribution>,
    ) -> (Option<Verdict>, Effect, Hydrators) {
        let filled = self.filled();
        // REWRITE: the `let reads = match truth { .. }` is moved into `reads`,
        // unchanged, because Aeneas cannot join its branches while `self` is
        // mutably borrowed.
        let reads = reads(truth, kind, filled);
        self.defaults.admit(kind.bucket(), reads);
        if !truth.resolves_true() {
            return (None, Effect::DidNotApply, reads);
        }
        if let Some(effect) = kind.kept_by(filled) {
            return (None, effect, reads);
        }
        let (terminal, effect) = match contribution {
            None => (None, Effect::DidNotApply),
            Some(Contribution::Withholding(value)) => (
                Some(Verdict::Withheld(Decided { value, id, by })),
                Effect::Decided,
            ),
            Some(Contribution::Notice(value)) => (
                Some(Verdict::Fosnr(Decided { value, id, by })),
                Effect::Decided,
            ),
            Some(Contribution::LabelInterstitial(value)) => {
                self.label_interstitial = Some(Decided { value, id, by });
                (None, Effect::FilledLabelInterstitial)
            }
            Some(Contribution::Media(value)) => {
                self.media = Some(Decided { value, id, by });
                (None, Effect::FilledMedia)
            }
            Some(Contribution::Engagement(reason)) => {
                let effect = match &mut self.engagement {
                    None => {
                        self.engagement = Some(Decided {
                            value: LimitedEngagement::new(reason),
                            id,
                            by,
                        });
                        Effect::FilledEngagement
                    }
                    Some(limit) => {
                        if limit.value.add(reason) {
                            Effect::AddedEngagementReason
                        } else {
                            Effect::DuplicateEngagementReason
                        }
                    }
                };
                (None, effect)
            }
        };
        (terminal, effect, reads)
    }

    pub fn finish(self) -> Verdict {
        Verdict::Shown {
            label_interstitial: self.label_interstitial,
            media: self.media,
            engagement: self.engagement,
        }
    }
}
