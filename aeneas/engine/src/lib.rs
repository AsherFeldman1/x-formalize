//! The core of xai-org/x-algorithm's visibility rule engine, at 0045f53, cut
//! down to what Aeneas extracts. Sources:
//!   visibility-filtering/rules/action_kind.rs:6-138
//!     (ActionKind, Filled, severity, suppressed_by, admits_defaults, bucket,
//!     Bucket, Defaults)
//!   visibility-filtering/rules/engine.rs:31-39  (Wired, Policy)
//!   visibility-filtering/rules/engine.rs:199-336  (Folded, step_gated, fold_from, finish)
//!   visibility-filtering/rules/engine.rs:338-430  (StepOutcome, Decision, step, finish)
//!   visibility-filtering/rules/engine.rs:501-550  (PostPolicy::fold_post)
//!   visibility-filtering/rules/rule_spec/compiled.rs:87-93,123-139  (RuleGuard)
//!   visibility-filtering/hydration/hydrator.rs:803-809  (must_have, has_must_have)
//!   visibility-filtering/rules/rule_spec.rs:431-437,517-527  (Contribution, Truth)
//!   visibility-filtering/models/verdict.rs:21-46,140-153,202-230,367-379
//!     (Verdict, Notice::kind, Decided, Withholding::kind, LimitedEngagement,
//!     Evaluation)
//!
//! Function bodies are copied verbatim except where marked REWRITE. Payload
//! types (drop reasons, notices, ...) and rule names are stand-ins: the Lean
//! model treats them as abstract, and the engine only moves them around.
//! Rule conditions are not extracted: each rule carries its truth in this
//! request, and each guard the answer of `rejects_labels`.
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

/// `MUST_HAVE` (hydrator.rs:762-772): the hydrators that are not best-effort.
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

// Derives that the fold does not use are dropped (Aeneas would emit them as axioms).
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

    pub const fn suppressed_by(self, filled: Filled) -> bool {
        match self {
            Self::LabelInterstitial => filled.label_interstitial,
            Self::MediaRestriction => filled.media,
            Self::SoftIntervention => filled.label_interstitial || filled.media,
            Self::Appealable | Self::Drop | Self::Tombstone | Self::LimitedEngagement => false,
        }
    }

    pub const fn admits_defaults(self, filled: Filled) -> bool {
        let own_slot_filled = match self {
            Self::LabelInterstitial => filled.label_interstitial,
            Self::MediaRestriction => filled.media,
            Self::LimitedEngagement => filled.engagement,
            Self::Appealable | Self::Drop | Self::Tombstone | Self::SoftIntervention => false,
        };
        !own_slot_filled && !self.suppressed_by(filled)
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
pub enum Bucket {
    Withholding,
    Media,
    Engagement,
}

#[derive(Clone, Copy, Default)]
pub struct Defaults {
    withholding: Hydrators,
    media: Hydrators,
    engagement: Hydrators,
}

impl Defaults {
    pub fn admit(&mut self, bucket: Bucket, reads: Hydrators) {
        // REWRITE: `let slot = match bucket { .. => &mut self.withholding, .. };
        // *slot = slot.union(reads);`, with the update written in each arm.
        match bucket {
            Bucket::Withholding => self.withholding = self.withholding.union(reads),
            Bucket::Media => self.media = self.media.union(reads),
            Bucket::Engagement => self.engagement = self.engagement.union(reads),
        }
    }

    pub fn relied_on_by(self, verdict: &Verdict) -> Hydrators {
        let keep = match verdict {
            Verdict::Withheld(decided) => decided.value.kind().bucket(),
            Verdict::Fosnr(decided) => decided.value.kind().bucket(),
            Verdict::Shown { .. } => Bucket::Engagement,
        };
        match keep {
            Bucket::Withholding => self.withholding,
            Bucket::Media => self.withholding.union(self.media),
            Bucket::Engagement => self.withholding.union(self.media).union(self.engagement),
        }
    }
}

// ---- experiments: stand-in -------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Experiment(pub u32);

/// `RequestExperiments` as the fold sees it through `context.experiments()`
/// (rules/experiment.rs:118-126): which experiments apply to this request, and
/// the exposures recorded so far. REWRITE: upstream decides `applies` from the
/// experiment's shape and records exposures in an atomic bitset; here the
/// experiments that apply are a list and exposures are a log.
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

// ---- rules: stand-ins ------------------------------------------------------

/// A rule, with its evaluation in this request precomputed: `truth` is
/// `observed::evaluate_rule(rule, context)` and `complete` is
/// `rule.action.complete(context)`. Both are pure functions of the rule and the
/// request, so the fold may read them as fields.
#[derive(Clone, Copy)]
pub struct Rule {
    pub id: RuleId,
    pub truth: Truth,
    pub complete: Option<Contribution>,
}

/// `RuleGuard` (compiled.rs:87-93). The two required labels are replaced by
/// the answer `rejects_labels` gives in this request.
#[derive(Clone, Copy)]
pub struct RuleGuard {
    pub requirements: Hydrators,
    pub kind: ActionKind,
    pub exact: bool,
    pub rejects: bool,
}

impl RuleGuard {
    /// `rejects_labels(author, post)` (compiled.rs:123-139), precomputed.
    pub fn rejects_labels(&self) -> bool {
        self.rejects
    }
}

pub type Wired = (Name, Rule, Option<Experiment>);

/// `Policy` (engine.rs:33-39), without the fields only startup reads
/// (`used_facts`, `hydrators`).
pub struct Policy {
    pub rules: Vec<(Wired, RuleGuard)>,
    pub hot_masks: Vec<(u64, u64)>,
    pub has_experiments: bool,
}

// ---- engine.rs -------------------------------------------------------------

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

/// `experiment.is_some_and(|experiment| !context.experiments().applies(experiment))`
/// (engine.rs:215-216).
fn skipped(experiment: Option<Experiment>, experiments: &Experiments) -> bool {
    match experiment {
        Some(experiment) => !experiments.applies(experiment),
        None => false,
    }
}

/// `discarded.as_mut().unwrap_or(&mut self.decision).step(..)` where `discarded`
/// is `skipped.then(|| self.decision.clone())` (engine.rs:217-224): step a
/// throwaway copy when the rule's experiment does not apply. Aeneas cannot
/// extract `as_mut().unwrap_or(&mut ..)`, so it is written as a branch.
fn step_on(
    decision: &mut Decision,
    skipped: bool,
    id: RuleId,
    by: Name,
    kind: ActionKind,
    truth: Truth,
    contribution: Option<Contribution>,
) -> StepOutcome {
    if skipped {
        let mut discarded = decision.clone();
        discarded.step(id, by, kind, truth, contribution)
    } else {
        decision.step(id, by, kind, truth, contribution)
    }
}

/// `if let Some(experiment) = experiment && outcome.changed { .. expose(experiment) }`
/// (engine.rs:225-229).
fn expose_if(experiments: &mut Experiments, experiment: Option<Experiment>, changed: bool) {
    match experiment {
        Some(experiment) => {
            if changed {
                experiments.expose(experiment);
            }
        }
        None => {}
    }
}

/// `if !skipped && let Some(verdict) = outcome.terminal { self.terminal = Some(verdict); }`
/// (engine.rs:230-232), returning the new `terminal`.
fn settle(skipped: bool, selected: Option<Verdict>, terminal: Option<Verdict>) -> Option<Verdict> {
    if skipped {
        return terminal;
    }
    match selected {
        Some(verdict) => Some(verdict),
        None => terminal,
    }
}

/// `Folded::step_gated` (engine.rs:206-232). REWRITE: `context.experiments()`
/// is the `experiments` argument, and `self` is passed by value and returned.
fn step_gated(
    Folded {
        mut decision,
        terminal,
    }: Folded,
    experiments: &mut Experiments,
    wired: Wired,
    kind: ActionKind,
    truth: Truth,
    contribution: Option<Contribution>,
) -> Folded {
    let (by, rule, experiment) = wired;
    let skipped = skipped(experiment, experiments);
    let outcome = step_on(&mut decision, skipped, rule.id, by, kind, truth, contribution);
    expose_if(experiments, experiment, outcome.changed);
    let terminal = settle(skipped, outcome.terminal, terminal);
    Folded { decision, terminal }
}

fn is_false(truth: Truth) -> bool {
    match truth {
        Truth::False => true,
        Truth::True | Truth::Unknown { .. } => false,
    }
}

/// `((facts ^ expected) & mask) != 0`: the request's facts contradict the
/// guard's (engine.rs:247, 260).
fn mismatched(facts: u64, mask: u64, expected: u64) -> bool {
    ((facts ^ expected) & mask) != 0
}

/// The two `continue` conditions after the rule is fetched (engine.rs:254-264).
fn skips(no_failures: bool, inputs_ok: bool, facts: u64, mask: u64, expected: u64,
         guard: RuleGuard, filled: Filled) -> bool {
    if no_failures {
        guard.kind.suppressed_by(filled) || guard.rejects_labels()
    } else {
        inputs_ok && (mismatched(facts, mask, expected) || guard.rejects_labels())
    }
}

/// `if guard.exact && inputs_ok { Truth::True } else { observed::evaluate_rule(rule, context) }`
/// (engine.rs:265-269).
fn rule_truth(exact: bool, inputs_ok: bool, rule: Rule) -> Truth {
    if exact && inputs_ok { Truth::True } else { rule.truth }
}

/// `cond.then(|| rule.action.complete(context)).flatten()` (engine.rs:273-276),
/// with the completion precomputed.
fn completed_if(cond: bool, complete: Option<Contribution>) -> Option<Contribution> {
    if cond { complete } else { None }
}

/// The last statement of the loop body (engine.rs:277-287).
fn step_rule(
    no_experiments: bool,
    folded: Folded,
    experiments: &mut Experiments,
    wired: Wired,
    kind: ActionKind,
    truth: Truth,
    contribution: Option<Contribution>,
) -> Folded {
    if no_experiments {
        let Folded {
            mut decision,
            terminal,
        } = folded;
        let (by, rule, _) = wired;
        let outcome = decision.step(rule.id, by, kind, truth, contribution);
        let terminal = settle(false, outcome.terminal, terminal);
        Folded { decision, terminal }
    } else {
        step_gated(folded, experiments, wired, kind, truth, contribution)
    }
}

/// `fold_from` (engine.rs:236-290). REWRITE: the context is replaced by what
/// the fold reads from it: `failed`, `experiments`, and each rule's
/// precomputed truth, completion and label check. The loop iterates by index
/// instead of over `hot_masks.iter().enumerate()`, and `policy.rules.get(index)`
/// is a bounds check and an index. Value-producing branches of the body are
/// moved into helpers (`skips`, `rule_truth`, `step_rule`, ...), each a
/// verbatim piece of the original, because Aeneas cannot merge them while
/// `experiments` is mutably borrowed.
pub fn fold_from(
    policy: &Policy,
    failed: Hydrators,
    experiments: &mut Experiments,
    facts: u64,
    mut folded: Folded,
) -> Folded {
    let no_failures = failed.is_empty();
    let no_experiments = !policy.has_experiments;
    let mut index = 0;
    while index < policy.hot_masks.len() {
        let (mask, expected) = policy.hot_masks[index];
        let i = index;
        index += 1;
        if folded.terminal.is_some() {
            break;
        }
        if no_failures && mismatched(facts, mask, expected) {
            continue;
        }
        if i >= policy.rules.len() {
            break;
        }
        let (wired, guard) = policy.rules[i];
        let inputs_ok = no_failures || failed.intersection(guard.requirements).is_empty();
        if skips(no_failures, inputs_ok, facts, mask, expected, guard, folded.decision.filled()) {
            continue;
        }
        let truth = rule_truth(guard.exact, inputs_ok, wired.1);
        if is_false(truth) {
            continue;
        }
        let contribution = completed_if(
            truth.resolves_true() && !guard.kind.suppressed_by(folded.decision.filled()),
            wired.1.complete,
        );
        folded = step_rule(no_experiments, folded, experiments, wired, guard.kind, truth, contribution);
    }
    folded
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

/// `finish` (engine.rs:310-336). REWRITE: the two `debug_assert!`s are dropped.
pub fn finish(Folded { decision, terminal }: Folded, failed: Hydrators) -> Evaluation {
    let admitted = decision.defaults;
    let verdict = match terminal {
        Some(verdict) => verdict,
        None => decision.finish(),
    };
    let fail_open_defaults = admitted.relied_on_by(&verdict);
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

/// `PostPolicy::fold_post` (engine.rs:501-550). REWRITE: the two contexts are
/// replaced by what the folds read from them (`user_failed`, `post_failed`,
/// `experiments`), and the facts by `user_facts` and `post_facts`, which
/// upstream computes from the request.
pub fn fold_post(
    user: &Policy,
    post: &Policy,
    experiments: &mut Experiments,
    user_failed: Hydrators,
    post_failed: Hydrators,
    user_facts: u64,
    post_facts: u64,
) -> Evaluation {
    let user = fold_user(user, experiments, user_failed, user_facts);
    let folded = if user.terminal.is_some() {
        user
    } else {
        fold_from(post, post_failed, experiments, post_facts, user)
    };
    finish(folded, post_failed)
}

/// `let user = if self.user.rules.is_empty() { Folded::default() } else { .. }`
/// (engine.rs:509-528).
fn fold_user(user: &Policy, experiments: &mut Experiments, failed: Hydrators, facts: u64) -> Folded {
    if user.rules.is_empty() {
        Folded::default()
    } else {
        fold_from(user, failed, experiments, facts, Folded::default())
    }
}

struct StepOutcome {
    terminal: Option<Verdict>,
    changed: bool,
}

pub struct Decision {
    label_interstitial: Option<Decided<LabelInterstitial>>,
    media: Option<Decided<MediaRestriction>>,
    engagement: Option<Decided<LimitedEngagement>>,
    defaults: Defaults,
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

/// The admission at the top of `Decision::step` (engine.rs:371-376), returning
/// the new `changed`. REWRITE: moved into a function because Aeneas cannot
/// join its branches while `self` is mutably borrowed.
fn admit_unknown(defaults: &mut Defaults, truth: Truth, kind: ActionKind, filled: Filled) -> bool {
    let mut changed = false;
    if let Truth::Unknown { failed, .. } = truth
        && kind.admits_defaults(filled)
    {
        defaults.admit(kind.bucket(), failed);
        changed = !failed.is_empty();
    }
    changed
}

impl Decision {
    pub fn filled(&self) -> Filled {
        Filled {
            label_interstitial: self.label_interstitial.is_some(),
            media: self.media.is_some(),
            engagement: self.engagement.is_some(),
        }
    }

    fn step(
        &mut self,
        id: RuleId,
        by: Name,
        kind: ActionKind,
        truth: Truth,
        contribution: Option<Contribution>,
    ) -> StepOutcome {
        let filled = self.filled();
        // REWRITE: the admission is `admit_unknown`, unchanged.
        let mut changed = admit_unknown(&mut self.defaults, truth, kind, filled);
        if !truth.resolves_true() || kind.suppressed_by(filled) {
            return StepOutcome {
                terminal: None,
                changed,
            };
        }
        let terminal = match contribution {
            None => None,
            Some(Contribution::Withholding(value)) => {
                changed = true;
                Some(Verdict::Withheld(Decided { value, id, by }))
            }
            Some(Contribution::Notice(value)) => {
                changed = true;
                Some(Verdict::Fosnr(Decided { value, id, by }))
            }
            Some(Contribution::LabelInterstitial(value)) => {
                self.label_interstitial = Some(Decided { value, id, by });
                changed = true;
                None
            }
            Some(Contribution::Media(value)) => {
                self.media = Some(Decided { value, id, by });
                changed = true;
                None
            }
            Some(Contribution::Engagement(reason)) => {
                match &mut self.engagement {
                    None => {
                        self.engagement = Some(Decided {
                            value: LimitedEngagement::new(reason),
                            id,
                            by,
                        });
                        changed = true;
                    }
                    Some(limit) => {
                        changed |= limit.value.add(reason);
                    }
                }
                None
            }
        };
        StepOutcome { terminal, changed }
    }

    pub fn finish(self) -> Verdict {
        Verdict::Shown {
            label_interstitial: self.label_interstitial,
            media: self.media,
            engagement: self.engagement,
        }
    }
}
