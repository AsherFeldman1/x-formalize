//! The core of xai-org/x-algorithm's visibility rule engine, at c0101e4, cut
//! down to what Aeneas extracts. Sources:
//!   visibility-filtering/rules/action_kind.rs  (ActionKind, Filled, Effect, Bucket, Defaults)
//!   visibility-filtering/rules/engine.rs:232-320  (Decision, step, finish)
//!   visibility-filtering/rules/rule_spec.rs:514-524  (Truth, resolves_true)
//!   visibility-filtering/models/verdict.rs:140,198-222  (Decided, LimitedEngagement)
//!
//! Function bodies are copied verbatim except where marked REWRITE. Payload
//! types (drop reasons, notices, ...) are stand-ins: the Lean model treats them
//! as abstract, and `step` only moves them around.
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
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct RuleId(pub u32);

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Withholding(pub u32);
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Notice(pub u32);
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
    pub by: &'static str,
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

    pub fn all(self) -> Hydrators {
        self.0[0].union(self.0[1]).union(self.0[2])
    }
}

// ---- engine.rs -------------------------------------------------------------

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
        by: &'static str,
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
