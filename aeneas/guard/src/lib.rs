//! The rule-guard compiler of xai-org/x-algorithm's visibility filter, at 0045f53,
//! cut down to what Aeneas extracts. Sources:
//!   visibility-filtering/rules/rule_spec/compiled.rs:11-84  (fact bits)
//!   visibility-filtering/rules/rule_spec/compiled.rs:96-121  (RuleGuard::compile)
//!   visibility-filtering/rules/rule_spec/compiled.rs:142-433  (GuardAcc, compile_cond, compile_leaf)
//!   visibility-filtering/rules/rule_spec/rule.rs:22-29,68-72  (RuleCond, NamedCond)
//!   visibility-filtering/rules/rule_spec/predicates.rs:19-128  (Predicate, UserLeaf, PostLeaf)
//!
//! Function bodies are copied verbatim except where marked REWRITE. Label and
//! country payloads are stand-ins: the compiler only copies and compares them.
#![allow(dead_code)]

// ---- stand-ins -------------------------------------------------------------

/// `xai_safety_label_store::types::SafetyLabelType`, a thrift enum (an `i32`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct SafetyLabelType(pub i32);

/// The `&'static str` country code of `UserLeaf::RequestCountryIs`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Country(pub u32);

/// `xai_core_entities::entities::ConversationControlArm`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct ConversationControlArm(pub u32);

// ---- payload enums, verbatim (params.rs:42-47, models/viewer.rs:286-303,418-422,
// models/author.rs:20-37; RuleSwitch::TestOn is #[cfg(test)]) ---------------

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CountryList {
    NsfwGating,
    AgeVerification,
    Tombstone,
    LocalRegulations,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum VerifyBlurSupport {
    Unsupported,
    IosNeedsUpdate,
    AndroidNeedsUpdate,
    Supported,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ClientSwitch {
    ModernBlur,
    StaleTweetLimits,
    CommunityViewerRemovedLimits,
    GoreBlurIgnoresSettings,
    FosnrRules,
    FosnrFallbackDrops,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum RuleSwitch {
    RegulatedGoodsGambling,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum AuthorLabel {
    NsfwHighRecall,
    NsfwHighPrecision,
    NsfwNearPerfect,
    NsfwAvatarImage,
    NsfwBannerImage,
    SpamHighRecall,
    AbusiveHighRecall,
    Compromised,
    ReadOnly,
    ImpersonationHighPrecision,
    DoNotAmplify,
    NotGraduated,
    AgathaSpamTopUser,
    EngagementSpammer,
    BlinkWorst,
    DownrankSpamReply,
}

// ---- conditions ------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Predicate {
    User(UserLeaf),
    Post(PostLeaf),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum UserLeaf {
    ViewerLoggedOut,
    IsQuotedInnerTweet,
    IsSourceTweet,
    RequestCountryIn(CountryList),
    RequestCountryIs(Country),
    ClientVerifyBlurSupportIs(VerifyBlurSupport),
    ClientHas(ClientSwitch),
    RuleSwitchEnabled(RuleSwitch),

    ViewerUnderage,
    ViewerNoStatedAge,
    ViewerAllowsSensitiveMedia,
    ViewerAccountOrRequestCountryIn(CountryList),
    ViewerHasVerifiedBadge,
    ViewerReadOnly,
    ViewerIsSuspended,
    ViewerIsDeactivated,
    ViewerHasUqfEnabled,
    ViewerMentionFilterIsFollowing,
    ViewerHasBlinkLabel,
    ViewerFiltersNoConfirmedEmail,
    ViewerFiltersNoConfirmedPhone,
    ViewerFiltersDefaultProfileImage,
    ViewerFiltersNewUsers,
    ViewerFiltersNotFollowedBy,

    ViewerIsAuthor,
    IsSelfQuote,
    AuthorIsSuspended,
    AuthorIsDeactivated,
    AuthorIsErased,
    AuthorIsOffboarded,
    AuthorIsProtected,
    AuthorIsNsfwUser,
    AuthorIsNsfwAdmin,
    AuthorHasLabel(AuthorLabel),
    AuthorHasDefaultProfileImage,
    AuthorIsNewAccount,
    AuthorHasConfirmedEmail,
    AuthorHasVerifiedPhone,

    ViewerFollowsAuthor,
    ViewerBlocksAuthor,
    ViewerMutesAuthor,
    ViewerIsBlockedByAuthor,
    AuthorFollowsViewer,

    AuthorBlocksOuterAuthor,
    OuterAuthorFollowsAuthor,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PostLeaf {
    TweetCreatedAfter(u64),
    TweetIsRetweet,
    TweetHasLabel(SafetyLabelType),

    TweetNsfwUserFlag,
    TweetNsfwAdminFlag,
    TweetHasDmcaMedia,
    TweetLegalTakedownInRequestCountry,
    TweetLocalLawsTakedownInRequestCountry,
    TweetMediaGeoRestrictedInRequestCountry,
    TweetIsNullcast,
    TweetIsCommunityTweet,
    TweetHasExclusiveContent,
    TweetIsTrustedFriendsTweet,
    TweetHasArticle,
    TweetHasNarrowcastPlace,
    ViewerIsConversationAuthor,

    TweetHasConversationControl(ConversationControlArm),
    ViewerIsConversationRootAuthor,
    ViewerIsInvitedToConversation,

    TweetCommunityTweetIsHidden,
    TweetCommunityTweetAuthorIsRemoved,
    ViewerIsCommunityModerator,
    ViewerIsRemovedFromCommunity,

    TweetArticleIsPublished,
    ReactedToPostHasLabel(SafetyLabelType),
    ReactedToAuthorIsProtected,

    TweetHasMedia,
    TweetIsSupersededEdit,
    ViewerAgeVerified,
    ViewerSuperFollowsAuthor,
    ViewerIsInConversationRootAuthorNetwork,
    ViewerIsBlockedByConversationRootAuthor,
    ViewerHasMatchingMutedKeyword,
    ViewerHasMatchingMutedKeywordExcludingFollowed,
    ViewerIsInAllowedCountry,
    ViewerMutesRetweetsFromAuthor,
    ViewerIsFollowedByConversationRootAuthor,
    ViewerFollowsConversationRootAuthor,
    ViewerSuperFollowsConversationRootAuthor,
    ViewerIsTrustedFriendsListMemberOrOwner,
    ViewerIsOutsideNarrowcastPlace,
}

/// REWRITE: `RuleCond` owns its children (`Vec`, `Box`) instead of borrowing
/// `&'static` slices, and `Named` keeps only the condition (`NamedCond::name`
/// is a label for traces).
pub enum RuleCond {
    Leaf(Predicate),
    All(Vec<RuleCond>),
    Any(Vec<RuleCond>),
    Not(Box<RuleCond>),
    Named(Box<RuleCond>),
}

// ---- the compiler ----------------------------------------------------------

const fn bit(index: u32) -> u64 {
    1u64 << index
}

const VIEWER_LOGGED_OUT: u64 = bit(0);
const VIEWER_UNDERAGE: u64 = bit(1);
const VIEWER_NO_STATED_AGE: u64 = bit(2);
const VIEWER_ALLOWS_SENSITIVE: u64 = bit(3);
const VIEWER_AGE_VERIFIED: u64 = bit(4);
const VIEWER_READ_ONLY: u64 = bit(5);
const VIEWER_IS_SUSPENDED: u64 = bit(6);
const VIEWER_IS_DEACTIVATED: u64 = bit(7);
const VIEWER_HAS_UQF: u64 = bit(8);
const VIEWER_MENTION_FOLLOWING: u64 = bit(9);
const VIEWER_HAS_VERIFIED_BADGE: u64 = bit(10);
const CLIENT_MODERN_BLUR: u64 = bit(11);
const CLIENT_FOSNR_RULES: u64 = bit(12);
const CLIENT_FOSNR_FALLBACK: u64 = bit(13);
const CLIENT_GORE_IGNORES_SETTINGS: u64 = bit(14);
const CLIENT_STALE_LIMITS: u64 = bit(15);
const CLIENT_COMMUNITY_REMOVED_LIMITS: u64 = bit(16);
const VERIFY_BLUR_SUPPORTED: u64 = bit(17);
const VERIFY_BLUR_UNSUPPORTED: u64 = bit(18);
const VERIFY_BLUR_IOS: u64 = bit(19);
const VERIFY_BLUR_ANDROID: u64 = bit(20);
const COUNTRY_AGE_VERIFICATION: u64 = bit(21);
const COUNTRY_TOMBSTONE: u64 = bit(22);
const COUNTRY_LOCAL_REGS: u64 = bit(23);
const COUNTRY_NSFW_GATING: u64 = bit(24);
const SWITCH_GAMBLING: u64 = bit(25);
const VIEWER_HAS_NOTIF_FILTERS: u64 = bit(26);

const REQUEST_FACT_MASK: u64 = (1u64 << 27) - 1;

const VIEWER_IS_AUTHOR: u64 = bit(27);
const VIEWER_FOLLOWS_AUTHOR: u64 = bit(28);
const VIEWER_BLOCKS_AUTHOR: u64 = bit(29);
const VIEWER_MUTES_AUTHOR: u64 = bit(30);
const VIEWER_BLOCKED_BY_AUTHOR: u64 = bit(31);
const AUTHOR_FOLLOWS_VIEWER: u64 = bit(32);
const AUTHOR_SUSPENDED: u64 = bit(33);
const AUTHOR_DEACTIVATED: u64 = bit(34);
const AUTHOR_ERASED: u64 = bit(35);
const AUTHOR_OFFBOARDED: u64 = bit(36);
const AUTHOR_PROTECTED: u64 = bit(37);
const AUTHOR_NSFW_USER: u64 = bit(38);
const AUTHOR_NSFW_ADMIN: u64 = bit(39);
const AUTHOR_HAS_ANY_LABEL: u64 = bit(40);
const AUTHOR_HAS_ANY_LABEL_OR_NSFW: u64 = bit(41);

const POST_HAS_ANY_LABEL: u64 = bit(42);
const POST_HAS_MEDIA: u64 = bit(43);
const POST_NSFW_USER: u64 = bit(44);
const POST_NSFW_ADMIN: u64 = bit(45);
const ANY_NSFW_FLAG: u64 = bit(46);
const POST_HAS_NSFW_LABEL_OR_FLAG: u64 = bit(47);
const POST_IS_RETWEET: u64 = bit(48);
const POST_IS_COMMUNITY: u64 = bit(49);
const POST_HAS_EXCLUSIVE: u64 = bit(50);
const POST_IS_TRUSTED_FRIENDS: u64 = bit(51);
const POST_HAS_ARTICLE: u64 = bit(52);
const POST_HAS_NARROWCAST: u64 = bit(53);
const POST_HAS_CONVO_CONTROL: u64 = bit(54);
const POST_IS_SUPERSEDED_EDIT: u64 = bit(55);
const POST_HAS_TAKEDOWN: u64 = bit(56);
const POST_HAS_DMCA_MEDIA: u64 = bit(57);
const POST_HAS_GEO_MEDIA: u64 = bit(58);
const POST_IS_NULLCAST: u64 = bit(59);
const POST_HAS_REACTED_TO_LABEL: u64 = bit(60);
const POST_REACTED_TO_PROTECTED: u64 = bit(61);
const POST_ROOT_BLOCKS_VIEWER: u64 = bit(62);
const IS_QUOTED_INNER: u64 = bit(63);

const POST_FACT_MASK: u64 = !((1u64 << 42) - 1) & !IS_QUOTED_INNER;

#[derive(Clone, Copy)]
struct GuardAcc {
    must_hold: u64,
    must_not_hold: u64,
    required_tweet_label: Option<SafetyLabelType>,
    required_author_label: Option<AuthorLabel>,
    unsatisfiable: bool,
    exact: bool,
}

impl GuardAcc {
    const TAUTOLOGY: Self = Self {
        must_hold: 0,
        must_not_hold: 0,
        required_tweet_label: None,
        required_author_label: None,
        unsatisfiable: false,
        exact: true,
    };

    const UNSATISFIABLE: Self = Self {
        must_hold: 0,
        must_not_hold: 0,
        required_tweet_label: None,
        required_author_label: None,
        unsatisfiable: true,
        exact: false,
    };

    fn and(self, other: Self) -> Self {
        if self.unsatisfiable || other.unsatisfiable {
            return Self::UNSATISFIABLE;
        }
        let tweet_conflict = self.required_tweet_label.is_some()
            && other.required_tweet_label.is_some()
            && self.required_tweet_label != other.required_tweet_label;
        let author_conflict = self.required_author_label.is_some()
            && other.required_author_label.is_some()
            && self.required_author_label != other.required_author_label;
        Self {
            must_hold: self.must_hold | other.must_hold,
            must_not_hold: self.must_not_hold | other.must_not_hold,
            required_tweet_label: self.required_tweet_label.or(other.required_tweet_label),
            required_author_label: self.required_author_label.or(other.required_author_label),
            unsatisfiable: false,
            exact: self.exact && other.exact && !tweet_conflict && !author_conflict,
        }
    }

    fn or(self, other: Self) -> Self {
        if self.unsatisfiable {
            return other;
        }
        if other.unsatisfiable {
            return self;
        }
        Self {
            must_hold: self.must_hold & other.must_hold,
            must_not_hold: self.must_not_hold & other.must_not_hold,
            required_tweet_label: if self.required_tweet_label == other.required_tweet_label {
                self.required_tweet_label
            } else {
                None
            },
            required_author_label: if self.required_author_label == other.required_author_label {
                self.required_author_label
            } else {
                None
            },
            unsatisfiable: false,
            exact: false,
        }
    }
}

/// REWRITE: the folds of `compile_cond` (compiled.rs:217-239) as recursion over
/// an index, and its match guards as `if`s. Each `fold(init, |acc, &c|
/// acc.and(compile_cond(c, p)))` is `and_fold(children, 0, p, init)`, and the
/// `or` folds likewise.
fn compile_cond(condition: &RuleCond, positive: bool) -> GuardAcc {
    match condition {
        RuleCond::Leaf(predicate) => compile_leaf(*predicate, positive),
        RuleCond::Not(child) => compile_cond(child, !positive),
        RuleCond::Named(named) => compile_cond(named, positive),
        RuleCond::All(children) => {
            if positive {
                and_fold(children, 0, true, GuardAcc::TAUTOLOGY)
            } else {
                or_fold(children, 0, false, GuardAcc::UNSATISFIABLE)
            }
        }
        RuleCond::Any(children) => {
            if !positive {
                and_fold(children, 0, false, GuardAcc::TAUTOLOGY)
            } else {
                or_fold(children, 0, true, GuardAcc::UNSATISFIABLE)
            }
        }
    }
}

fn and_fold(children: &Vec<RuleCond>, i: usize, positive: bool, acc: GuardAcc) -> GuardAcc {
    if i < children.len() {
        let acc = acc.and(compile_cond(&children[i], positive));
        and_fold(children, i + 1, positive, acc)
    } else {
        acc
    }
}

fn or_fold(children: &Vec<RuleCond>, i: usize, positive: bool, acc: GuardAcc) -> GuardAcc {
    if i < children.len() {
        let acc = acc.or(compile_cond(&children[i], positive));
        or_fold(children, i + 1, positive, acc)
    } else {
        acc
    }
}

/// REWRITE: the `match` at the top of `compile_leaf` (compiled.rs:242-413), as its own
/// function. The `RuleSwitch::TestOn` arm is `#[cfg(test)]` and dropped.
fn leaf_bits(
    predicate: Predicate,
) -> (u64, u64, Option<SafetyLabelType>, Option<AuthorLabel>) {
    match predicate {
        Predicate::User(leaf) => match leaf {
            UserLeaf::ViewerLoggedOut => (VIEWER_LOGGED_OUT, 0, None, None),
            UserLeaf::IsQuotedInnerTweet => (IS_QUOTED_INNER, 0, None, None),
            UserLeaf::RequestCountryIn(CountryList::AgeVerification) => {
                (COUNTRY_AGE_VERIFICATION, 0, None, None)
            }
            UserLeaf::RequestCountryIn(CountryList::Tombstone) => {
                (COUNTRY_TOMBSTONE, 0, None, None)
            }
            UserLeaf::RequestCountryIn(CountryList::LocalRegulations) => {
                (COUNTRY_LOCAL_REGS, 0, None, None)
            }
            UserLeaf::RequestCountryIn(CountryList::NsfwGating) => (0, 0, None, None),
            UserLeaf::ClientVerifyBlurSupportIs(VerifyBlurSupport::Supported) => {
                (VERIFY_BLUR_SUPPORTED, 0, None, None)
            }
            UserLeaf::ClientVerifyBlurSupportIs(VerifyBlurSupport::Unsupported) => {
                (VERIFY_BLUR_UNSUPPORTED, 0, None, None)
            }
            UserLeaf::ClientVerifyBlurSupportIs(VerifyBlurSupport::IosNeedsUpdate) => {
                (VERIFY_BLUR_IOS, 0, None, None)
            }
            UserLeaf::ClientVerifyBlurSupportIs(VerifyBlurSupport::AndroidNeedsUpdate) => {
                (VERIFY_BLUR_ANDROID, 0, None, None)
            }
            UserLeaf::ClientHas(ClientSwitch::ModernBlur) => (CLIENT_MODERN_BLUR, 0, None, None),
            UserLeaf::ClientHas(ClientSwitch::FosnrRules) => (CLIENT_FOSNR_RULES, 0, None, None),
            UserLeaf::ClientHas(ClientSwitch::FosnrFallbackDrops) => {
                (CLIENT_FOSNR_FALLBACK, 0, None, None)
            }
            UserLeaf::ClientHas(ClientSwitch::GoreBlurIgnoresSettings) => {
                (CLIENT_GORE_IGNORES_SETTINGS, 0, None, None)
            }
            UserLeaf::ClientHas(ClientSwitch::StaleTweetLimits) => {
                (CLIENT_STALE_LIMITS, 0, None, None)
            }
            UserLeaf::ClientHas(ClientSwitch::CommunityViewerRemovedLimits) => {
                (CLIENT_COMMUNITY_REMOVED_LIMITS, 0, None, None)
            }
            UserLeaf::RuleSwitchEnabled(RuleSwitch::RegulatedGoodsGambling) => {
                (SWITCH_GAMBLING, 0, None, None)
            }
            UserLeaf::ViewerUnderage => (VIEWER_UNDERAGE, 0, None, None),
            UserLeaf::ViewerNoStatedAge => (VIEWER_NO_STATED_AGE, 0, None, None),
            UserLeaf::ViewerAllowsSensitiveMedia => (VIEWER_ALLOWS_SENSITIVE, 0, None, None),
            UserLeaf::ViewerAccountOrRequestCountryIn(CountryList::NsfwGating) => {
                (COUNTRY_NSFW_GATING, 0, None, None)
            }
            UserLeaf::ViewerAccountOrRequestCountryIn(
                CountryList::AgeVerification
                | CountryList::Tombstone
                | CountryList::LocalRegulations,
            ) => (0, 0, None, None),
            UserLeaf::ViewerHasVerifiedBadge => (VIEWER_HAS_VERIFIED_BADGE, 0, None, None),
            UserLeaf::ViewerReadOnly => (VIEWER_READ_ONLY, 0, None, None),
            UserLeaf::ViewerIsSuspended => (VIEWER_IS_SUSPENDED, 0, None, None),
            UserLeaf::ViewerIsDeactivated => (VIEWER_IS_DEACTIVATED, 0, None, None),
            UserLeaf::ViewerHasUqfEnabled => (VIEWER_HAS_UQF, 0, None, None),
            UserLeaf::ViewerMentionFilterIsFollowing => (VIEWER_MENTION_FOLLOWING, 0, None, None),
            UserLeaf::ViewerFiltersNoConfirmedEmail
            | UserLeaf::ViewerFiltersNoConfirmedPhone
            | UserLeaf::ViewerFiltersDefaultProfileImage
            | UserLeaf::ViewerFiltersNewUsers
            | UserLeaf::ViewerFiltersNotFollowedBy => (0, VIEWER_HAS_NOTIF_FILTERS, None, None),
            UserLeaf::ViewerIsAuthor => (VIEWER_IS_AUTHOR, 0, None, None),
            UserLeaf::AuthorIsSuspended => (AUTHOR_SUSPENDED, 0, None, None),
            UserLeaf::AuthorIsDeactivated => (AUTHOR_DEACTIVATED, 0, None, None),
            UserLeaf::AuthorIsErased => (AUTHOR_ERASED, 0, None, None),
            UserLeaf::AuthorIsOffboarded => (AUTHOR_OFFBOARDED, 0, None, None),
            UserLeaf::AuthorIsProtected => (AUTHOR_PROTECTED, 0, None, None),
            UserLeaf::AuthorIsNsfwUser => (
                AUTHOR_NSFW_USER,
                ANY_NSFW_FLAG | AUTHOR_HAS_ANY_LABEL_OR_NSFW,
                None,
                None,
            ),
            UserLeaf::AuthorIsNsfwAdmin => (
                AUTHOR_NSFW_ADMIN,
                ANY_NSFW_FLAG | AUTHOR_HAS_ANY_LABEL_OR_NSFW,
                None,
                None,
            ),
            UserLeaf::AuthorHasLabel(label) => (
                0,
                AUTHOR_HAS_ANY_LABEL | AUTHOR_HAS_ANY_LABEL_OR_NSFW,
                None,
                Some(label),
            ),
            UserLeaf::ViewerFollowsAuthor => (VIEWER_FOLLOWS_AUTHOR, 0, None, None),
            UserLeaf::ViewerBlocksAuthor => (VIEWER_BLOCKS_AUTHOR, 0, None, None),
            UserLeaf::ViewerMutesAuthor => (VIEWER_MUTES_AUTHOR, 0, None, None),
            UserLeaf::ViewerIsBlockedByAuthor => (VIEWER_BLOCKED_BY_AUTHOR, 0, None, None),
            UserLeaf::AuthorFollowsViewer => (AUTHOR_FOLLOWS_VIEWER, 0, None, None),
            UserLeaf::IsSourceTweet
            | UserLeaf::RequestCountryIs(_)
            | UserLeaf::ViewerHasBlinkLabel
            | UserLeaf::IsSelfQuote
            | UserLeaf::AuthorHasDefaultProfileImage
            | UserLeaf::AuthorIsNewAccount
            | UserLeaf::AuthorHasConfirmedEmail
            | UserLeaf::AuthorHasVerifiedPhone
            | UserLeaf::AuthorBlocksOuterAuthor
            | UserLeaf::OuterAuthorFollowsAuthor => (0, 0, None, None),
        },
        Predicate::Post(leaf) => match leaf {
            PostLeaf::TweetIsRetweet => (POST_IS_RETWEET, 0, None, None),
            PostLeaf::TweetHasLabel(label) => (
                0,
                POST_HAS_ANY_LABEL | POST_HAS_NSFW_LABEL_OR_FLAG,
                Some(label),
                None,
            ),
            PostLeaf::TweetNsfwUserFlag => (
                POST_NSFW_USER,
                ANY_NSFW_FLAG | POST_HAS_NSFW_LABEL_OR_FLAG,
                None,
                None,
            ),
            PostLeaf::TweetNsfwAdminFlag => (
                POST_NSFW_ADMIN,
                ANY_NSFW_FLAG | POST_HAS_NSFW_LABEL_OR_FLAG,
                None,
                None,
            ),
            PostLeaf::TweetHasDmcaMedia => (POST_HAS_DMCA_MEDIA, 0, None, None),
            PostLeaf::TweetLegalTakedownInRequestCountry
            | PostLeaf::TweetLocalLawsTakedownInRequestCountry => {
                (0, POST_HAS_TAKEDOWN, None, None)
            }
            PostLeaf::TweetMediaGeoRestrictedInRequestCountry => {
                (0, POST_HAS_GEO_MEDIA, None, None)
            }
            PostLeaf::TweetIsNullcast => (POST_IS_NULLCAST, 0, None, None),
            PostLeaf::TweetIsCommunityTweet => (POST_IS_COMMUNITY, 0, None, None),
            PostLeaf::TweetHasExclusiveContent => (POST_HAS_EXCLUSIVE, 0, None, None),
            PostLeaf::TweetIsTrustedFriendsTweet => (POST_IS_TRUSTED_FRIENDS, 0, None, None),
            PostLeaf::TweetHasArticle => (POST_HAS_ARTICLE, 0, None, None),
            PostLeaf::TweetHasNarrowcastPlace => (POST_HAS_NARROWCAST, 0, None, None),
            PostLeaf::TweetHasConversationControl(_)
            | PostLeaf::ViewerIsConversationRootAuthor
            | PostLeaf::ViewerIsInvitedToConversation => (0, POST_HAS_CONVO_CONTROL, None, None),
            PostLeaf::ReactedToPostHasLabel(_) => (0, POST_HAS_REACTED_TO_LABEL, None, None),
            PostLeaf::ReactedToAuthorIsProtected => (POST_REACTED_TO_PROTECTED, 0, None, None),
            PostLeaf::TweetHasMedia => (POST_HAS_MEDIA, 0, None, None),
            PostLeaf::TweetIsSupersededEdit => (POST_IS_SUPERSEDED_EDIT, 0, None, None),
            PostLeaf::ViewerAgeVerified => (VIEWER_AGE_VERIFIED, 0, None, None),
            PostLeaf::ViewerIsBlockedByConversationRootAuthor => {
                (POST_ROOT_BLOCKS_VIEWER, 0, None, None)
            }
            PostLeaf::TweetCreatedAfter(_)
            | PostLeaf::ViewerIsConversationAuthor
            | PostLeaf::TweetCommunityTweetIsHidden
            | PostLeaf::TweetCommunityTweetAuthorIsRemoved
            | PostLeaf::ViewerIsCommunityModerator
            | PostLeaf::ViewerIsRemovedFromCommunity
            | PostLeaf::TweetArticleIsPublished
            | PostLeaf::ViewerSuperFollowsAuthor
            | PostLeaf::ViewerIsInConversationRootAuthorNetwork
            | PostLeaf::ViewerHasMatchingMutedKeyword
            | PostLeaf::ViewerHasMatchingMutedKeywordExcludingFollowed
            | PostLeaf::ViewerIsInAllowedCountry
            | PostLeaf::ViewerMutesRetweetsFromAuthor
            | PostLeaf::ViewerIsFollowedByConversationRootAuthor
            | PostLeaf::ViewerFollowsConversationRootAuthor
            | PostLeaf::ViewerSuperFollowsConversationRootAuthor
            | PostLeaf::ViewerIsTrustedFriendsListMemberOrOwner
            | PostLeaf::ViewerIsOutsideNarrowcastPlace => (0, 0, None, None),
        },
    }
}

fn compile_leaf(predicate: Predicate, positive: bool) -> GuardAcc {
    let (exact, implied, tweet_label, author_label) = leaf_bits(predicate);
    if positive {
        GuardAcc {
            must_hold: exact | implied,
            must_not_hold: 0,
            required_tweet_label: tweet_label,
            required_author_label: author_label,
            unsatisfiable: false,
            exact: exact != 0 || tweet_label.is_some() || author_label.is_some(),
        }
    } else {
        GuardAcc {
            must_hold: 0,
            must_not_hold: exact,
            required_tweet_label: None,
            required_author_label: None,
            unsatisfiable: false,
            exact: exact != 0,
        }
    }
}

/// The guard `RuleGuard::compile` (compiled.rs:96-121) builds for a rule.
/// REWRITE: takes the rule's two conditions (`rule.audience.condition()`,
/// `rule.when`) and returns `((mask, expected), (tweet label, author label,
/// exact))`; the guard's `requirements` and `kind` are copied from the rule.
pub fn compile_guard(
    audience: &RuleCond,
    when: &RuleCond,
) -> ((u64, u64), (Option<SafetyLabelType>, Option<AuthorLabel>, bool)) {
    let acc = compile_cond(audience, true).and(compile_cond(when, true));
    let (mask, expected, required_tweet_label, required_author_label, exact) =
        if acc.unsatisfiable || (acc.must_hold & acc.must_not_hold) != 0 {
            (0, 0, None, None, false)
        } else {
            (
                acc.must_hold | acc.must_not_hold,
                acc.must_hold,
                acc.required_tweet_label,
                acc.required_author_label,
                acc.exact,
            )
        };
    ((mask, expected), (required_tweet_label, required_author_label, exact))
}
