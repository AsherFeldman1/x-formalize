//! The two muted-keyword filters of xai-org/x-algorithm's home-mixer, at 0045f53,
//! cut down to what Aeneas extracts. Sources:
//!   home-mixer/filters/viewer_muted_keyword_filter.rs:20-54  (For You)
//!   home-mixer/filters/following_viewer_muted_keyword_filter.rs:19-64  (Following)
//!   home-mixer/models/candidate.rs:60,118,122  (the candidate's text fields)
//! Wiring: phoenix_candidate_pipeline.rs:490 (For You) and
//! reverse_chron_posts_pipeline.rs:152,157 (Following).
//!
//! The matcher (`xai_post_text`) is not published, so it is a trait here: the
//! theorems hold for every matcher. Both filters keep a candidate iff the
//! closure passed to `FilterResult::partition` returns true; that closure is
//! `for_you_keeps` / `following_keeps` below. Bodies are copied verbatim
//! except where marked REWRITE.
#![allow(dead_code)]

/// REWRITE: `String` / `&str`; the filters only ask whether a text is empty.
pub trait Text {
    fn is_empty(&self) -> bool;
}

/// REWRITE: `MatchTweetGroup` built from the viewer's muted keywords, with
/// `matches(text)` standing for `matcher.matches(&tokenizer.tokenize(text))`.
pub trait Matcher<T> {
    fn ascii_prefilter_can_reject(&self) -> bool;
    fn may_match_ascii_text(&self, text: &T) -> bool;
    fn matches(&self, text: &T) -> bool;
}

/// The fields of `PostCandidate` the filters read. REWRITE: `ancestor_texts`
/// is a `HashMap<u64, String>`; the filter only iterates its values.
pub struct PostCandidate<T> {
    pub tweet_text: T,
    pub quoted_tweet_text: Option<T>,
    pub ancestor_texts: Vec<(u64, T)>,
}

/// `ViewerMutedKeywordFilter::filter` (For You), per candidate.
/// REWRITE: `muted_keywords.is_empty()` is passed in as `no_mutes`.
pub fn for_you_keeps<T: Text, M: Matcher<T>>(
    no_mutes: bool,
    matcher: &M,
    candidate: &PostCandidate<T>,
) -> bool {
    if no_mutes {
        return true;
    }
    let use_ascii_prefilter = matcher.ascii_prefilter_can_reject();
    let text = &candidate.tweet_text;
    if use_ascii_prefilter && !matcher.may_match_ascii_text(text) {
        return true;
    }
    !matcher.matches(text)
}

/// The closure of `candidate_matches`' `.filter(..).any(..)`, for one text.
fn text_matches<T: Text, M: Matcher<T>>(matcher: &M, use_ascii_prefilter: bool, text: &T) -> bool {
    if text.is_empty() {
        return false;
    }
    if use_ascii_prefilter && !matcher.may_match_ascii_text(text) {
        return false;
    }
    matcher.matches(text)
}

/// REWRITE: `.chain(candidate.ancestor_texts.values()...).any(..)` as index recursion.
fn ancestors_match<T: Text, M: Matcher<T>>(
    matcher: &M,
    use_ascii_prefilter: bool,
    ancestors: &Vec<(u64, T)>,
    i: usize,
) -> bool {
    if i >= ancestors.len() {
        return false;
    }
    text_matches(matcher, use_ascii_prefilter, &ancestors[i].1)
        || ancestors_match(matcher, use_ascii_prefilter, ancestors, i + 1)
}

/// `candidate_matches` (following_viewer_muted_keyword_filter.rs:48-64).
/// REWRITE: the iterator chain over own, quoted and ancestor texts as `||`.
pub fn candidate_matches<T: Text, M: Matcher<T>>(
    candidate: &PostCandidate<T>,
    matcher: &M,
    use_ascii_prefilter: bool,
) -> bool {
    text_matches(matcher, use_ascii_prefilter, &candidate.tweet_text)
        || (match &candidate.quoted_tweet_text {
            Some(q) => text_matches(matcher, use_ascii_prefilter, q),
            None => false,
        })
        || ancestors_match(matcher, use_ascii_prefilter, &candidate.ancestor_texts, 0)
}

/// `FollowingViewerMutedKeywordFilter::filter` (Following), per candidate.
/// REWRITE: `muted_keywords.is_empty()` is passed in as `no_mutes`.
pub fn following_keeps<T: Text, M: Matcher<T>>(
    no_mutes: bool,
    matcher: &M,
    candidate: &PostCandidate<T>,
) -> bool {
    if no_mutes {
        return true;
    }
    let use_ascii_prefilter = matcher.ascii_prefilter_can_reject();
    !candidate_matches(candidate, matcher, use_ascii_prefilter)
}
