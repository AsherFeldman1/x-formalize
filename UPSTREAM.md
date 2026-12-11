# Upstream pin

Models here are checked against two commits of
[xai-org/x-algorithm](https://github.com/xai-org/x-algorithm):

    c0101e4d732a6dd950a7eddcb428405a01565365   (2026-12-08)   visibility filtering:
                                                              XFormalize/, aeneas/engine
    0045f531483f4797cfba9f326aa1faec5931761d   (2026-12-11)   ranking: aeneas/scoring

Source citations (`path:line`) refer to the pin for their area.
Run `scripts/fetch-upstream.sh` to check them out under `vendor/x-algorithm`
and `vendor/x-algorithm-ranking`.
When moving a pin, re-check every cited range before bumping it here.
