import Lake
open Lake DSL

-- The Aeneas Lean library at the commit whose `aeneas` binary produced
-- VfEngine/ and ValueModel/.
require aeneas from git
  "https://github.com/AeneasVerif/aeneas.git" @ "0a8562fa5bf989a4ecfd7d89af51f6b70509142b" / "backends/lean"
-- The hand-written model and its theorems.
require «x-formalize» from "../.."

package «vf-engine» where

@[default_target] lean_lib «VfEngine» {}
-- xai-value-model's scoring, generic over the number type (aeneas/scoring).
@[default_target] lean_lib «ValueModel» {}
-- The visibility filter's rule-guard compiler (aeneas/guard).
@[default_target] lean_lib «Guard» {}
-- home-mixer's two muted-keyword filters (aeneas/mute).
@[default_target] lean_lib «Mute» {}
