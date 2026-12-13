import Lake
open Lake DSL

-- The Aeneas Lean library at the commit whose `aeneas` binary produced
-- the generated files.
require aeneas from git
  "https://github.com/AeneasVerif/aeneas.git" @ "0a8562fa5bf989a4ecfd7d89af51f6b70509142b" / "backends/lean"
-- The hand-written model and its theorems.
require «x-formalize» from "../.."

package «x-formalize-aeneas» where

-- The visibility filter's rule engine (aeneas/vf_engine).
@[default_target] lean_lib «VfEngine» {}
-- xai-value-model's scoring, generic over the number type (aeneas/value_model).
@[default_target] lean_lib «ValueModel» {}
-- The visibility filter's rule-guard compiler (aeneas/guard).
@[default_target] lean_lib «Guard» {}
-- home-mixer's two muted-keyword filters (aeneas/mute).
@[default_target] lean_lib «Mute» {}
