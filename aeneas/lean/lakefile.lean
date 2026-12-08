import Lake
open Lake DSL

-- The Aeneas Lean library at the commit whose `aeneas` binary produced VfEngine/.
require aeneas from git
  "https://github.com/AeneasVerif/aeneas.git" @ "0a8562fa5bf989a4ecfd7d89af51f6b70509142b" / "backends/lean"
-- The hand-written model and its theorems.
require «x-formalize» from "../.."

package «vf-engine» where

@[default_target] lean_lib «VfEngine» {}
