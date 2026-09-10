# Reconciliation log

Cross-module mismatches to fix once the parallel port lands. Each entry names
the two sides so the fix is mechanical.

## Open

| # | Item | Sides | Fix |
|---|------|-------|-----|
| 1 | `NameId` shape | `concrete/name.rs` assumes `pub struct NameId(pub u64, pub ModuleNameHash)`, constructed in exactly one private fn (`empty_name_id`). `Agda.Syntax.Common` owns the real definition. | One-line edit at the single construction site once `common` lands. |
| 2 | `Suffix` duplicated | `concrete/name.rs` defines `Suffix` locally because `Agda.Utils.Suffix` was not yet ported; the utils port defines `agda_utils::suffix`. | Delete the local copy, re-export from `agda_utils`. Upstream has it in `Agda.Utils.Suffix`, so utils is the correct home. |
| 3 | `pub mod` wiring | Agents that do not own a `mod.rs` report the lines it needs. | Coordinator adds them. |

## Resolved

_(nothing yet)_

## Standing checks before declaring the front end done

* No type is defined in two places. `rg 'pub struct (Name|QName|Suffix|NameId)' crates/` should show one hit each.
* Every module reachable from `lib.rs` compiles, and `scripts/check.sh` reports
  zero errors.
* Sizes asserted in tests match the numbers written in the doc comments.
