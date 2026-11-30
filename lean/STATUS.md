# LPAC Open Problems — Lean 4 Formalization Status

> **Resume instructions**: Read this file and `MATHLIB_MAP.md` first. Run `cd lean && ./scripts/verify.sh --all` to verify all completed problems, and check `comparator/pending/` for queued challenges.

## Toolchain & Architecture
- **Lean / Mathlib**: `v4.36.0` (`lean-toolchain`, `lakefile.toml`)
- **Verification**: `lake comparator` (`comparator/*.json`), permitted axioms: `["propext", "Quot.sound", "Classical.choice"]`
- **Orchestration**: Gemini (design, `Defs/`, `Challenges/`, `Literature/`, Blueprints, `comparator` verification) + `codex exec -m gpt-6.2-sol -c model_reasoning_effort='"high"'` (proof bodies in `Solutions/` and `Shared/`).

## Progress Dashboard

| Problem | Scope | External Assumptions | Status | Comparator |
|---|---|---|---|---|
| Phase 0 | Lean v4.36.0 + Mathlib cache + `MATHLIB_MAP.md` + `verify.sh` | — | `[x]` Done | — |
| Problem XII | Full ZFC theorem (two-chain finitely accessible category; pure epi not regular mono) | None (0) | `[x]` Complete | **PASS** |
| Problem VIII(a) | Connected spaces in `TopCat.{u}` (replete, products, filtered colimits, not injectivity class) | None (0) | `[x]` Complete | **PASS** |
| Problem III | Full ZFC counterexample (cocomplete, f.g. strong generator, not co-wellpowered / no small dense subcat) | None (0) | `[x]` Complete | **PASS** |
| Problem XV ($\Rightarrow$) | Two-level poset + countably complete ultraproducts of finitary sketch models | None (0) | `[x]` Complete | **PASS** |
| Problem I & II | Common counterexample (`Theorem I.6.1` + `Lemma I.2.1`) | None (0) | `[x]` Complete | **PASS** |
| Problem XIII | Core presheaf theorem (`Theorem XIII.1.2`) | None (0) | `[x]` Complete | **PASS** |
| Problem VIII(b) | Long circles from `KoubekStiffFamily` (`Prop` hypothesis) | `Koubek1974` (`Prop`) | `[ ]` Queued (`comparator/pending/problem08b.json`) | Pending |

## Next Action
Queued next: Problem VIII(b) (long circles from `KoubekStiffFamily`), Problem XIII full reduction (`Theorem XIII.1.1` → `Theorem XIII.1.2`), Problem IV (`Ab` case + `WilsonTrees`), and Problem XIV.
