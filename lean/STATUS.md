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
| Problem XII | Full ZFC theorem (two-chain finitely accessible category; pure epi not regular mono; 0 custom defs) | None (0) | `[x]` Complete | **PASS** |
| Problem VIII(a) | Connected spaces in `TopCat.{u}` (replete, products, filtered colimits, not injectivity class) | None (0) | `[x]` Complete | **PASS** |
| Problem III | Full ZFC counterexample (cocomplete, f.g. strong generator, not co-wellpowered / no small dense subcat) | None (0) | `[x]` Complete | **PASS** |
| Problem XV ($\Rightarrow$) | Two-level poset + countably complete ultraproducts of finitary sketch models | None (0) | `[x]` Complete | **PASS** |
| Problem I & II | Common counterexample (`Theorem I.6.1` + `Lemma I.2.1`) | None (0) | `[x]` Complete | **PASS** |
| Problem I (Upper) | `ASC_infty ⇒` small colocalizations coreflective (`Proposition I.4.1`) + slice initiality (`Lemma I.5.1`) | None (0) | `[x]` Complete | **PASS** |
| Problem IV (`Ab`) | Full ZFC theorem in `AddCommGrpCat.{0}` + reflection bound $\mu^{\aleph_0}$ (`Theorem IV.4.1`; 0 custom defs) | None (0) | `[x]` Complete | **PASS** |
| Problem VI | `Digraph` locally finitely presentable + $P_6(\mathrm{Digraph}) \Rightarrow \mathrm{VP}$ (`Theorem VI.1.1`) | None (0) | `[x]` Complete | **PASS** |
| Problem VII | Exact characterization $P_7 \iff (*)$ + $\mathrm{ASC}_\infty \Rightarrow (*) \Rightarrow M_\infty$ (`Theorem VII.4.1` & `VII.1.1`) | None (0) | `[x]` Complete | **PASS** |
| Problem XI(a) | Accessible categories are co-wellpowered for extremal/strong epis in ZFC (`Theorem XI.1.1`; 0 custom defs) | None (0) | `[x]` Complete | **PASS** |
| Problem XIII (Presheaf) | Core presheaf theorem (`Theorem XIII.1.2`) | None (0) | `[x]` Complete | **PASS** |
| Problem XIII (Full) | Full ZFC theorem (`Theorem XIII.1.1`: relationalization + DLS + reduction to `Theorem XIII.1.2`) | None (0) | `[x]` Complete | **PASS** |
| Problem VIII(b) | Long circles from `KoubekStiffFamily` (`Prop` hypothesis) | `Koubek1974` (`Prop`) | `[ ]` Queued (`comparator/pending/problem08b.json`) | Pending |

## Next Action
Queued next: Problem XI(b) (`ASC_infty ⇒ P_{11b}` & higher-rank pure epis), Problem IV (`M_infty ⇒ P_4` via Wilson trees), Problem VIII(b) (long circles from `KoubekStiffFamily`), Problem III positive reflective/axiomatizable results, and Problem XIV small-target ZFC counterexample.
