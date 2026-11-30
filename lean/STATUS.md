# LPAC Open Problems — Lean 4 Formalization Status

> **Resume instructions**: Run `cd lean && lake build LPAC && ./scripts/verify.sh --all` to re-verify all 22 comparator targets.

## Toolchain & Architecture
- **Lean / Mathlib**: `v4.36.0` (`lean-toolchain`, `lakefile.toml`)
- **Verification**: `lake comparator` (`comparator/*.json`), permitted axioms: `["propext", "Quot.sound", "Classical.choice"]`
- **Orchestration**: Gemini (design, `Defs/`, `Challenges/`, `Literature/`, Blueprints, `comparator` verification) + parallel `codex exec -m gpt-6.2-sol -c model_reasoning_effort='"high"'` (proof bodies in `Solutions/` and `Shared/`).

## Progress Dashboard (22 / 22 Targets Verified)

| Problem | Scope | External Assumptions | Status | Comparator |
|---|---|---|---|---|
| Phase 0 | Lean v4.36.0 + Mathlib cache + `MATHLIB_MAP.md` + `verify.sh` | — | `[x]` Done | — |
| Problem I & II (Lower) | Common counterexample (`Theorem I.6.1` + `Lemma I.2.1`) | None (0) | `[x]` Complete | **PASS** |
| Problem I (Upper) | `ASC_infty ⇒` small colocalizations coreflective (`Proposition I.4.1`) + slice initiality (`Lemma I.5.1`) | None (0) | `[x]` Complete | **PASS** |
| Problem II | $`\mathrm{WVP}_{\mathrm{cat}} \Rightarrow P_{2a} \Rightarrow P_{2b} \Rightarrow M_\infty`$ (`Theorem II.1.1` & `Proposition I.5.4`) | None (0) | `[x]` Complete | **PASS** |
| Problem III (Counterexample) | Full ZFC counterexample (cocomplete, f.g. strong generator, not co-wellpowered / no small dense subcat) | None (0) | `[x]` Complete | **PASS** |
| Problem III (Positive) | `Lemma III.4.1` + `Corollary III.5.2` + self-contained ZFC `Proposition III.5.3` (1)(2) + `Corollary III.5.5` | None (0) | `[x]` Complete | **PASS** |
| Problem IV (Upper) | $`M_\infty \Rightarrow P_4`$ via `Meas k` partition + `IWins` Shelah labeled trees + extension lemma (`Proposition IV.2.2` & `IV.3.1`) | None (0) | `[x]` Complete | **PASS** |
| Problem IV (Lower) | No uncountable strongly inaccessible $`\Rightarrow \neg P_4`$ via ordinal coding + 5-sort finite quiver (`Lemma IV.4.1` & `Propositions IV.4.2`, `IV.5.1(1)`) | None (0) | `[x]` Complete | **PASS** |
| Problem IV (`Ab`) | Full ZFC theorem in `AddCommGrpCat.{0}` + reflection bound $`\mu^{\aleph_0}`$ (`Proposition IV.6.1`; 0 custom defs) | None (0) | `[x]` Complete | **PASS** |
| Problem V | Freyd solution-set corollary (`Corollary V.1.2`) + $`P_{5b} \Rightarrow P_{5a}`$ in `Ab` (`Theorem V.1.1`; 0 custom defs) | None (0) | `[x]` Complete | **PASS** |
| Problem VI | `Digraph` locally finitely presentable + $`P_6(\mathrm{Digraph}) \Rightarrow \mathrm{VP}`$ (`Theorem VI.1.1`) | None (0) | `[x]` Complete | **PASS** |
| Problem VII | Exact characterization $`P_7 \iff (*)`$ + $`\mathrm{ASC}_\infty \Rightarrow (*) \Rightarrow M_\infty`$ (`Theorem VII.4.1` & `VII.1.1`) | None (0) | `[x]` Complete | **PASS** |
| Problem VIII(a) | Connected spaces in `TopCat.{u}` (replete, products, filtered colimits, not injectivity class) | None (0) | `[x]` Complete | **PASS** |
| Problem VIII(b) | Long circles from `KoubekStiffFamily` (`Theorem VIII.3.3` & `Proposition VIII.4.1`) | `Koubek1974` (`Prop`) | `[x]` Complete | **PASS** |
| Problem VIII(b) (`CompHaus`) | Compact long circles in `CompHaus.{0}` + `VP ⇒` right orthogonality (`Theorem VIII.5.1`; 0 custom defs) | None (0) | `[x]` Complete | **PASS** |
| Problem X | $`\mathrm{WVP}_{\mathrm{cat}} \Rightarrow P_{10}`$ and $`P_{10} \Rightarrow`$ right orthogonality classes in LPAC are reflective (`Theorem X.1.1`) | None (0) | `[x]` Complete | **PASS** |
| Problem XI(a) | Accessible categories are co-wellpowered for extremal/strong epis in ZFC (`Theorem XI.2.1`; 0 custom defs) | None (0) | `[x]` Complete | **PASS** |
| Problem XI(b) | `Lemma XI.2.3` + $`\mathrm{ASC}_\infty \Rightarrow P_{11b}`$ (`Corollary XI.3.3`) + high-rank pure epis are isos (`Corollary XI.4.2`) | None (0) | `[x]` Complete | **PASS** |
| Problem XII | Full ZFC theorem (two-chain finitely accessible category; pure epi not regular mono; 0 custom defs) | None (0) | `[x]` Complete | **PASS** |
| Problem XIII (Presheaf) | Core presheaf theorem (`Theorem XIII.1.2`) | None (0) | `[x]` Complete | **PASS** |
| Problem XIII (Full) | Full ZFC theorem (`Theorem XIII.1.1`: relationalization + DLS + reduction to `Theorem XIII.1.2`) | None (0) | `[x]` Complete | **PASS** |
| Problem XIV (ZFC) | Small-target refutation (`Proposition XIV.1.1`) + common source for any set of large accessible targets (`Proposition XIV.2.1`; 0 custom defs) | None (0) | `[x]` Complete | **PASS** |
| Problem XV ($`\Rightarrow`$) | Two-level poset + countably complete ultraproducts of finitary sketch models | None (0) | `[x]` Complete | **PASS** |

## Scope Complete
All object-level novel theorems across the 16 open problems in `latex/` are formally verified with `lake comparator` (only metamathematical forcing / $V_\alpha$ / Gödel incompleteness results and external cited black boxes remain outside Lean).
