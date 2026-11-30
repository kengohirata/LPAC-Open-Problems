# LPAC Open Problems — Lean 4 Formalization

Lean 4 (`v4.36.0`) + Mathlib (`v4.36.0`) formalization of the object-level results on the 16 Open Problems from Adámek & Rosický, *Locally Presentable and Accessible Categories* (1994), accompanying the preprint [`hexagon:2611.01442`](https://hexagonmath.org/2611.01442).

## Trust & Verification Architecture

To make auditing as easy and tamper-resistant as possible:

- **`LPAC/Defs/`** — Minimal trusted definitions not already in Mathlib (`Injectivity.lean`, `GeneratedObject.lean`, `Measurable.lean`, `Sketch.lean`, `InfinitaryLogic.lean`, `LargeCardinals.lean`, `Problem07.lean`). Everything else (`IsFinitelyAccessibleCategory`, `IsCardinalLocallyPresentable`, `IsCardinalAccessibleCategory`, `IsCardinalPure`, `IsRegularMono`, `IsStrongGenerator`, `StrongEpi`, `ExtremalEpi`, `MorphismProperty.isLocal`, `MorphismProperty.isColocal`, `TopCat`, `CompHaus`, `AddCommGrpCat`, etc.) is taken directly from Mathlib.
- **`LPAC/Challenges/`** — Frozen theorem statements (`sorry` placeholders only).
- **`LPAC/Solutions/`** & **`LPAC/Shared/`** — Complete proofs with zero `sorry`s and zero custom axioms.
- **`LPAC/Literature/`** — External cited theorems (`Koubek1974.lean`) packaged as explicit `Prop` hypotheses rather than global `axiom`s.
- **`comparator/`** — Per-problem [`lake comparator`](https://github.com/leanprover/lean4) configurations verifying that each solution proves the exact definitional statement in `LPAC/Challenges/` using only Lean's three standard axioms: `["propext", "Quot.sound", "Classical.choice"]`.

## Verified Theorems (22 `lake comparator` Targets — All PASS)

| Problem | Theorem(s) | External `Prop` Hypotheses | `lake comparator` |
|---|---|---|---|
| **Problem I & II (Lower)** | `LPAC.Problem01_02.problem01_02_counterexample` — Common presheaf counterexample (`Theorem I.6.1` + `Lemma I.2.1` in `LPAC/Shared/EndSetEval.lean`) | None | **PASS** |
| **Problem I (Upper)** | `LPAC.Problem01Upper.problem01_asc_upper`, `problem01_slice_initial` — `ASC_infty ⇒` small colocalizations coreflective (`Proposition I.4.1`) + slice initiality (`Lemma I.5.1`) | None | **PASS** |
| **Problem II** | `LPAC.Problem02.problem02_main` — Full chain $`\mathrm{WVP}_{\mathrm{cat}} \Rightarrow P_{2a} \Rightarrow P_{2b} \Rightarrow M_\infty`$ (`Theorem II.1.1` & `Proposition I.5.4`) | Categorical $`\mathrm{WVP}_{\mathrm{cat}}`$ input | **PASS** |
| **Problem III (Counterexample)** | `LPAC.Problem03.problem03_main` — Cocomplete locally small category with a f.g. strong generator, proper class of strong epimorphic quotients of `0`, no essentially small dense subcategory, neither accessible nor locally presentable (`Theorem III.1.1` & `Proposition III.3.1`) | None | **PASS** |
| **Problem III (Positive)** | `LPAC.Problem03Positive.problem03_units_orthogonality`, `problem03_strong_quotients_mod`, `problem03_criterion`, `problem03_axiomatizable` — Reflection units = right orthogonality (`Lemma III.4.1`), strong quotients in `Mod(T)` (`Corollary III.5.2`), self-contained ZFC local presentability criterion (`Proposition III.5.3` (1) & (2)), and axiomatizable case (`Corollary III.5.5`) | None | **PASS** |
| **Problem IV (Upper)** | `LPAC.Problem04Upper.problem04_upper` — $`M_\infty \Rightarrow P_4`$ via partition theorem $`\Theta \to (\omega)^{\lt\omega}_\gamma`$, Shelah's labeled-tree theorem, and presheaf extension lemma (`Proposition IV.2.2` & `IV.3.1`) | None | **PASS** |
| **Problem IV (Lower)** | `LPAC.Problem04Lower.problem04_lower` — No uncountable strongly inaccessible cardinal $`\Rightarrow \neg P_4`$ via ordinal coding and a 5-sort finite quiver (`Lemma IV.4.1` & `Propositions IV.4.2`, `IV.5.1(1)`, `V_ι` / universe form) | None | **PASS** |
| **Problem IV (`Ab`)** | `LPAC.Problem04Ab.problem04_ab` — In ZFC, every limit- and countable-ascending-union-closed full replete subcategory of `AddCommGrpCat.{0}` is reflective with reflection bound $`\le (\max(\aleph_0, \lvert X \rvert))^{\aleph_0}`$ (`Proposition IV.6.1`; 100% Mathlib defs) | None | **PASS** |
| **Problem V** | `LPAC.Problem05.problem05_solution_set`, `problem05_b_implies_a` — Freyd solution-set corollary (`Corollary V.1.2`) and $`P_{5b} \Rightarrow P_{5a}`$ in `AddCommGrpCat.{0}` (`Theorem V.1.1`; 100% Mathlib defs) | None | **PASS** |
| **Problem VI** | `LPAC.Problem06.problem06_main` — `Digraph` is locally finitely presentable and $`P_6(\mathrm{Digraph}) \Rightarrow \mathrm{VP}`$ (`Theorem VI.1.1`) | None | **PASS** |
| **Problem VII** | `LPAC.Problem07.problem07_main` — Exact characterization $`P_7 \iff (*)`$ together with $`\mathrm{ASC}_\infty \Rightarrow (*) \Rightarrow M_\infty`$ (`Theorem VII.4.1` & `Theorem VII.1.1`) | None | **PASS** |
| **Problem VIII(a)** | `LPAC.Problem08a.problem08a_main.{u}` — Connected spaces in `TopCat.{u}` are replete and closed under small products and filtered colimits, yet not an injectivity class (`Proposition VIII.2.1`) | None | **PASS** |
| **Problem VIII(b)** | `LPAC.Problem08b.problem08b_of_koubek` — Limit-closed non-orthogonality class in `TopCat.{0}` via long circles from `KoubekStiffFamily` (`Theorem VIII.3.3` & `Proposition VIII.4.1`) | `KoubekStiffFamily` (Koubek 1974) | **PASS** |
| **Problem VIII(b) (`CompHaus`)** | `LPAC.Problem08CompHaus.problem08_comphaus_of_stiff_compact`, `problem08_comphaus_of_vp` — Compact long circles in `CompHaus.{0}` from any stiff compact Hausdorff family, and `VP ⇒` right-orthogonality characterization (`Theorem VIII.5.1`; 100% Mathlib defs) | Stiff compact family (Rosický–Trnková 1989); `IsLocallyPresentable CompHausᵒᵖ` (Marra–Reggio 2017) + categorical $`\mathrm{VP}`$ | **PASS** |
| **Problem X** | `LPAC.Problem10.problem10_main` — $`\mathrm{WVP}_{\mathrm{cat}} \Rightarrow P_{10}`$ and $`P_{10} \Rightarrow`$ every right orthogonality class in every LPAC is reflective (`Theorem X.1.1`) | Bridges to set-theoretic $`\mathrm{WVP}`$ via AR Thm. 6.22 & Przeździecki 2014 | **PASS** |
| **Problem XI(a)** | `LPAC.Problem11a.problem11a_main.{w, v, u}` — Every accessible category is co-wellpowered for extremal/strong epimorphisms in ZFC (`Theorem XI.2.1` / `Theorem XI.1.1(1)`; 100% Mathlib defs) | None | **PASS** |
| **Problem XI(b)** | `LPAC.Problem11b.problem11b_pure_iff`, `problem11b_asc`, `problem11b_high_rank_pure_epi` — `Lemma XI.2.3`, $`\mathrm{ASC}_\infty \Rightarrow P_{11b}`$ (`Corollary XI.3.3`), and high-rank pure epimorphisms are isomorphisms (`Corollary XI.4.2`) | None | **PASS** |
| **Problem XII** | `LPAC.Problem12.problem12_main` — Small finitely accessible two-chain category with an $`\aleph_0`$-pure epimorphism that is neither invertible nor a regular monomorphism (100% Mathlib defs) | None | **PASS** |
| **Problem XIII (Presheaf)** | `LPAC.Problem13.problem13_presheaf` — Complete $`L_{\chi,\chi}(\Sigma_G)`$-axiomatizable full replete subcategory of $`\widehat{G}`$ is locally $`\kappa`$-presentable (`Theorem XIII.1.2`) | None | **PASS** |
| **Problem XIII (Full)** | `LPAC.Problem13Main.problem13_main` — Every small-complete $`L_{\lambda,\lambda}(\Sigma)`$-axiomatizable full subcategory of a locally presentable category is locally presentable in ZFC (`Theorem XIII.1.1`) | None | **PASS** |
| **Problem XIV (ZFC)** | `LPAC.Problem14.problem14_small_target`, `problem14_set_of_targets` — No large accessible universal source for all accessible categories (`Proposition XIV.1.1`) and common large accessible source for any set of large accessible targets (`Proposition XIV.2.1`; 100% Mathlib defs) | None | **PASS** |
| **Problem XV ($`\Rightarrow`$)** | `LPAC.Problem15.problem15_forward` — Uncountable measurable cardinal implies a small finitely accessible two-level poset not equivalent to models of any finitary sketch (`Theorem XV.1.1` $`\Rightarrow`$) | None | **PASS** |

## Scope Boundaries: External Hypotheses & Unformalized Metamathematics

Every theorem above is machine-checked under Lean's standard three axioms (`propext`, `Quot.sound`, `Classical.choice`) with zero `sorry`s and zero global axioms. To make the exact boundary of verification transparent:

1. **Cited external theorems kept as explicit `Prop` inputs (not yet proved inside Lean)**:
   - **Koubek (1974)** (`LPAC.Literature.Koubek1974.KoubekStiffFamily`): existence of a stiff proper class of nondegenerate connected completely regular Hausdorff spaces (used in `Problem08b`).
   - **Rosický–Trnková (1989), Remarks 2–3**: existence under $`\neg\mathrm{VP}`$ of a stiff proper class of nondegenerate connected compact Hausdorff spaces (explicit input to `problem08_comphaus_of_stiff_compact`).
   - **Marra–Reggio (2017)**: local presentability of $`\mathbf{CompHaus}^{\mathrm{op}}`$ (explicit input to `problem08_comphaus_of_vp`).
   - **Published equivalences for $`\mathrm{VP}/\mathrm{WVP}`$** bridging our categorical principles to the graph/set-theoretic formulations: Adámek–Rosický Theorems 6.22, 6.26, 6.28; Przeździecki (2014), Proposition 6.8 ($`\neg\mathrm{WVP} \Rightarrow`$ nonreflective right orthogonality class in $`\mathbf{Ab}`$); Wilson (2020) ($`\mathrm{WVP} \Leftrightarrow \mathrm{SWVP}`$).
   - *(Note: all combinatorial/categorical theorems previously cited in Problem III (`Di Liberti–Rosický` / AR Thm. 1.70) and Problem IV (`Rowbottom` + `Shelah's labeled-tree theorem` + `Fuchs` structure theorems for $`\mathbf{Ab}`$) were proved directly from scratch inside Lean with zero external hypotheses!)*

2. **Parts of the manuscript intentionally left outside Lean** (because they require formalizing first-order set theory syntax, the Lévy hierarchy, Gödel's $`L[A]`$, forcing, $`V_\alpha`$ elementary embeddings, or Gödel's Second Incompleteness Theorem inside Lean):
   - **Problem I**: $`\Pi_2\text{-}\mathrm{strong}_\infty \Rightarrow P_1`$ (`Proposition I.5.3`, Lévy hierarchy + Bagaria–Wilson $`\mathbf{\Pi}_2\text{-}\mathrm{PRP}`$).
   - **Problem III**: $`\mathrm{VP}`$ reflective case (`Proposition III.4.2`) and $`\Sigma_1 / \Sigma_2 / \Sigma_{n+2}`$ definable cases (`Proposition III.5.4`, BCMR structural reflection).
   - **Problem IV**: parameter-free definability in $`V = L`$ (our `Problem04Lower` proves the exact same 5-sort quiver counterexample in any universe with no uncountable strongly inaccessible cardinal using Lean's choice, corresponding to the $`V_\iota`$ theorem), and the $`V_{\kappa(\omega)}`$ universe bound (`Proposition IV.5.1(2)`).
   - **Problem VII**: relative separation $`P_7 \not\Rightarrow \mathrm{WVP}`$ (`Proposition VII.5.2`, Gödel's Second Incompleteness Theorem + Lévy reflection $`V_\alpha \prec_{\Sigma_n} V`$ + Wilson's "$`\mathrm{Ord}`$ is Woodin").
   - **Problem XIV**: large-target independence — extendible cardinal $`\Rightarrow P_{14}`$ (`Theorem XIV.3.1`, $`j \colon V_\alpha \prec V_\beta`$ with absoluteness of basic-theory satisfaction) and $`\neg P_{14}`$ in $`L[A]`$ and Easton class forcing (`Theorem XIV.4.4`, `Theorem XIV.5.2`).
   - **Problems XV ($`\Leftarrow`$) & XVI**: published literature expositions (Adámek–Rosický 1995 / AJMR 1997; Wilson 2019/2020).

## Quick Verification

```bash
cd lean
lake exe cache get   # first time only
lake build LPAC
./scripts/verify.sh --all
```

> On Linux with `bubblewrap` (`bwrap`), `scripts/verify.sh` runs `lake comparator` inside the full sandbox. On macOS (where `bwrap` is unavailable), it passes `--inadvisably-no-sandbox` while still running full export, statement comparison, axiom checking, and Lean kernel checking.
