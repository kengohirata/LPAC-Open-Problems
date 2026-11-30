# LPAC Open Problems — Lean 4 Formalization

Lean 4 (`v4.36.0`) + Mathlib (`v4.36.0`) formalization of results on the 16 Open Problems from Adámek & Rosický, *Locally Presentable and Accessible Categories* (1994).

## Trust & Verification Architecture

To make auditing as easy and tamper-resistant as possible:

- **`LPAC/Defs/`** — Minimal trusted definitions not already in Mathlib (`Injectivity.lean`, `GeneratedObject.lean`, `Measurable.lean`, `Sketch.lean`, `InfinitaryLogic.lean`). Everything else (`IsFinitelyAccessibleCategory`, `IsCardinalLocallyPresentable`, `IsCardinalPure`, `IsRegularMono`, `IsStrongGenerator`, `StrongEpi`, `MorphismProperty.isLocal`, `TopCat`, etc.) is taken directly from Mathlib.
- **`LPAC/Challenges/`** — Frozen theorem statements (`sorry` placeholders only).
- **`LPAC/Solutions/`** & **`LPAC/Shared/`** — Complete proofs with zero `sorry`s and zero custom axioms.
- **`LPAC/Literature/`** — Heavy external cited theorems (when used in future problems, e.g. `Koubek1974.lean`) packaged as explicit `Prop` hypotheses rather than global `axiom`s.
- **`comparator/`** — Per-problem [`lake comparator`](https://github.com/leanprover/lean4) configurations verifying that each solution proves the exact definitional statement in `LPAC/Challenges/` using only Lean's three standard axioms: `["propext", "Quot.sound", "Classical.choice"]`.

## Verified Theorems (All 0 External Assumptions)

| Problem | Theorem | External Assumptions | `lake comparator` |
|---|---|---|---|
| **Problem XII** | `LPAC.Problem12.problem12_main` — Small finitely accessible two-chain category with an $\aleph_0$-pure epimorphism that is neither invertible nor a regular monomorphism | None (0) | **PASS** |
| **Problem VIII(a)** | `LPAC.Problem08a.problem08a_main.{u}` — Connected spaces in `TopCat.{u}` are replete and closed under small products and filtered colimits, yet not an injectivity class | None (0) | **PASS** |
| **Problem III** | `LPAC.Problem03.problem03_main` — Cocomplete locally small category with a finitely generated strong generator, a proper class of strong epimorphic quotients of the initial object, no essentially small dense subcategory, neither accessible nor locally presentable | None (0) | **PASS** |
| **Problem XV ($\Rightarrow$)** | `LPAC.Problem15.problem15_forward` — Existence of an uncountable measurable cardinal implies a small finitely accessible category (two-level poset) not equivalent to models of any finitary sketch (via countably complete ultraproducts) | None (0) | **PASS** |
| **Problems I & II** | `LPAC.Problem01_02.problem01_02_counterexample` — Common counterexample in a presheaf category (`Theorem I.6.1` + `Lemma I.2.1` in `LPAC/Shared/EndSetEval.lean`) | None (0) | **PASS** |
| **Problem XIII** | `LPAC.Problem13.problem13_presheaf` — Complete $L_{\chi,\chi}(\Sigma_G)$-axiomatizable full replete subcategory of $\widehat{G}$ is closed under $\kappa$-filtered colimits and locally $\kappa$-presentable (`Theorem XIII.1.2`: subalgebras of powers, Downward Löwenheim–Skolem, reduced powers, ranked back-and-forth types, Feferman–Vaught, equalizer colimits, Freyd AFT) | None (0) | **PASS** |

## Quick Verification

```bash
cd lean
lake exe cache get   # first time only
lake build LPAC
./scripts/verify.sh --all
```

> On Linux with `bubblewrap` (`bwrap`), `scripts/verify.sh` runs `lake comparator` inside the full sandbox. On macOS (where `bwrap` is unavailable), it passes `--inadvisably-no-sandbox` while still running full export, statement comparison, axiom checking, and Lean kernel checking.
