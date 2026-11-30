import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape
import Mathlib.CategoryTheory.ObjectProperty.Local
import Mathlib.CategoryTheory.Adjunction.Basic
import LPAC.Defs.Measurable

open CategoryTheory CategoryTheory.Limits Cardinal

namespace LPAC.Problem02

/-- Problem II of Adámek–Rosický (`Theorem II.1.1` & `Proposition I.5.2` in
`latex/chapters/01.tex` and `latex/chapters/02.tex`):
Establishes the full implication chain
  `WVP_Cat ⇒ P_{2a} ⇒ P_{2b} ⇒ M_infty`:
1. If every small-limit-closed full replete subcategory of every locally presentable category
   is reflective (`WVP_Cat`), then every co-orthogonality class `W.isColocal` in every locally
   presentable category is coreflective (`P_{2a}`, via slice-category reflections `Proposition I.5.2`).
2. `P_{2a}` implies `P_{2b}` (every co-orthogonality class is the intersection of two full
   replete coreflective subcategories).
3. `P_{2b}` implies `M_infty` (arbitrarily large measurable cardinals, via `Problem01_02`). -/
theorem problem02_main :
    let WVP_Cat : Prop :=
      ∀ (K : Type 1) [Category.{0, 1} K] [IsLocallyPresentable.{0} K]
        (C : ObjectProperty K) [C.IsClosedUnderIsomorphisms],
        (∀ (J : Type 0) [SmallCategory J], C.IsClosedUnderLimitsOfShape J) →
        C.ι.IsRightAdjoint
    let P2a : Prop :=
      ∀ (K : Type 1) [Category.{0, 1} K] [IsLocallyPresentable.{0} K]
        (W : MorphismProperty K),
        W.isColocal.ι.IsLeftAdjoint
    let P2b : Prop :=
      ∀ (K : Type 1) [Category.{0, 1} K] [IsLocallyPresentable.{0} K]
        (W : MorphismProperty K),
        ∃ (C₁ C₂ : ObjectProperty K),
          C₁.IsClosedUnderIsomorphisms ∧ C₂.IsClosedUnderIsomorphisms ∧
          C₁.ι.IsLeftAdjoint ∧ C₂.ι.IsLeftAdjoint ∧
          W.isColocal = C₁ ⊓ C₂
    let M_infty : Prop :=
      ∀ ρ : Cardinal.{0}, ∃ Θ : Cardinal.{0}, ρ < Θ ∧ LPAC.Defs.IsMeasurableCardinal Θ
    (WVP_Cat → P2a) ∧ (P2a → P2b) ∧ (P2b → M_infty) := by
  sorry

end LPAC.Problem02
