import Mathlib.Topology.Category.CompHaus.Basic
import Mathlib.Topology.Category.CompHaus.Limits
import Mathlib.Topology.Connected.Basic
import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import Mathlib.CategoryTheory.ObjectProperty.Local
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.SetTheory.Ordinal.Basic

open CategoryTheory CategoryTheory.Limits

namespace LPAC.Problem08CompHaus

/-- Problem VIII(b) in `CompHaus.{0}` (`Theorem VIII.5.1` in `latex/chapters/08.tex`),
negative direction via compact long circles (`Proposition VIII.4.1`):
Given any `Ordinal`-indexed stiff family `M : Ordinal.{0} → CompHaus.{0}` of nondegenerate
connected compact Hausdorff spaces (supplied under `¬ VP` by Rosický–Trnková), there exists a
full replete subcategory `C ⊆ CompHaus.{0}` closed under all small limits that is NOT a right
orthogonality class `W.isLocal` in `CompHaus.{0}`. -/
theorem problem08_comphaus_of_stiff_compact
    (M : Ordinal.{0} → CompHaus.{0})
    (hNondeg : ∀ α, Nontrivial (M α) ∧ ConnectedSpace (M α))
    (hDiff : ∀ α β (f : M α ⟶ M β), α ≠ β → ∃ y : M β, ∀ x : M α, f x = y)
    (hSelf : ∀ α (f : M α ⟶ M α), (∀ x : M α, f x = x) ∨ (∃ y : M α, ∀ x : M α, f x = y)) :
    ∃ (C : ObjectProperty CompHaus.{0}),
      C.IsClosedUnderIsomorphisms ∧
      (∀ (J : Type 0) [SmallCategory J], C.IsClosedUnderLimitsOfShape J) ∧
      ∀ (W : MorphismProperty CompHaus.{0}), C ≠ W.isLocal := by
  sorry

/-- Problem VIII(b) in `CompHaus.{0}` (`Theorem VIII.5.1` in `latex/chapters/08.tex`),
positive direction (`VP ⇒`):
Assuming `CompHaus.{0}ᵒᵖ` is locally presentable (Marra–Reggio) and categorical Vopěnka's
Principle (every colimit-closed full replete subcategory of a locally presentable category is
coreflective), every full replete small-limit-closed subcategory of `CompHaus.{0}` is a right
orthogonality class `W.isLocal`. -/
theorem problem08_comphaus_of_vp
    (hLP : IsLocallyPresentable.{0} (CompHaus.{0}ᵒᵖ))
    (hVP : ∀ (K : Type 1) [Category.{0, 1} K] [IsLocallyPresentable.{0} K]
      (C : ObjectProperty K) [C.IsClosedUnderIsomorphisms],
      (∀ (J : Type 0) [SmallCategory J], C.IsClosedUnderColimitsOfShape J) →
      C.ι.IsLeftAdjoint)
    (C : ObjectProperty CompHaus.{0}) [C.IsClosedUnderIsomorphisms]
    (hLim : ∀ (J : Type 0) [SmallCategory J], C.IsClosedUnderLimitsOfShape J) :
    ∃ (W : MorphismProperty CompHaus.{0}), C = W.isLocal := by
  sorry

end LPAC.Problem08CompHaus
