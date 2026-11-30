import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.SetTheory.Cardinal.Order
import LPAC.Defs.Measurable

open CategoryTheory CategoryTheory.Limits Cardinal LPAC.Defs

namespace LPAC.Problem01_02

/-- Common counterexample for Problems I and II of Adámek–Rosický (`Theorem I.6.1` in
`latex/chapters/01.tex`):
If there is no measurable cardinal strictly greater than an infinite cardinal `ρ`, then
there exist a small category `D`, a regular epimorphism `σ : U ⟶ B` in the presheaf
category `D ⥤ Type 0` such that, letting `A = ⊥{σ}` be the co-orthogonality class of `σ`:
1. `B ∉ A`;
2. every full replete coreflective subcategory `C ⊆ (D ⥤ Type 0)` containing `A` also
   contains `B` (in particular, `A` is not coreflective, and its coreflective hull is not
   contained in `A`). -/
theorem problem01_02_counterexample :
    ∀ (ρ : Cardinal.{0}), ℵ₀ ≤ ρ →
    (¬ ∃ κ : Cardinal.{0}, ρ < κ ∧ IsMeasurableCardinal κ) →
    ∃ (D : Type 0) (_ : SmallCategory D)
      (U B : D ⥤ Type 0) (σ : U ⟶ B),
      IsRegularEpi σ ∧
      let A : ObjectProperty (D ⥤ Type 0) :=
        fun Z ↦ Function.Bijective (fun (f : Z ⟶ U) ↦ f ≫ σ)
      ¬ A B ∧
      ∀ (C : ObjectProperty (D ⥤ Type 0)),
        C.IsClosedUnderIsomorphisms →
        C.ι.IsLeftAdjoint →
        A ≤ C →
        C B := by
  sorry

end LPAC.Problem01_02
