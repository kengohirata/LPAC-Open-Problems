import Mathlib.CategoryTheory.Presentable.CardinalPure
import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Limits.Shapes.RegularMono

open CategoryTheory Cardinal

namespace LPAC.Problem12

attribute [local instance] fact_isRegular_aleph0

/-- Problem XII of Adámek–Rosický (Adámek–Hu–Tholen):
There exists a small finitely accessible category `K` containing a morphism `f : X ⟶ Y`
that is `ℵ₀`-pure and epic, yet not invertible and not a regular monomorphism.

Every concept in this statement (`SmallCategory`, `IsFinitelyAccessibleCategory`,
`IsCardinalPure`, `Epi`, `IsIso`, `IsRegularMono`) is taken directly from Mathlib. -/
theorem problem12_main :
    ∃ (K : Type 0) (_ : SmallCategory K) (_ : IsFinitelyAccessibleCategory.{0} K)
      (X Y : K) (f : X ⟶ Y),
      IsCardinalPure (ℵ₀ : Cardinal.{0}) f ∧
      Epi f ∧
      ¬ IsIso f ∧
      ¬ IsRegularMono f := by
  sorry

end LPAC.Problem12
