import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.EssentiallySmall

open CategoryTheory CategoryTheory.Limits Cardinal

namespace LPAC.Problem14

/-- `Proposition XIV.1.1` in `latex/chapters/14.tex`:
In ZFC, no large (non-essentially-small) accessible category admits a faithful functor into
every accessible category (witnessed by the terminal category `1`). -/
theorem problem14_small_target.{v, u} :
    ¬ ∃ (T : Type u) (_ : Category.{v} T) (_ : IsAccessibleCategory.{0} T),
      ¬ EssentiallySmall.{0} T ∧
      ∀ (K : Type 0) [SmallCategory K] [IsAccessibleCategory.{0} K],
        ∃ F : T ⥤ K, F.Faithful := by
  sorry

/-- `Proposition XIV.2.1` in `latex/chapters/14.tex`:
In ZFC, for every set-indexed family `(K i)_{i : I}` of large accessible categories, there exist
a large accessible category `T` and a faithful accessible functor `P i : T ⥤ K i` (preserving
`μ`-filtered colimits for a regular cardinal `μ`) for every `i : I`. -/
theorem problem14_set_of_targets
    (I : Type 0) (K : I → Type 1)
    [∀ i, Category.{0, 1} (K i)]
    [∀ i, IsAccessibleCategory.{0} (K i)]
    (hLarge : ∀ i, ¬ EssentiallySmall.{0} (K i)) :
    ∃ (T : Type 1) (_ : Category.{0, 1} T) (_ : IsAccessibleCategory.{0} T),
      ¬ EssentiallySmall.{0} T ∧
      ∀ i : I, ∃ (P : T ⥤ K i),
        P.Faithful ∧
        ∃ (μ : Cardinal.{0}) (_ : Fact μ.IsRegular),
          ∀ (J : Type 0) [SmallCategory J] [IsCardinalFiltered J μ],
            PreservesColimitsOfShape J P := by
  sorry

end LPAC.Problem14
