import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.ObjectProperty.Local
import Mathlib.CategoryTheory.MorphismProperty.IsSmall
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Comma.Over.Basic
import LPAC.Defs.LargeCardinals

open CategoryTheory CategoryTheory.Limits Cardinal LPAC.Defs

namespace LPAC.Problem01Upper

/-- Problem I upper bound (`Proposition I.4.1` in `latex/chapters/01.tex`):
Assuming `ASC_infty`, for every locally presentable category `L` and every small class of
morphisms `W : MorphismProperty L` (`MorphismProperty.IsSmall.{0} W`), the co-orthogonality
class `W.isColocal` (`⊥W`) is coreflective in `L` (`W.isColocal.ι.IsLeftAdjoint`). -/
theorem problem01_asc_upper :
    ASC_infty →
    ∀ (L : Type 1) [Category.{0} L] [IsLocallyPresentable.{0} L]
      (W : MorphismProperty L) [MorphismProperty.IsSmall.{0} W],
      W.isColocal.ι.IsLeftAdjoint := by
  sorry

/-- Slice-category characterization (`Lemma I.5.1` in `latex/chapters/01.tex`):
For any category `K` with pullbacks, any class of morphisms `W : MorphismProperty K`, and
any `B : K`, let `E_B : ObjectProperty (Over B)` be the full subcategory of morphisms
`p : X ⟶ B` such that `K(A, p)` is bijective for all `A ∈ W.isColocal`.
Then an object `r : E_B.FullSubcategory` is initial in `E_B.FullSubcategory` if and only if
`W.isColocal r.obj.left` and `r.obj.hom` is a `W.isColocal`-coreflection of `B`
(i.e. `∀ A, W.isColocal A → Function.Bijective (fun f : A ⟶ r.obj.left ↦ f ≫ r.obj.hom)`). -/
theorem problem01_slice_initial
    {K : Type 1} [Category.{0} K] [HasPullbacks K]
    (W : MorphismProperty K) (B : K) :
    let EB : ObjectProperty (Over B) :=
      fun p ↦ ∀ (A : K), W.isColocal A → Function.Bijective (fun (f : A ⟶ p.left) ↦ f ≫ p.hom)
    ∀ (r : EB.FullSubcategory),
      Nonempty (IsInitial r) ↔
        W.isColocal r.obj.left ∧
        ∀ (A : K), W.isColocal A → Function.Bijective (fun (f : A ⟶ r.obj.left) ↦ f ≫ r.obj.hom) := by
  sorry

end LPAC.Problem01Upper
