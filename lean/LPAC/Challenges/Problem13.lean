import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape
import Mathlib.CategoryTheory.ObjectProperty.IsClosedUnderCardinalFilteredColimits
import LPAC.Defs.InfinitaryLogic

open CategoryTheory CategoryTheory.Limits Cardinal LPAC.Defs

namespace LPAC.Problem13

/-- Core presheaf theorem for Problem XIII of Adámek–Rosický (`Theorem XIII.1.2` in
`latex/chapters/13.tex`):
Let `G` be a small category and let `D ⊆ (Gᵒᵖ ⥤ Type 0)` be a full replete subcategory
that is:
- (B1) closed under all small limits in `Gᵒᵖ ⥤ Type 0`, and
- (B2) axiomatized by a small set of `L_{χ,χ}(Σ_G)`-sentences for some regular cardinal `χ`.
Then there exists a regular cardinal `κ` such that `D` is closed under `κ`-filtered colimits
in `Gᵒᵖ ⥤ Type 0` and `D.FullSubcategory` is locally `κ`-presentable (in particular locally
presentable). -/
theorem problem13_presheaf
    (G : Type 0) [SmallCategory G]
    (D : ObjectProperty (Gᵒᵖ ⥤ Type 0))
    [D.IsClosedUnderIsomorphisms]
    (hB1 : ∀ (J : Type 0) [SmallCategory J], D.IsClosedUnderLimitsOfShape J)
    (χ : Cardinal.{0}) [Fact χ.IsRegular]
    (ι : Type 0) (S : ι → InfSentence (presheafSignature G) χ)
    (hB2 : ∀ P : Gᵒᵖ ⥤ Type 0, D P ↔ ∀ i : ι, (S i).Models (presheafToStruc P)) :
    ∃ (κ : Cardinal.{0}) (_ : Fact κ.IsRegular),
      D.IsClosedUnderCardinalFilteredColimits κ ∧
      IsCardinalLocallyPresentable.{0} D.FullSubcategory κ := by
  sorry

end LPAC.Problem13
