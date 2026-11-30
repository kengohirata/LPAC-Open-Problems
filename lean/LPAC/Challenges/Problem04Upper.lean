import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import Mathlib.CategoryTheory.Adjunction.Basic
import LPAC.Defs.Measurable

open CategoryTheory CategoryTheory.Limits Cardinal

namespace LPAC.Problem04Upper

/-- Problem IV of Adámek–Rosický (`Theorem IV.1.1(1)` / `Proposition IV.3.1` in
`latex/chapters/04.tex`, upper bound `M_infty ⇒ P_4`):
Assume there exist arbitrarily large measurable cardinals (`M_infty`). Then in every locally
presentable category `K`, every full replete subcategory `C ⊆ K` closed under all small limits
and under directed unions (colimits of directed diagrams of monomorphisms) is reflective
(`C.ι.IsRightAdjoint`). -/
theorem problem04_upper
    (hM : ∀ ρ : Cardinal.{0}, ∃ Θ : Cardinal.{0}, ρ < Θ ∧ LPAC.Defs.IsMeasurableCardinal Θ)
    (K : Type 1) [Category.{0, 1} K] [IsLocallyPresentable.{0} K]
    (C : ObjectProperty K) [C.IsClosedUnderIsomorphisms]
    (hLim : ∀ (J : Type 0) [SmallCategory J], C.IsClosedUnderLimitsOfShape J)
    (hDirUnion : ∀ (J : Type 0) [Preorder J] [Nonempty J] [IsDirected J (· ≤ ·)]
      (D : J ⥤ K),
      (∀ {i j : J} (h : i ≤ j), Mono (D.map (homOfLE h))) →
      (∀ j : J, C (D.obj j)) →
      ∀ (c : Cocone D), IsColimit c → C c.pt) :
    C.ι.IsRightAdjoint := by
  sorry

end LPAC.Problem04Upper
