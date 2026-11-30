import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape
import Mathlib.CategoryTheory.ObjectProperty.Local
import LPAC.Literature.Koubek1974

open CategoryTheory CategoryTheory.Limits LPAC.Literature.Koubek1974

namespace LPAC.Problem08b

/-- Problem VIII(b) of Adámek–Rosický (`Theorem VIII.3.3` & `Proposition VIII.4.1` in
`latex/chapters/08.tex`), conditional on Koubek's stiff family (`KoubekStiffFamily`):
There exists a full replete subcategory `C ⊆ TopCat.{0}` closed under all small limits
that is NOT a right orthogonality class `W.isLocal` for any class of morphisms `W`. -/
theorem problem08b_of_koubek (hKoubek : KoubekStiffFamily) :
    ∃ (C : ObjectProperty TopCat.{0}),
      C.IsClosedUnderIsomorphisms ∧
      (∀ (J : Type 0) [SmallCategory J], C.IsClosedUnderLimitsOfShape J) ∧
      ∀ (W : MorphismProperty TopCat.{0}), C ≠ W.isLocal := by
  sorry

end LPAC.Problem08b
