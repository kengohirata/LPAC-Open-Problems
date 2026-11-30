import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import LPAC.Defs.Measurable
import LPAC.Defs.Sketch

open CategoryTheory LPAC.Defs

namespace LPAC.Problem15

/-- Problem XV of Adámek–Rosický (forward direction, `Theorem XV.1.1` in `latex/chapters/15.tex`):
If there exists an uncountable measurable cardinal, then there exists a small finitely accessible
category `K` that is not equivalent to the category of `Type`-valued models of any finitary
sketch `S`. -/
theorem problem15_forward :
    (∃ κ : Cardinal.{0}, IsMeasurableCardinal κ) →
    ∃ (K : Type 0) (_ : SmallCategory K) (_ : IsFinitelyAccessibleCategory.{0} K),
      ∀ (S : FinitarySketch.{0}), IsEmpty (K ≌ S.Model) := by
  sorry

end LPAC.Problem15
