import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import Mathlib.CategoryTheory.Limits.Filtered
import LPAC.Defs.Injectivity

open CategoryTheory CategoryTheory.Limits LPAC.Defs

namespace LPAC.Problem08a

/-- Problem VIII(a) of Adámek–Rosický (`Proposition VIII.2.1` in `latex/chapters/08.tex`):
In `TopCat.{u}`, the full subcategory of connected spaces (including empty, i.e., `PreconnectedSpace`)
is replete, closed under small products and all small filtered (in particular directed) colimits,
yet is NOT an injectivity class. -/
theorem problem08a_main.{u} :
    let connectedTop : ObjectProperty TopCat.{u} := fun X ↦ PreconnectedSpace X
    connectedTop.IsClosedUnderIsomorphisms ∧
    (∀ (J : Type u), connectedTop.IsClosedUnderLimitsOfShape (Discrete J)) ∧
    (∀ (J : Type u) [SmallCategory J] [IsFiltered J],
      connectedTop.IsClosedUnderColimitsOfShape J) ∧
    ¬ IsInjectivityClass connectedTop := by
  sorry

end LPAC.Problem08a
