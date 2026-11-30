import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape
import Mathlib.CategoryTheory.ObjectProperty.Local
import Mathlib.CategoryTheory.Adjunction.Basic
import LPAC.Defs.Injectivity

open CategoryTheory CategoryTheory.Limits LPAC.Defs

namespace LPAC.Problem10

/-- Problem X of Adámek–Rosický (`Theorem X.1.1` in `latex/chapters/10.tex`):
Let `P10` be the assertion that in every locally presentable category `K`, every injectivity
class closed under equalizers (`WalkingParallelPair`) is a right orthogonality class `W.isLocal`.
1. If every small-limit-closed full replete subcategory of every locally presentable category is
   reflective (categorical Weak Vopěnka's Principle), then `P10` holds.
2. Conversely, `P10` implies that every right orthogonality class in every locally presentable
   category is reflective (in particular in `Ab`, which is equivalent to `WVP` by Przeździecki). -/
theorem problem10_main :
    ((∀ (K : Type 1) [Category.{0, 1} K] [IsLocallyPresentable.{0} K]
        (C : ObjectProperty K) [C.IsClosedUnderIsomorphisms],
        (∀ (J : Type 0) [SmallCategory J], C.IsClosedUnderLimitsOfShape J) →
        C.ι.IsRightAdjoint) →
      (∀ (K : Type 1) [Category.{0, 1} K] [IsLocallyPresentable.{0} K]
        (C : ObjectProperty K),
        IsInjectivityClass C →
        C.IsClosedUnderLimitsOfShape WalkingParallelPair →
        ∃ (W : MorphismProperty K), C = W.isLocal)) ∧
    ((∀ (K : Type 1) [Category.{0, 1} K] [IsLocallyPresentable.{0} K]
        (C : ObjectProperty K),
        IsInjectivityClass C →
        C.IsClosedUnderLimitsOfShape WalkingParallelPair →
        ∃ (W : MorphismProperty K), C = W.isLocal) →
      (∀ (K : Type 1) [Category.{0, 1} K] [IsLocallyPresentable.{0} K]
        (W : MorphismProperty K),
        W.isLocal.ι.IsRightAdjoint)) := by
  sorry

end LPAC.Problem10
