import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Retract

open CategoryTheory CategoryTheory.Limits

namespace LPAC.Problem05

/-- `Corollary V.1.1` in `latex/chapters/05.tex`:
In any locally small complete category `K`, every full subcategory `A` closed under all small
limits such that every object admits a small solution set in `A` is reflective. -/
theorem problem05_solution_set
    (K : Type 1) [Category.{0, 1} K] [HasLimits K]
    (A : ObjectProperty K) [A.IsClosedUnderIsomorphisms]
    (hLim : ∀ (J : Type 0) [SmallCategory J], A.IsClosedUnderLimitsOfShape J)
    (hSol : ∀ X : K, ∃ (ι : Type 0) (B : ι → A.FullSubcategory) (f : ∀ i, X ⟶ (B i).obj),
      ∀ (Y : A.FullSubcategory) (g : X ⟶ Y.obj), ∃ (i : ι) (h : B i ⟶ Y), f i ≫ h.hom = g) :
    A.ι.IsRightAdjoint := by
  sorry

/-- `Theorem V.1.1` (`P_{5b} ⇒ P_{5a}` step in `latex/chapters/05.tex`):
In `AddCommGrpCat.{0}`, if every full replete subcategory closed under small products and
retracts is weakly reflective (`P_{5b}`), then every full replete subcategory closed under all
small limits is reflective (`P_{5a}`). -/
theorem problem05_b_implies_a
    (hP5b : ∀ (A : ObjectProperty AddCommGrpCat.{0}) [A.IsClosedUnderIsomorphisms],
      (∀ (J : Type 0), A.IsClosedUnderLimitsOfShape (Discrete J)) →
      (∀ ⦃X Y : AddCommGrpCat.{0}⦄, Retract X Y → A Y → A X) →
      ∀ (X : AddCommGrpCat.{0}), ∃ (R : A.FullSubcategory) (η : X ⟶ R.obj),
        ∀ (Y : A.FullSubcategory) (f : X ⟶ Y.obj), ∃ (g : R ⟶ Y), η ≫ g.hom = f) :
    ∀ (A : ObjectProperty AddCommGrpCat.{0}) [A.IsClosedUnderIsomorphisms],
      (∀ (J : Type 0) [SmallCategory J], A.IsClosedUnderLimitsOfShape J) →
      A.ι.IsRightAdjoint := by
  sorry

end LPAC.Problem05
