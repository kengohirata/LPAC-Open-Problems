import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
import Mathlib.CategoryTheory.Retract

open CategoryTheory CategoryTheory.Limits

namespace LPAC.Problem05

/-!
# Problem V: Freyd solution-set corollary & `P_{5b} ⇒ P_{5a}` (`Corollary V.1.1` & `Theorem V.1.1`)
-/

theorem problem05_solution_set
    (K : Type 1) [Category.{0, 1} K] [HasLimits K]
    (A : ObjectProperty K) [A.IsClosedUnderIsomorphisms]
    (hLim : ∀ (J : Type 0) [SmallCategory J], A.IsClosedUnderLimitsOfShape J)
    (hSol : ∀ X : K, ∃ (ι : Type 0) (B : ι → A.FullSubcategory) (f : ∀ i, X ⟶ (B i).obj),
      ∀ (Y : A.FullSubcategory) (g : X ⟶ Y.obj), ∃ (i : ι) (h : B i ⟶ Y), f i ≫ h.hom = g) :
    A.ι.IsRightAdjoint := by
  have : CreatesLimitsOfSize.{0, 0} A.ι := ⟨fun {J} _ => by
    have := hLim J
    infer_instance⟩
  have : HasLimits A.FullSubcategory := hasLimits_of_hasLimits_createsLimits A.ι
  exact isRightAdjoint_of_preservesLimits_of_solutionSetCondition A.ι
    (show SolutionSetCondition.{0} A.ι from hSol)

theorem problem05_b_implies_a
    (hP5b : ∀ (A : ObjectProperty AddCommGrpCat.{0}) [A.IsClosedUnderIsomorphisms],
      (∀ (J : Type 0), A.IsClosedUnderLimitsOfShape (Discrete J)) →
      (∀ ⦃X Y : AddCommGrpCat.{0}⦄, Retract X Y → A Y → A X) →
      ∀ (X : AddCommGrpCat.{0}), ∃ (R : A.FullSubcategory) (η : X ⟶ R.obj),
        ∀ (Y : A.FullSubcategory) (f : X ⟶ Y.obj), ∃ (g : R ⟶ Y), η ≫ g.hom = f) :
    ∀ (A : ObjectProperty AddCommGrpCat.{0}) [A.IsClosedUnderIsomorphisms],
      (∀ (J : Type 0) [SmallCategory J], A.IsClosedUnderLimitsOfShape J) →
      A.ι.IsRightAdjoint := by
  intro A _ hLim
  have hRetract : ∀ ⦃X Y⦄, Retract X Y → A Y → A X := by
    intro X Y ret hY
    have := hLim WalkingParallelPair
    have : IsSplitMono ret.i := ⟨⟨ret.splitMono⟩⟩
    exact A.prop_of_isLimit (isSplitMonoEqualizes ret.i) (fun j => by cases j <;> exact hY)
  apply problem05_solution_set _ A hLim
  intro X
  obtain ⟨R, η, hη⟩ := hP5b A (fun J => hLim (Discrete J)) hRetract X
  refine ⟨PUnit, fun _ => R, fun _ => η, ?_⟩
  intro Y f
  obtain ⟨g, hg⟩ := hη Y f
  exact ⟨PUnit.unit, g, hg⟩

end LPAC.Problem05
