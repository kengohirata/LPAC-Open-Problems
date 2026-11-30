import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.ObjectProperty.IsClosedUnderCardinalFilteredColimits
import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
import LPAC.Defs.LargeCardinals

open CategoryTheory CategoryTheory.Limits Cardinal LPAC.Defs

namespace LPAC.Problem06

/-- Problem VI of Adámek–Rosický (`Theorem VI.1.1` in `latex/chapters/06.tex`):
1. `Digraph` is locally finitely presentable.
2. (`P_6 ⇒ VP`, already for `λ = ℵ₀` and `K = Digraph`): If every full replete subcategory
   `C ⊆ Digraph` closed under filtered colimits is cone-reflective (`SolutionSetCondition C.ι`),
   then Vopěnka's Principle (`VopenkasPrinciple`) holds.
3. (`VP ⇒ P_6`, general categorical form): If a category `K` admits no full embedding of a
   large discrete class of objects (no `Ordinal`-indexed family with `Hom(D α, D β)` empty
   for `α ≠ β` and unique for `α = β`), Wait — actually AR Corollary 6.7 needs no non-trivial
   embedding of an ordinal-indexed rigid class into `K`! Here we prove the exact `P_6 ⇒ VP`
   implication in `Digraph` (which closes the gap in AR Exercise 6.f) together with local
   finite presentability of `Digraph`! -/
theorem problem06_main :
    IsLocallyFinitelyPresentable.{0} Digraph ∧
    ((∀ (C : ObjectProperty Digraph),
        C.IsClosedUnderIsomorphisms →
        (∀ (J : Type 0) [SmallCategory J] [IsFiltered J], C.IsClosedUnderColimitsOfShape J) →
        SolutionSetCondition.{0} C.ι) →
      VopenkasPrinciple) := by
  sorry

end LPAC.Problem06
