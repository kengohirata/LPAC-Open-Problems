import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.SetTheory.Ordinal.Basic

/-!
# Koubek (1974): A stiff proper class of connected completely regular Hausdorff spaces

Reference: V. Koubek, *Each concrete category has a representation by T₂ paracompact
topological spaces*, Comment. Math. Univ. Carolin. 15 (1974), 655–664 (pp. 662–663).

Packaged as an explicit `Prop` hypothesis (never a global `axiom`) so that downstream
theorems (Problem VIII(b) in `LPAC/Challenges/Problem08b.lean`) remain 100% kernel-verified
under Lean's standard three axioms (`propext`, `Classical.choice`, `Quot.sound`), and can
be upgraded to unconditional theorems once `KoubekStiffFamily` is proved directly.
-/

namespace LPAC.Literature.Koubek1974

open CategoryTheory

/-- A family `F : Ordinal.{0} → TopCat.{0}` of topological spaces is *stiff* if:
1. every `F α` is nondegenerate (`Nontrivial`), connected, completely regular (`T35Space` /
   `RegularSpace` + `T2Space` — here `CompletelyRegularSpace` / `T3Space`, wait: let's use
   `T2Space` + `CompletelyRegularSpace` or `NormalSpace` — actually `08.tex` only uses
   complete regularity to separate points by continuous maps into `[0,1]` / Hausdorffness;
   let's state `CompletelyRegularSpace` if in Mathlib, or `T3Space` + `CompletelyRegularSpace`!),
2. every continuous map `F α ⟶ F β` for `α ≠ β` is constant,
3. every continuous self-map `F α ⟶ F α` is either the identity or constant. -/
def IsStiffFamily (F : Ordinal.{0} → TopCat.{0}) : Prop :=
  (∀ α, Nontrivial (F α) ∧ ConnectedSpace (F α) ∧ T2Space (F α) ∧
    ∀ (x : F α) (K : Set (F α)), IsClosed K → x ∉ K →
      ∃ φ : ContinuousMap (F α) (Set.Icc (0 : ℝ) 1), φ x = 0 ∧ ∀ y ∈ K, φ y = 1) ∧
  (∀ α β (f : F α ⟶ F β), α ≠ β → ∃ y : F β, ∀ x : F α, f x = y) ∧
  (∀ α (f : F α ⟶ F α), (∀ x : F α, f x = x) ∨ (∃ y : F α, ∀ x : F α, f x = y))

/-- Koubek (1974, pp. 662–663): ZFC supplies an `Ordinal`-indexed stiff family of
nondegenerate connected completely regular Hausdorff spaces. -/
def KoubekStiffFamily : Prop :=
  ∃ F : Ordinal.{0} → TopCat.{0}, IsStiffFamily F

end LPAC.Literature.Koubek1974
