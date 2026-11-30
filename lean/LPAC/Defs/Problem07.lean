import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape
import Mathlib.CategoryTheory.ObjectProperty.Retract
import LPAC.Defs.Injectivity
import LPAC.Defs.Measurable
import LPAC.Defs.LargeCardinals

open CategoryTheory CategoryTheory.Limits Cardinal

namespace LPAC.Defs

/-- Statement `P₇` of Problem VII of Adámek–Rosický (`latex/chapters/07.tex`):
In every locally presentable category `K`, every full replete subcategory `C ⊆ K` closed
under small products and retracts is an injectivity class. -/
def P7 : Prop :=
  ∀ (K : Type 1) [Category.{0} K] [IsLocallyPresentable.{0} K]
    (C : ObjectProperty K),
    C.IsClosedUnderIsomorphisms →
    (∀ (J : Type 0), C.IsClosedUnderLimitsOfShape (Discrete J)) →
    (∀ ⦃X Y : K⦄, Retract X Y → C Y → C X) →
    IsInjectivityClass C

/-- Set-theoretic fine-ultrafilter principle `(*)` characterizing `P₇` (`Theorem VII.4.1` in
`latex/chapters/07.tex`):
For every infinite cardinal `ρ`, every `τ > ρ`, and every assignment `κ ↦ λ_κ ≥ κ` on
regular cardinals `κ ≥ τ`, there exist a nonempty small family `κ_j ≥ τ` (`j : J`) of
regular cardinals and a `ρ⁺`-complete ultrafilter `U` on
`I_J = Σ j : J, {s : Set (λ_{κ_j}).out // #s < κ_j}` containing every fine cone
`{(j, s) | a j ⊆ s}` for any choice `a j ∈ P_{κ_j}(λ_{κ_j})`. -/
def StarPrinciple : Prop :=
  ∀ (ρ τ : Cardinal.{0}), ℵ₀ ≤ ρ → ρ < τ →
    ∀ (lam : (κ : Cardinal.{0}) → τ ≤ κ → κ.IsRegular → Cardinal.{0}),
      (∀ κ hτ hreg, κ ≤ lam κ hτ hreg) →
      ∃ (J : Type 0) (_ : Nonempty J)
        (κ : J → Cardinal.{0})
        (hτ : ∀ j, τ ≤ κ j)
        (hreg : ∀ j, (κ j).IsRegular)
        (U : Ultrafilter (Σ j : J, {s : Set (lam (κ j) (hτ j) (hreg j)).out //
          Cardinal.mk s < κ j})),
        IsCardinalComplete (Order.succ ρ) U ∧
        ∀ (a : ∀ j : J, {s : Set (lam (κ j) (hτ j) (hreg j)).out // Cardinal.mk s < κ j}),
          {p | (a p.1).1 ⊆ p.2.1} ∈ U

end LPAC.Defs
