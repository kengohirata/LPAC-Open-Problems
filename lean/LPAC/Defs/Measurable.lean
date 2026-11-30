import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.SetTheory.Cardinal.Order

/-!
# Complete ultrafilters and measurable cardinals

Standard set-theoretic definitions used in Problems I, II, and XV.
-/

universe u

namespace LPAC.Defs

open Cardinal

/-- An ultrafilter `U` on `I` is `κ`-complete if it is closed under intersections of families
indexed by any type of cardinality `< κ`. -/
def IsCardinalComplete {I : Type u} (κ : Cardinal.{u}) (U : Ultrafilter I) : Prop :=
  ∀ (ι : Type u), Cardinal.mk ι < κ → ∀ (A : ι → Set I), (∀ i, A i ∈ U) → (⋂ i, A i) ∈ U

/-- An ultrafilter `U` on `I` is countably complete (`σ`-complete) if it is closed under
countable intersections. -/
def IsCountablyComplete {I : Type u} (U : Ultrafilter I) : Prop :=
  ∀ (A : ℕ → Set I), (∀ n, A n ∈ U) → (⋂ n, A n) ∈ U

/-- An ultrafilter `U` on `I` is nonprincipal if no singleton belongs to `U`. -/
def IsNonprincipal {I : Type u} (U : Ultrafilter I) : Prop :=
  ∀ i : I, ({i} : Set I) ∉ U

/-- An uncountable cardinal `κ` is *measurable* if `κ.out` carries a `κ`-complete nonprincipal
ultrafilter. -/
def IsMeasurableCardinal (κ : Cardinal.{u}) : Prop :=
  ℵ₀ < κ ∧ ∃ U : Ultrafilter κ.out, IsCardinalComplete κ U ∧ IsNonprincipal U

end LPAC.Defs
