import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Basic
import LPAC.Defs.Measurable

/-!
# Large-cardinal principles used across the LPAC Open Problems

1. `ASC_infty`: Existence of arbitrarily large almost strongly compact cardinals, formulated
   via the equivalent filter-extension property of Bagaria–Magidor / Brooke-Taylor–Rosický
   (`latex/chapters/01.tex`, Section I.3).
2. `Digraph` and `VopenkasPrinciple`: The standard graph formulation of Vopěnka's Principle
   (Adámek–Rosický, Definition 6.1 & Remark 6.2): no `Ordinal`-indexed discrete proper class
   embeds fully into the category `Digraph` of directed graphs.
-/

namespace LPAC.Defs

open CategoryTheory Cardinal

/-- Filter `κ`-completeness: closed under `< κ`-sized intersections. -/
def IsCompleteFilter {I : Type 0} (κ : Cardinal.{0}) (F : Filter I) : Prop :=
  ∀ (ι : Type 0), Cardinal.mk ι < κ → ∀ (A : ι → Set I), (∀ i, A i ∈ F) → (⋂ i, A i) ∈ F

/-- `ASC_infty` (class of almost strongly compact cardinals), in its filter-extension
formulation (`latex/chapters/01.tex`, Section I.3): for every uncountable regular cardinal `δ`,
there exists a regular cardinal `κ ≥ δ` such that every proper `κ`-complete filter on any set
`I : Type 0` extends to a `δ`-complete ultrafilter on `I`. -/
def ASC_infty : Prop :=
  ∀ (δ : Cardinal.{0}), ℵ₀ < δ → δ.IsRegular →
    ∃ (κ : Cardinal.{0}), δ ≤ κ ∧ κ.IsRegular ∧
      ∀ (I : Type 0) (F : Filter I), F.NeBot → IsCompleteFilter κ F →
        ∃ U : Ultrafilter I, (U : Filter I) ≤ F ∧ IsCardinalComplete δ U

/-- Directed graphs (binary relational structures, Adámek–Rosický `Gra`). -/
structure Digraph : Type 1 where
  V : Type 0
  E : V → V → Prop

/-- Homomorphism of directed graphs: a function on vertices preserving edges forward. -/
@[ext]
structure DigraphHom (G H : Digraph) : Type 0 where
  toFun : G.V → H.V
  map_rel : ∀ {x y : G.V}, G.E x y → H.E (toFun x) (toFun y)

instance : Category.{0} Digraph where
  Hom := DigraphHom
  id G := ⟨id, fun h ↦ h⟩
  comp f g := ⟨g.toFun ∘ f.toFun, fun h ↦ g.map_rel (f.map_rel h)⟩
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

/-- Graph formulation of Vopěnka's Principle (Adámek–Rosický, Definition 6.1):
no `Ordinal`-indexed discrete proper class embeds fully into `Digraph`
(equivalently, there is no rigid proper class of directed graphs). -/
def VopenkasPrinciple : Prop :=
  ∀ (D : Ordinal.{0} → Digraph),
    ¬ ((∀ α β : Ordinal.{0}, α ≠ β → IsEmpty (D α ⟶ D β)) ∧
       (∀ α : Ordinal.{0}, ∀ f : D α ⟶ D α, f = 𝟙 (D α)))

end LPAC.Defs
