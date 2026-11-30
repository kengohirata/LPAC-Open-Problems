import Mathlib.CategoryTheory.MorphismProperty.Basic
import Mathlib.CategoryTheory.ObjectProperty.Basic

/-!
# Injectivity classes in a category

An object `Z` is injective with respect to a morphism `f : X ⟶ Y` if every morphism `X ⟶ Z`
extends along `f` to a morphism `Y ⟶ Z` (i.e. precomposition `f ≫ ·` is surjective).
Compare `CategoryTheory.MorphismProperty.isLocal`, which additionally requires uniqueness.

Reference: Adámek–Rosický, *Locally Presentable and Accessible Categories*, Definition 4.1.
-/

universe v u

namespace LPAC.Defs

open CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- An object `Z` is injective with respect to a morphism `f : X ⟶ Y` if precomposition
`(Y ⟶ Z) → (X ⟶ Z)` is surjective. -/
def IsInjectiveWrt {X Y : C} (f : X ⟶ Y) (Z : C) : Prop :=
  Function.Surjective (fun (g : Y ⟶ Z) ↦ f ≫ g)

/-- The injectivity class `Inj(W)` determined by a class of morphisms `W : MorphismProperty C`. -/
def isInjectiveClass (W : MorphismProperty C) : ObjectProperty C :=
  fun Z ↦ ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f → IsInjectiveWrt f Z

/-- A property of objects `P : ObjectProperty C` is an injectivity class if `P = Inj(W)`
for some class of morphisms `W : MorphismProperty C`. -/
def IsInjectivityClass (P : ObjectProperty C) : Prop :=
  ∃ W : MorphismProperty C, P = isInjectiveClass W

end LPAC.Defs
