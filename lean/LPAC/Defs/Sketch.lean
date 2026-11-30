import Mathlib.CategoryTheory.Limits.Cones
import Mathlib.CategoryTheory.Limits.IsLimit
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Data.Finite.Defs

/-!
# Finitary sketches and their categories of Set-valued models

A *finitary sketch* `S` consists of a small category `A` together with a small family of
specified cones over finite diagrams and a small family of specified cocones over finite
diagrams (Adámek–Rosický, Definition 1.49 & Problem 15, p. 297).
A model of `S` in `Type u` is a functor `M : A ⥤ Type u` sending every specified cone to a
limit cone and every specified cocone to a colimit cocone.
-/

universe u

namespace LPAC.Defs

open CategoryTheory CategoryTheory.Limits

/-- A specified cone over a finite diagram in a small category `A`. -/
structure FiniteConeSpec (A : Type u) [SmallCategory A] where
  J : Type u
  [instCat : SmallCategory J]
  [instFinObj : Finite J]
  [instFinHom : ∀ x y : J, Finite (x ⟶ y)]
  diag : J ⥤ A
  cone : Cone diag

attribute [instance] FiniteConeSpec.instCat FiniteConeSpec.instFinObj FiniteConeSpec.instFinHom

/-- A specified cocone over a finite diagram in a small category `A`. -/
structure FiniteCoconeSpec (A : Type u) [SmallCategory A] where
  J : Type u
  [instCat : SmallCategory J]
  [instFinObj : Finite J]
  [instFinHom : ∀ x y : J, Finite (x ⟶ y)]
  diag : J ⥤ A
  cocone : Cocone diag

attribute [instance] FiniteCoconeSpec.instCat FiniteCoconeSpec.instFinObj FiniteCoconeSpec.instFinHom

/-- A finitary sketch: a small category `A` with small families of specified finite cones and
specified finite cocones. -/
structure FinitarySketch where
  A : Type u
  [instCat : SmallCategory A]
  ιL : Type u
  cones : ιL → FiniteConeSpec A
  ιC : Type u
  cocones : ιC → FiniteCoconeSpec A

attribute [instance] FinitarySketch.instCat

/-- The property of functors `M : S.A ⥤ Type u` that are models of the finitary sketch `S`. -/
def FinitarySketch.isModel (S : FinitarySketch.{u}) : ObjectProperty (S.A ⥤ Type u) :=
  fun M ↦
    (∀ l : S.ιL, Nonempty (IsLimit (M.mapCone (S.cones l).cone))) ∧
    (∀ c : S.ιC, Nonempty (IsColimit (M.mapCocone (S.cocones c).cocone)))

/-- The category of `Type u`-valued models of a finitary sketch `S`. -/
abbrev FinitarySketch.Model (S : FinitarySketch.{u}) : Type (u + 1) :=
  S.isModel.FullSubcategory

end LPAC.Defs
