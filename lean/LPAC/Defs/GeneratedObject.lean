import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Limits.Filtered
import Mathlib.CategoryTheory.Yoneda
import Mathlib.Order.Directed

/-!
# Finitely generated objects in a category

An object `G` of a category `C` is *finitely generated* if `Hom(G, -)` preserves all small
directed colimits of monomorphisms (equivalently, colimits of diagrams `D : I ⥤ C` indexed by
a nonempty directed poset `I` whose transition morphisms `D.map (homOfLE h)` are monomorphisms).

Reference: Adámek–Rosický, *Locally Presentable and Accessible Categories*, Definition 1.67.
-/

universe w v u

namespace LPAC.Defs

open CategoryTheory CategoryTheory.Limits Opposite

/-- A functor `D : I ⥤ C` is a diagram of monomorphisms if every transition morphism is monic. -/
def IsMonoDiagram {I : Type*} [Category* I] {C : Type u} [Category.{v} C] (D : I ⥤ C) : Prop :=
  ∀ ⦃i j : I⦄ (f : i ⟶ j), Mono (D.map f)

/-- An object `G : C` is *finitely generated* (relative to universe `w`) if `coyoneda.obj (op G)`
preserves the colimit of every diagram `D : I ⥤ C` indexed by a nonempty directed poset `I : Type w`
whose transition morphisms are all monomorphisms. -/
def IsFinitelyGeneratedObject {C : Type u} [Category.{v} C] (G : C) : Prop :=
  ∀ (I : Type w) [PartialOrder I] [Nonempty I] [IsDirectedOrder I]
    (D : I ⥤ C), IsMonoDiagram D → PreservesColimit D (coyoneda.obj (op G))

end LPAC.Defs
