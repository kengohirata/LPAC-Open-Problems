import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.Limits.Shapes.StrongEpi

open CategoryTheory Cardinal

namespace LPAC.Problem11a

/-- Problem XI(a) of Adámek–Rosický (`Theorem XI.1.1` in `latex/chapters/11.tex`):
In ZFC, every accessible category is co-wellpowered with respect to extremal (in particular,
strong) epimorphisms: for every object `A : C`, there exists a regular cardinal `γ` such that
every extremal epimorphism `e : A ⟶ B` has `γ`-presentable codomain `B`, and hence the
extremal epimorphic quotients of `A` admit a `w`-small set of representatives up to
isomorphism under `A`.

Every concept in this statement (`IsAccessibleCategory`, `ExtremalEpi`, `IsCardinalPresentable`)
is taken directly from Mathlib. -/
theorem problem11a_main.{w, v, u}
    (C : Type u) [Category.{v} C] [IsAccessibleCategory.{w} C] (A : C) :
    ∃ (γ : Cardinal.{w}) (_ : Fact γ.IsRegular),
      (∀ {B : C} (e : A ⟶ B), ExtremalEpi e → IsCardinalPresentable B γ) ∧
      ∃ (ι : Type w) (B : ι → C) (q : ∀ i, A ⟶ B i),
        (∀ i, ExtremalEpi (q i)) ∧
        ∀ {Y : C} (e : A ⟶ Y), ExtremalEpi e →
          ∃ (i : ι) (iso : B i ≅ Y), q i ≫ iso.hom = e := by
  sorry

end LPAC.Problem11a
