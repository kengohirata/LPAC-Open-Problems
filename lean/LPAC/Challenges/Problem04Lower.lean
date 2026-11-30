import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import Mathlib.SetTheory.Cardinal.Regular

open CategoryTheory CategoryTheory.Limits Cardinal

namespace LPAC.Problem04Lower

/-- Problem IV of Adámek–Rosický (`Proposition IV.4.1` / `Lemma IV.4.1` in
`latex/chapters/04.tex`, lower bound):
If there is no uncountable strongly inaccessible cardinal in `Type 0` (every uncountable
regular cardinal `κ` satisfies `κ ≤ 2 ^ ρ` for some `ρ < κ`), then there exist a finite
category `G` (so `G ⥤ Type 0` is locally finitely presentable), a full replete subcategory
`A ⊆ (G ⥤ Type 0)` closed under all small limits and under all directed unions (colimits of
directed diagrams of monomorphisms), and an object `X : G ⥤ Type 0` that admits NO weak
reflection in `A` (in particular, `A` is not reflective). -/
theorem problem04_lower
    (hNoInacc : ∀ κ : Cardinal.{0}, ℵ₀ < κ → κ.IsRegular → ∃ ρ : Cardinal.{0}, ρ < κ ∧ κ ≤ 2 ^ ρ) :
    ∃ (G : Type 0) (_ : SmallCategory G) (_ : Finite G) (_ : ∀ a b : G, Finite (a ⟶ b))
      (A : ObjectProperty (G ⥤ Type 0)),
      A.IsClosedUnderIsomorphisms ∧
      (∀ (J : Type 0) [SmallCategory J], A.IsClosedUnderLimitsOfShape J) ∧
      (∀ (J : Type 0) [Preorder J] [Nonempty J] [IsDirected J (· ≤ ·)]
        (D : J ⥤ (G ⥤ Type 0)),
        (∀ {i j : J} (h : i ≤ j), Mono (D.map (homOfLE h))) →
        (∀ j : J, A (D.obj j)) →
        ∀ (c : Cocone D), IsColimit c → A c.pt) ∧
      ∃ (X : G ⥤ Type 0),
        ∀ (R : A.FullSubcategory) (η : X ⟶ R.obj),
          ∃ (Y : A.FullSubcategory) (f : X ⟶ Y.obj),
            ∀ (g : R ⟶ Y), η ≫ g.hom ≠ f := by
  sorry

end LPAC.Problem04Lower
