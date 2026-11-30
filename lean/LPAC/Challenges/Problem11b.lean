import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Presentable.CardinalPure
import LPAC.Defs.LargeCardinals

open CategoryTheory Cardinal

namespace LPAC.Problem11b

/-- `Lemma XI.2.1` in `latex/chapters/11.tex`:
In a `κ`-accessible category `C`, every object has only a `w`-small set of epimorphic quotients
up to isomorphism if and only if every object has only a `w`-small set of `κ`-pure epimorphic
quotients up to isomorphism. -/
theorem problem11b_pure_iff.{w, v, u}
    (C : Type u) [Category.{v} C] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory.{w} C κ] :
    (∀ A : C, ∃ (ι : Type w) (B : ι → C) (q : ∀ i, A ⟶ B i),
      (∀ i, Epi (q i)) ∧
      ∀ {Y : C} (e : A ⟶ Y), Epi e →
        ∃ (i : ι) (iso : B i ≅ Y), q i ≫ iso.hom = e) ↔
    (∀ A : C, ∃ (ι : Type w) (B : ι → C) (q : ∀ i, A ⟶ B i),
      (∀ i, Epi (q i) ∧ IsCardinalPure κ (q i)) ∧
      ∀ {Y : C} (e : A ⟶ Y), Epi e → IsCardinalPure κ e →
        ∃ (i : ι) (iso : B i ≅ Y), q i ≫ iso.hom = e) := by
  sorry

/-- `Corollary XI.3.1` in `latex/chapters/11.tex` (`ASC_infty ⇒ P_{11b}`):
Assuming `ASC_infty`, every accessible category is co-wellpowered with respect to all
epimorphisms. -/
theorem problem11b_asc.{u}
    (hASC : LPAC.Defs.ASC_infty)
    (C : Type u) [Category.{0} C] [IsAccessibleCategory.{0} C] (A : C) :
    ∃ (ι : Type 0) (B : ι → C) (q : ∀ i, A ⟶ B i),
      (∀ i, Epi (q i)) ∧
      ∀ {Y : C} (e : A ⟶ Y), Epi e →
        ∃ (i : ι) (iso : B i ≅ Y), q i ≫ iso.hom = e := by
  sorry

/-- `Corollary XI.3.2` in `latex/chapters/11.tex`:
Assuming `ASC_infty`, for every `κ`-accessible category `C`, there exists a regular cardinal
`ν ≥ κ` such that every `ν`-pure epimorphism in `C` is an isomorphism. -/
theorem problem11b_high_rank_pure_epi.{u}
    (hASC : LPAC.Defs.ASC_infty)
    (C : Type u) [Category.{0} C] (κ : Cardinal.{0}) [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory.{0} C κ] :
    ∃ (ν : Cardinal.{0}) (_ : Fact ν.IsRegular),
      κ ≤ ν ∧
      ∀ {A B : C} (f : A ⟶ B), IsCardinalPure ν f → Epi f → IsIso f := by
  sorry

end LPAC.Problem11b
