import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic

open CategoryTheory CategoryTheory.Limits Cardinal

namespace LPAC.Problem04Ab

/-- Problem IV of Adámek–Rosický in `AddCommGrpCat.{0}` (`Ab`), `Theorem IV.4.1` in
`latex/chapters/04.tex`:
In ZFC, every full replete subcategory `A ⊆ AddCommGrpCat.{0}` closed under all small limits
and under colimits of countable ascending chains of monomorphisms (`ℕ ⥤ AddCommGrpCat.{0}`
whose transition maps are monomorphisms) is reflective (`A.ι.IsRightAdjoint`).
Moreover, for every `X : AddCommGrpCat.{0}`, its `A`-reflection has cardinality at most
`(max ℵ₀ #X) ^ ℵ₀`. -/
theorem problem04_ab
    (A : ObjectProperty AddCommGrpCat.{0})
    [A.IsClosedUnderIsomorphisms]
    (hLim : ∀ (J : Type 0) [SmallCategory J], A.IsClosedUnderLimitsOfShape J)
    (hChain : ∀ (D : ℕ ⥤ AddCommGrpCat.{0}),
      (∀ n, Mono (D.map (homOfLE (Nat.le_succ n)))) →
      (∀ n, A (D.obj n)) →
      ∀ (c : Cocone D), IsColimit c → A c.pt) :
    A.ι.IsRightAdjoint ∧
    ∀ (X : AddCommGrpCat.{0}),
      ∃ (R : A.FullSubcategory) (η : X ⟶ R.obj),
        (∀ (Y : A.FullSubcategory), Function.Bijective (fun (g : R ⟶ Y) ↦ η ≫ g.hom)) ∧
        Cardinal.mk R.obj ≤ (max ℵ₀ (Cardinal.mk X)) ^ ℵ₀ := by
  sorry

end LPAC.Problem04Ab
