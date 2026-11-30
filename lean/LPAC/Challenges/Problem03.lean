import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Presentable.Dense
import Mathlib.CategoryTheory.Generator.StrongGenerator
import Mathlib.CategoryTheory.Limits.Shapes.StrongEpi
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.SetTheory.Ordinal.Basic
import LPAC.Defs.GeneratedObject

open CategoryTheory CategoryTheory.Limits LPAC.Defs

namespace LPAC.Problem03

/-- Problem III of Adámek–Rosický (`Theorem III.1.1` & `Proposition III.3.1(2)`):
In ZFC, there exists a locally small cocomplete category `C` with:
1. a single object `G` forming a strong generator;
2. `G` finitely generated (`Hom(G, -)` preserves directed colimits of monomorphisms);
3. an initial object `H` admitting a proper class (`Ordinal`-indexed family) of pairwise
   non-isomorphic strong epimorphic quotients (so `C` is not co-wellpowered);
4. no essentially small full subcategory of `C` is dense;
5. consequently `C` is neither locally presentable nor accessible. -/
theorem problem03_main :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : HasColimitsOfSize.{0, 0} C) (G : C),
      (ObjectProperty.singleton G).IsStrongGenerator ∧
      IsFinitelyGeneratedObject.{0} G ∧
      (∃ (H : C) (_ : IsInitial H) (X : Ordinal.{0} → C) (q : ∀ α, H ⟶ X α),
        (∀ α, StrongEpi (q α)) ∧ (∀ α β, α ≠ β → IsEmpty (X α ≅ X β))) ∧
      (∀ (S : ObjectProperty C), S.EssentiallySmall.{0} → ¬ S.ι.IsDense) ∧
      ¬ IsLocallyPresentable.{0} C ∧
      ¬ IsAccessibleCategory.{0} C := by
  sorry

end LPAC.Problem03
