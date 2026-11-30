import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Limits.HasLimits
import LPAC.Defs.InfinitaryLogic

open CategoryTheory CategoryTheory.Limits Cardinal LPAC.Defs

namespace LPAC.Problem13Main

/-- Full ZFC Theorem for Problem XIII of Adámek–Rosický (`Theorem XIII.1.1` in
`latex/chapters/13.tex`):
Let `Sig` be any small multi-sorted signature (with arbitrary small-arity operations and
relations), `lam` a regular cardinal, and `T` a small set of `L_{lam, lam}(Sig)`-sentences.
If the category of models of `T` (with all homomorphisms) is complete, then it is locally
presentable. -/
theorem problem13_main
    (Sig : MultiSignature.{0})
    (lam : Cardinal.{0}) [Fact lam.IsRegular]
    (ι : Type 0) (T : ι → InfSentence Sig lam) :
    let ModProp : ObjectProperty (MultiStruc Sig) :=
      fun A ↦ ∀ i : ι, (T i).Models A
    HasLimitsOfSize.{0, 0} ModProp.FullSubcategory →
    IsLocallyPresentable.{0} ModProp.FullSubcategory := by
  sorry

end LPAC.Problem13Main
