import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Generator.StrongGenerator
import Mathlib.CategoryTheory.Limits.Shapes.StrongEpi
import Mathlib.CategoryTheory.ObjectProperty.Local
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Equivalence
import LPAC.Defs.GeneratedObject
import LPAC.Defs.InfinitaryLogic

open CategoryTheory CategoryTheory.Limits Opposite Cardinal LPAC.Defs

namespace LPAC.Problem03Positive

/-- `Lemma III.4.1` in `latex/chapters/03.tex`:
For a reflective embedding `adj : L ⊣ J` (`J : K ⥤ P` fully faithful):
(1) The replete essential image of `J` is the right orthogonality class of all units `adj.unit.app Y`.
(2) For any `S : MorphismProperty K`, the replete essential image of `S.isLocal` under `J` is
    the right orthogonality class in `P` of all units together with `{J.map s | S s}`. -/
theorem problem03_units_orthogonality.{v, u}
    {P K : Type u} [Category.{v} P] [Category.{v} K]
    {L : P ⥤ K} {J : K ⥤ P} (adj : L ⊣ J) [J.Full] [J.Faithful] :
    (∀ X : P, (∃ A : K, Nonempty (J.obj A ≅ X)) ↔
      ∀ Y : P, Function.Bijective (fun f : J.obj (L.obj Y) ⟶ X ↦ adj.unit.app Y ≫ f)) ∧
    (∀ (S : MorphismProperty K) (X : P),
      (∃ A : K, S.isLocal A ∧ Nonempty (J.obj A ≅ X)) ↔
        (∀ Y : P, Function.Bijective (fun f : J.obj (L.obj Y) ⟶ X ↦ adj.unit.app Y ≫ f)) ∧
        (∀ ⦃U V : K⦄ (s : U ⟶ V), S s →
          Function.Bijective (fun f : J.obj V ⟶ X ↦ J.map s ≫ f))) := by
  sorry

/-- `Corollary III.5.2` in `latex/chapters/03.tex`:
For any infinite regular cardinal `χ`, small signature `Sig` with arities `< χ`, and set `T`
of `L_{χ,χ}(Sig)`-sentences, every model `A` in `Mod(T)` has only a `Type 0` set of strong
epimorphic quotients up to isomorphism. -/
theorem problem03_strong_quotients_mod
    (χ : Cardinal.{0}) [Fact χ.IsRegular] (hχ : ℵ₀ ≤ χ)
    (Sig : MultiSignature.{0})
    (hOp : ∀ f : Sig.Op, Cardinal.mk (Sig.opArity f) < χ)
    (hRel : ∀ r : Sig.Rel, Cardinal.mk (Sig.relArity r) < χ)
    (T : Set (InfSentence Sig χ))
    (ModT : ObjectProperty (MultiStruc Sig))
    (hModT : ∀ M : MultiStruc Sig, ModT M ↔ ∀ φ ∈ T, φ.Models M)
    (A : ModT.FullSubcategory) :
    ∃ (ι : Type 0) (B : ι → ModT.FullSubcategory) (q : ∀ i, A ⟶ B i),
      (∀ i, StrongEpi (q i)) ∧
      ∀ {Y : ModT.FullSubcategory} (e : A ⟶ Y), StrongEpi e →
        ∃ (i : ι) (iso : B i ≅ Y), q i ≫ iso.hom = e := by
  sorry

/-- `Proposition III.5.3` in `latex/chapters/03.tex` (100% ZFC, 0 external assumptions):
Let `K` be a locally small cocomplete category with an essentially small strong generator `G`
of `λ`-generated objects (`coyoneda.obj (op g)` preserves `λ`-filtered poset colimits of
monomorphisms).
(1) If every object of `K` has only a `Type 0` set of strong epimorphic quotients up to
    isomorphism, then `K` is locally presentable.
(2) If `K` embeds as a full reflective subcategory of a presheaf category `Dᵒᵖ ⥤ Type 0`, and
    every `< λ`-coproduct of objects of `G` has only a `Type 0` set of strong epimorphic
    quotients up to isomorphism, then `K` is locally presentable. -/
theorem problem03_criterion
    (K : Type 1) [Category.{0, 1} K] [HasColimits K]
    (lam : Cardinal.{0}) [Fact lam.IsRegular]
    (G : ObjectProperty K) (hStrong : G.IsStrongGenerator) [ObjectProperty.EssentiallySmall.{0} G]
    (hGen : ∀ g : K, G g →
      ∀ (I : Type 0) [PartialOrder I] [IsCardinalFiltered I lam]
        (D : I ⥤ K), IsMonoDiagram D → PreservesColimit D (coyoneda.obj (op g))) :
    ((∀ A : K, ∃ (ι : Type 0) (B : ι → K) (q : ∀ i, A ⟶ B i),
        (∀ i, StrongEpi (q i)) ∧
        ∀ {Y : K} (e : A ⟶ Y), StrongEpi e →
          ∃ (i : ι) (iso : B i ≅ Y), q i ≫ iso.hom = e) →
      IsLocallyPresentable.{0} K) ∧
    ((∃ (D : Type 0) (_ : SmallCategory D)
        (L : (Dᵒᵖ ⥤ Type 0) ⥤ K) (E : K ⥤ (Dᵒᵖ ⥤ Type 0)),
        Nonempty (L ⊣ E) ∧ E.Full ∧ E.Faithful) →
      (∀ (α : Type 0), Cardinal.mk α < lam → ∀ (f : α → K), (∀ a, G (f a)) →
        ∃ (ι : Type 0) (B : ι → K) (q : ∀ i, (∐ f) ⟶ B i),
          (∀ i, StrongEpi (q i)) ∧
          ∀ {Y : K} (e : (∐ f) ⟶ Y), StrongEpi e →
            ∃ (i : ι) (iso : B i ≅ Y), q i ≫ iso.hom = e) →
      IsLocallyPresentable.{0} K) := by
  sorry

/-- `Corollary III.5.5` in `latex/chapters/03.tex` (`cor:03:axiomatizable`):
In ZFC, every locally small cocomplete category `K` with an essentially small strong generator
of `λ`-generated objects that is equivalent to `Mod(T)` for a set `T` of `L_{χ,χ}(Sig)`-sentences
is locally presentable. -/
theorem problem03_axiomatizable
    (K : Type 1) [Category.{0, 1} K] [HasColimits K]
    (lam : Cardinal.{0}) [Fact lam.IsRegular]
    (G : ObjectProperty K) (hStrong : G.IsStrongGenerator) [ObjectProperty.EssentiallySmall.{0} G]
    (hGen : ∀ g : K, G g →
      ∀ (I : Type 0) [PartialOrder I] [IsCardinalFiltered I lam]
        (D : I ⥤ K), IsMonoDiagram D → PreservesColimit D (coyoneda.obj (op g)))
    (χ : Cardinal.{0}) [Fact χ.IsRegular] (hχ : ℵ₀ ≤ χ)
    (Sig : MultiSignature.{0})
    (hOp : ∀ f : Sig.Op, Cardinal.mk (Sig.opArity f) < χ)
    (hRel : ∀ r : Sig.Rel, Cardinal.mk (Sig.relArity r) < χ)
    (T : Set (InfSentence Sig χ))
    (ModT : ObjectProperty (MultiStruc Sig))
    (hModT : ∀ M : MultiStruc Sig, ModT M ↔ ∀ φ ∈ T, φ.Models M)
    (eEquiv : K ≌ ModT.FullSubcategory) :
    IsLocallyPresentable.{0} K := by
  sorry

end LPAC.Problem03Positive
