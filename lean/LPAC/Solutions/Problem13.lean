import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape
import Mathlib.CategoryTheory.ObjectProperty.IsClosedUnderCardinalFilteredColimits
import LPAC.Defs.InfinitaryLogic
import LPAC.Solutions.Problem13.ColimitEqualizer

open CategoryTheory CategoryTheory.Limits Cardinal LPAC.Defs

namespace LPAC.Problem13

private theorem solutionSetCondition_presheaf
    (G : Type 0) [SmallCategory G]
    (D : ObjectProperty (Gᵒᵖ ⥤ Type 0)) [D.IsClosedUnderIsomorphisms]
    (χ : Cardinal.{0}) [Fact χ.IsRegular]
    (ι : Type 0) (S : ι → InfSentence (presheafSignature G) χ)
    (hB2 : ∀ P : Gᵒᵖ ⥤ Type 0, D P ↔ ∀ i : ι, (S i).Models (presheafToStruc P)) :
    SolutionSetCondition.{0} D.ι := by
  classical
  intro P
  let lam : Cardinal.{0} := ⨆ g : G, Cardinal.mk (P.obj (Opposite.op g))
  obtain ⟨μ, hμ⟩ := exists_small_elementary_subpresheaf G χ ι S lam
  -- The induced category of subsets of μ.out has small types of objects and morphisms.
  let carrier : Set μ.out → Type 0 := fun A ↦ A
  let underlying (N : Gᵒᵖ ⥤ InducedCategory (Type 0) carrier) : Gᵒᵖ ⥤ Type 0 :=
    N ⋙ inducedFunctor carrier
  let Index : Type 0 := Σ N : {N : Gᵒᵖ ⥤ InducedCategory (Type 0) carrier // D (underlying N)},
    P ⟶ underlying N.val
  refine ⟨Index, fun i ↦ ⟨underlying i.1.val, i.1.property⟩, fun i ↦ i.2, ?_⟩
  intro Q f
  let seed (g : G) := Set.range (f.app (Opposite.op g))
  have hseed (g : G) : Cardinal.mk (seed g) ≤ lam :=
    Cardinal.mk_range_le.trans (le_ciSup Cardinal.bddAbove_of_small g)
  obtain ⟨M, e, he, hcontains, hsize, hmodels⟩ := hμ Q.obj seed hseed
  have hM : D M := (hB2 M).2 fun i ↦ (hmodels i).2 ((hB2 Q.obj).1 Q.property i)

  -- Lift the components of f into M. Injectivity of e makes the lifts natural.
  have hliftExists (g : Gᵒᵖ) (x : P.obj g) : ∃ y : M.obj g, e.app g y = f.app g x :=
    hcontains g.unop _ ⟨x, rfl⟩
  choose lift hlift using hliftExists
  let fM : P ⟶ M :=
    { app g := TypeCat.ofHom (lift g)
      naturality g h u := by
        ext x
        apply he h.unop
        change e.app h (lift h (P.map u x)) = e.app h (M.map u (lift g x))
        rw [hlift]
        calc
          f.app h (P.map u x) = Q.obj.map u (f.app g x) :=
            congrArg (fun m : P.obj g ⟶ Q.obj.obj h ↦ m x) (f.naturality u)
          _ = Q.obj.map u (e.app g (lift g x)) := by rw [hlift]
          _ = e.app h (M.map u (lift g x)) :=
            congrArg (fun m : M.obj g ⟶ Q.obj.obj h ↦ m (lift g x)) (e.naturality u).symm }
  have hfM : fM ≫ e = f := by
    ext g x
    exact hlift g x

  -- Transfer the restriction maps along the equivalences onto the chosen ranges.
  let emb (g : Gᵒᵖ) : M.obj g ↪ μ.out :=
    (Cardinal.le_def _ _).1 ((hsize g.unop).trans_eq (Cardinal.mk_out μ).symm) |>.some
  let rangeIso (g : Gᵒᵖ) : M.obj g ≅ carrier (Set.range (emb g)) :=
    (Equiv.ofInjective (emb g) (emb g).injective).toIso
  let N : Gᵒᵖ ⥤ InducedCategory (Type 0) carrier :=
    { obj g := Set.range (emb g)
      map {g h} u := InducedCategory.homMk ((rangeIso g).inv ≫ M.map u ≫ (rangeIso h).hom)
      map_id g := by
        apply InducedCategory.hom_ext
        simp
      map_comp u v := by
        apply InducedCategory.hom_ext
        simp [Category.assoc] }
  let iso : M ≅ underlying N := NatIso.ofComponents rangeIso (by
    intro g h u
    change M.map u ≫ (rangeIso h).hom =
      (rangeIso g).hom ≫ (rangeIso g).inv ≫ M.map u ≫ (rangeIso h).hom
    simp)
  let index : Index := ⟨⟨N, D.prop_of_iso iso hM⟩, fM ≫ iso.hom⟩
  refine ⟨index, ObjectProperty.homMk (iso.inv ≫ e), ?_⟩
  change (fM ≫ iso.hom) ≫ iso.inv ≫ e = f
  simpa [Category.assoc] using hfM

/-- Main theorem matching `LPAC.Challenges.Problem13.problem13_presheaf` (`Theorem XIII.1.2`):
Combine `exists_uniform_reducedProd_bound`, `isClosedUnderCardinalFilteredColimits_of_reducedProd`,
Freyd's Adjoint Functor Theorem (using Downward Löwenheim–Skolem for `SolutionSetCondition D.ι`),
and `Adjunction.isCardinalLocallyPresentable` applied to the locally `κ`-presentable presheaf
category `Gᵒᵖ ⥤ Type 0`. -/
theorem problem13_presheaf
    (G : Type 0) [SmallCategory G]
    (D : ObjectProperty (Gᵒᵖ ⥤ Type 0))
    [D.IsClosedUnderIsomorphisms]
    (hB1 : ∀ (J : Type 0) [SmallCategory J], D.IsClosedUnderLimitsOfShape J)
    (χ : Cardinal.{0}) [Fact χ.IsRegular]
    (ι : Type 0) (S : ι → InfSentence (presheafSignature G) χ)
    (hB2 : ∀ P : Gᵒᵖ ⥤ Type 0, D P ↔ ∀ i : ι, (S i).Models (presheafToStruc P)) :
    ∃ (κ : Cardinal.{0}) (_ : Fact κ.IsRegular),
      D.IsClosedUnderCardinalFilteredColimits κ ∧
      IsCardinalLocallyPresentable.{0} D.FullSubcategory κ := by
  obtain ⟨κ, hκ, _hχκ, hRP⟩ := exists_uniform_reducedProd_bound G D hB1 χ ι S hB2
  have hColim : D.IsClosedUnderCardinalFilteredColimits κ :=
    isClosedUnderCardinalFilteredColimits_of_reducedProd G D hB1 κ hRP
  have : CreatesLimitsOfSize.{0, 0} D.ι := ⟨fun {J} _ ↦ by
    have := hB1 J
    infer_instance⟩
  have : HasLimitsOfSize.{0, 0} D.FullSubcategory := hasLimits_of_hasLimits_createsLimits D.ι
  have : PreservesLimitsOfSize.{0, 0} D.ι := inferInstance
  have : D.ι.IsRightAdjoint :=
    isRightAdjoint_of_preservesLimits_of_solutionSetCondition D.ι
      (solutionSetCondition_presheaf G D χ ι S hB2)
  have : HasCardinalFilteredColimits (Gᵒᵖ ⥤ Type 0) κ := inferInstance
  have : D.ι.IsCardinalAccessible κ := inferInstance
  exact ⟨κ, hκ, hColim, (Adjunction.ofIsRightAdjoint D.ι).isCardinalLocallyPresentable κ⟩

end LPAC.Problem13
