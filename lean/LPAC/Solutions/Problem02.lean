import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Presentable.Comma
import Mathlib.CategoryTheory.Presentable.Dense
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape
import Mathlib.CategoryTheory.ObjectProperty.Local
import Mathlib.CategoryTheory.Adjunction.Comma
import Mathlib.CategoryTheory.Functor.KanExtension.DenseIff
import Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda
import Mathlib.CategoryTheory.Limits.Over
import Mathlib.CategoryTheory.Monad.Limits
import LPAC.Defs.Measurable
import LPAC.Solutions.Problem01_02
import LPAC.Solutions.Problem01Upper

open CategoryTheory CategoryTheory.Limits CategoryTheory.Presheaf Cardinal

namespace LPAC.Problem02

/-!
# Problem II: `WVP_Cat ⇒ P_{2a} ⇒ P_{2b} ⇒ M_infty` (`Theorem II.1.1` & `Proposition I.5.2`)

1. `WVP_Cat → P2a`:
   Given `K` locally presentable, `W : MorphismProperty K`, and `B : K`:
   - The slice `Over B` is accessible by the comma category theorem and is cocomplete,
     so it is locally presentable.
   - Let `E_B : ObjectProperty (Over B)` be `{p | ∀ A, W.isColocal A → Function.Bijective (fun f : A ⟶ p.left ↦ f ≫ p.hom)}`.
   - `E_B` is replete and closed under all small limits in `Over B`.
   - By `WVP_Cat` applied to `(Over B, E_B)`, `E_B` is reflective in `Over B` (`E_B.ι.IsRightAdjoint`).
   - Reflecting the initial object `⊥_ K ⟶ B` of `Over B` into `E_B` yields an initial object of
     `E_B.FullSubcategory`.
   - By `LPAC.Problem01Upper.problem01_slice_initial` (`Lemma I.5.1`), this initial object is a
     `W.isColocal`-coreflection of `B`!
   - Since every `B : K` has a `W.isColocal`-coreflection, `W.isColocal.ι.IsLeftAdjoint`!
2. `P2a → P2b`: take `C₁ = W.isColocal` and `C₂ = W.isColocal` (since `W.isColocal` is replete
   and `W.isColocal ⊓ W.isColocal = W.isColocal`).
3. `P2b → M_infty`: by contraposition, if `¬ M_infty`, pick `ρ` bounding all measurable cardinals
   and apply `LPAC.Problem01_02.problem01_02_counterexample` to get `K`, `σ`, `B` such that
   `{σ}.isColocal` is not contained in any full replete coreflective subcategory omitting `B`!
-/

private lemma over_isLocallyPresentable {K : Type 1} [Category.{0} K]
    [IsLocallyPresentable.{0} K] (B : K) : IsLocallyPresentable.{0} (Over B) := by
  obtain ⟨κ, hκ, hAccessible⟩ := IsAccessibleCategory.exists_cardinal.{0} (Over B)
  exact ⟨κ, hκ, { }⟩

private lemma hasPullbacks_of_locallyPresentable (K : Type 1) [Category.{0} K]
    [IsLocallyPresentable.{0} K] : HasPullbacks K := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{0} K
  let P := (isCardinalPresentable K κ).FullSubcategory
  let D := SmallModel.{0} P
  let e : P ≌ D := equivSmallModel P
  let A : D ⥤ K := e.inverse ⋙ (isCardinalPresentable K κ).ι
  have : A.IsDense :=
    (Functor.IsDense.comp_left_iff_of_isEquivalence _ _).2 inferInstance
  let N := restrictedShrinkYoneda.{0} A
  let : Reflective N := ⟨_, Presheaf.restrictedShrinkYonedaAdjunction
    (shrinkYoneda.{0}.leftKanExtensionUnit A)⟩
  exact hasLimitsOfShape_of_reflective N

/-- Bijection on homs from `A` is equivalent to unique factorization of every
map `a : A ⟶ B` through `p`, expressed as locality in the slice. -/
private lemma slice_bijective_iff_local {K : Type 1} [Category.{0} K] {A B : K}
    [HasInitial (Over B)] (p : Over B) :
    Function.Bijective (fun f : A ⟶ p.left ↦ f ≫ p.hom) ↔
      ∀ a : A ⟶ B, (MorphismProperty.single (initial.to (Over.mk a))).isLocal p := by
  constructor
  · intro h a
    rw [MorphismProperty.isLocal_single_iff_bijective]
    refine ⟨fun f g _ ↦ Over.OverMorphism.ext (h.1 ((Over.w f).trans (Over.w g).symm)),
      fun f ↦ ?_⟩
    obtain ⟨g, hg⟩ := h.2 a
    exact ⟨Over.homMk g hg, Subsingleton.elim _ _⟩
  · intro h
    refine ⟨fun f g hfg ↦ ?_, fun b ↦ ?_⟩
    · have hf := (MorphismProperty.isLocal_single_iff_bijective _ p).mp (h (f ≫ p.hom))
      exact congrArg CommaMorphism.left
        (hf.1 (a₁ := Over.homMk f rfl) (a₂ := Over.homMk g hfg.symm) (Subsingleton.elim _ _))
    · have hb := (MorphismProperty.isLocal_single_iff_bijective _ p).mp (h b)
      obtain ⟨f, _⟩ := hb.2 (initial.to p)
      exact ⟨f.left, Over.w f⟩

theorem problem02_main :
    let WVP_Cat : Prop :=
      ∀ (K : Type 1) [Category.{0, 1} K] [IsLocallyPresentable.{0} K]
        (C : ObjectProperty K) [C.IsClosedUnderIsomorphisms],
        (∀ (J : Type 0) [SmallCategory J], C.IsClosedUnderLimitsOfShape J) →
        C.ι.IsRightAdjoint
    let P2a : Prop :=
      ∀ (K : Type 1) [Category.{0, 1} K] [IsLocallyPresentable.{0} K]
        (W : MorphismProperty K),
        W.isColocal.ι.IsLeftAdjoint
    let P2b : Prop :=
      ∀ (K : Type 1) [Category.{0, 1} K] [IsLocallyPresentable.{0} K]
        (W : MorphismProperty K),
        ∃ (C₁ C₂ : ObjectProperty K),
          C₁.IsClosedUnderIsomorphisms ∧ C₂.IsClosedUnderIsomorphisms ∧
          C₁.ι.IsLeftAdjoint ∧ C₂.ι.IsLeftAdjoint ∧
          W.isColocal = C₁ ⊓ C₂
    let M_infty : Prop :=
      ∀ ρ : Cardinal.{0}, ∃ Θ : Cardinal.{0}, ρ < Θ ∧ LPAC.Defs.IsMeasurableCardinal Θ
    (WVP_Cat → P2a) ∧ (P2a → P2b) ∧ (P2b → M_infty) := by
  constructor
  · intro hWVP K _ _ W
    apply isLeftAdjoint_iff_hasTerminal_costructuredArrow.mpr
    intro B
    let : IsLocallyPresentable.{0} (Over B) := over_isLocallyPresentable B
    let : HasPullbacks K := hasPullbacks_of_locallyPresentable K
    let E : ObjectProperty (Over B) :=
      fun p ↦ ∀ A : K, W.isColocal A → Function.Bijective (fun f : A ⟶ p.left ↦ f ≫ p.hom)
    let V := MorphismProperty.ofHoms
      (fun p : {p : Over B // W.isColocal p.left} ↦ initial.to p.val)
    have hE : E = V.isLocal := by
      funext p
      apply propext
      constructor
      · intro hp _ _ _ hf
        obtain ⟨⟨a, ha⟩⟩ := hf
        exact ((slice_bijective_iff_local p).mp (hp a.left ha) a.hom)
          _ (MorphismProperty.ofHoms.mk ())
      · intro hp A hA
        apply (slice_bijective_iff_local p).mpr
        intro a _ _ _ hf
        obtain ⟨⟨⟩⟩ := hf
        let source : {p : Over B // W.isColocal p.left} := ⟨Over.mk a, hA⟩
        exact hp _ (MorphismProperty.ofHoms.mk source)
    let : E.IsClosedUnderIsomorphisms := by
      rw [hE]
      infer_instance
    have hLimits (J : Type) [SmallCategory J] : E.IsClosedUnderLimitsOfShape J := by
      rw [hE]
      infer_instance
    let : E.ι.IsRightAdjoint := hWVP (Over B) E hLimits
    let L := E.ι.leftAdjoint
    let R := L.obj (⊥_ (Over B))
    have hR : IsInitial R := initialIsInitial.isInitialObj L _
    obtain ⟨hColocal, hFactor⟩ :=
      (LPAC.Problem01Upper.problem01_slice_initial W B R).mp ⟨hR⟩
    let S : W.isColocal.FullSubcategory := ⟨R.obj.left, hColocal⟩
    let T : CostructuredArrow W.isColocal.ι B := CostructuredArrow.mk (Y := S) R.obj.hom
    choose f hf using fun X : CostructuredArrow W.isColocal.ι B ↦
      (hFactor _ X.left.property).2 X.hom
    let lift (X : CostructuredArrow W.isColocal.ι B) : X ⟶ T :=
      CostructuredArrow.homMk (ObjectProperty.homMk (f X)) (hf X)
    refine (IsTerminal.ofUniqueHom lift ?_).hasTerminal
    intro X g
    apply CostructuredArrow.hom_ext
    apply ObjectProperty.hom_ext
    exact (hFactor _ X.left.property).1 ((CostructuredArrow.w g).trans (hf X).symm)
  · constructor
    · intro hP2a K _ _ W
      exact ⟨W.isColocal, W.isColocal, inferInstance, inferInstance,
        hP2a K W, hP2a K W, (inf_idem _).symm⟩
    · intro hP2b ρ
      by_contra hNoMeas
      obtain ⟨D, catD, U, B, σ, _, hNotColocal, hMem⟩ :=
        LPAC.Problem01_02.problem01_02_counterexample (max ℵ₀ ρ) (le_max_left _ _)
          (fun ⟨Θ, hΘ, hMeas⟩ ↦ hNoMeas ⟨Θ, (le_max_right _ _).trans_lt hΘ, hMeas⟩)
      let : SmallCategory D := catD
      let W := MorphismProperty.single σ
      obtain ⟨C₁, C₂, hIso₁, hIso₂, hAdj₁, hAdj₂, hEq⟩ := hP2b (D ⥤ Type) W
      have hSub₁ : W.isColocal ≤ C₁ := hEq ▸ inf_le_left
      have hSub₂ : W.isColocal ≤ C₂ := hEq ▸ inf_le_right
      have hTest (Z : D ⥤ Type) :=
        MorphismProperty.isColocal_single_iff_bijective σ Z
      have hB : (C₁ ⊓ C₂) B :=
        ⟨hMem C₁ hIso₁ hAdj₁ (fun Z h ↦ hSub₁ Z ((hTest Z).mpr h)),
         hMem C₂ hIso₂ hAdj₂ (fun Z h ↦ hSub₂ Z ((hTest Z).mpr h))⟩
      exact hNotColocal ((hTest B).mp (hEq.symm ▸ hB))

end LPAC.Problem02
