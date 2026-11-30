import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Dense
import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape
import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda
import Mathlib.CategoryTheory.Functor.KanExtension.DenseIff
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Monad.Limits
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Subfunctor.OfSection
import Mathlib.CategoryTheory.SingleObj
import LPAC.Defs.Problem07
import LPAC.Shared.EndSetEval

open CategoryTheory CategoryTheory.Limits CategoryTheory.Presheaf Cardinal LPAC.Defs LPAC.Shared

namespace LPAC.Problem07

/-!
# Problem VII: Exact characterization of injectivity classes closed under products and retracts

Reference: `latex/chapters/07.tex` (`Lemma VII.1.2`, `Proposition VII.2.1`,
`Lemma VII.3.1`, `Proposition VII.3.2`, `Theorem VII.4.1`).
-/

/-- Lemma VII.1.2. An injectivity class is exactly its injectivity hull. -/
private lemma isInjectivityClass_iff_eq_hull {K : Type 1} [Category.{0} K]
    (C : ObjectProperty K) :
    IsInjectivityClass C ↔
      ∀ X : K, (∀ ⦃U V : K⦄ (f : U ⟶ V), (∀ Z, C Z → IsInjectiveWrt f Z) → IsInjectiveWrt f X) →
        C X := by
  constructor
  · rintro ⟨W, rfl⟩ X hX U V f hf
    exact hX f (fun Z hZ ↦ hZ f hf)
  · intro h
    refine ⟨fun _ _ f ↦ ∀ Z, C Z → IsInjectiveWrt f Z, ?_⟩
    funext X
    exact propext ⟨fun hX _ _ _ hf ↦ hf X hX, h X⟩

private abbrev SmallSubsets (κ ell : Cardinal.{0}) :=
  {s : Set ell.out // #s < κ}

private def coneFilter (κ ell : Cardinal.{0}) (hκ : ℵ₀ ≤ κ) :
    Filter (SmallSubsets κ ell) where
  sets := {A | ∃ s : SmallSubsets κ ell, ∀ t : SmallSubsets κ ell, s.1 ⊆ t.1 → t ∈ A}
  univ_sets := ⟨⟨∅, by simpa using aleph0_pos.trans_le hκ⟩, fun _ _ ↦ Set.mem_univ _⟩
  sets_of_superset := fun ⟨s, hs⟩ hab ↦ ⟨s, fun t ht ↦ hab (hs t ht)⟩
  inter_sets := by
    rintro A B ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨⟨s.1 ∪ t.1, (mk_union_le _ _).trans_lt (add_lt_of_lt hκ s.2 t.2)⟩, ?_⟩
    intro u hu
    exact ⟨hs u (Set.subset_union_left.trans hu), ht u (Set.subset_union_right.trans hu)⟩

private lemma coneFilter_neBot (κ ell : Cardinal.{0}) (hκ : ℵ₀ ≤ κ) :
    (coneFilter κ ell hκ).NeBot := by
  apply Filter.neBot_iff.2
  intro h
  obtain ⟨s, hs⟩ := Filter.empty_mem_iff_bot.mpr h
  exact hs s (Set.Subset.rfl)

private lemma coneFilter_complete (κ ell : Cardinal.{0}) (hκ : κ.IsRegular) :
    IsCompleteFilter κ (coneFilter κ ell hκ.aleph0_le) := by
  intro J hJ A hA
  change ∀ j, ∃ s : SmallSubsets κ ell, ∀ t : SmallSubsets κ ell, s.1 ⊆ t.1 → t ∈ A j at hA
  choose s hs using hA
  refine ⟨⟨⋃ j, (s j).1, mk_iUnion_le_sum_mk.trans_lt
    (sum_lt_of_isRegular hκ hJ fun j ↦ (s j).2)⟩, ?_⟩
  intro t ht
  exact Set.mem_iInter.mpr fun j ↦ hs j t ((Set.subset_iUnion (fun j ↦ (s j).1) j).trans ht)

/-- Completeness selects a value even when the function is defined only on a large set. -/
private lemma exists_large_value {I A : Type} {δ : Cardinal.{0}} {U : Ultrafilter I}
    (hU : IsCardinalComplete δ U) (hA : #A < δ)
    {S : Set I} (hS : S ∈ U) (f : S → A) :
    ∃ a, {i | ∃ hi : i ∈ S, f ⟨i, hi⟩ = a} ∈ U := by
  classical
  by_contra! h
  have hCompl := hU A hA (fun a ↦ {i | ∃ hi : i ∈ S, f ⟨i, hi⟩ = a}ᶜ)
    (fun a ↦ Ultrafilter.compl_mem_iff_notMem.mpr (h a))
  obtain ⟨i, hi, hn⟩ := U.nonempty_of_mem (Filter.inter_mem (f := (U : Filter I)) hS hCompl)
  exact (Set.mem_iInter.mp hn (f ⟨i, hi⟩)) ⟨hi, rfl⟩

/-- The inverse of the endomorphism-set equivalence evaluates on a large fiber. -/
private lemma endPowHom_fiber {Ω I : Type} (hΩ : ℵ₀ ≤ #Ω) {U : Ultrafilter I}
    (hU : IsCardinalComplete (Order.succ (#Ω)) U) (f : I → Ω) :
    f ⁻¹' {(endPowHomEquivUltrafilter hΩ I).symm ⟨U, hU⟩ f} ∈ U := by
  have hI : ¬ IsEmpty I := by
    intro hi
    obtain ⟨i, -⟩ := U.nonempty_of_mem (Filter.univ_mem : Set.univ ∈ (U : Filter I))
    exact hi.false i
  unfold endPowHomEquivUltrafilter
  rw [dite_eq_right hI]
  have hf : ∃ a, f ⁻¹' {a} ∈ U := by
    simpa [Set.preimage] using exists_large_value hU (Order.lt_succ (#Ω)) (S := Set.univ)
      (Filter.univ_mem : Set.univ ∈ (U : Filter I)) (fun i ↦ f i)
  exact Classical.choose_spec hf

private lemma exists_presheaf_presentation (K : Type 1) [Category.{0} K]
    [IsLocallyPresentable.{0} K] :
    ∃ (D : Type) (_ : SmallCategory D) (L : (Dᵒᵖ ⥤ Type) ⥤ K)
      (N : K ⥤ Dᵒᵖ ⥤ Type), Nonempty (L ⊣ N) ∧ Nonempty N.FullyFaithful := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{0} K
  let P := (isCardinalPresentable K κ).FullSubcategory
  let D := SmallModel.{0} P
  let e : P ≌ D := equivSmallModel P
  let A : D ⥤ K := e.inverse ⋙ (isCardinalPresentable K κ).ι
  have : A.IsDense :=
    (Functor.IsDense.comp_left_iff_of_isEquivalence _ _).2 inferInstance
  exact ⟨D, inferInstance, shrinkYoneda.{0}.leftKanExtension A,
    restrictedShrinkYoneda.{0} A,
    ⟨Presheaf.restrictedShrinkYonedaAdjunction (shrinkYoneda.{0}.leftKanExtensionUnit A)⟩,
    ⟨Functor.FullyFaithful.ofFullyFaithful _⟩⟩

private abbrev Sections {D : Type} [SmallCategory D] (F : D ⥤ Type) :=
  Σ d : D, F.obj d

private abbrev subSections {D : Type} [SmallCategory D] {F : D ⥤ Type}
    (B : Subfunctor F) : Set (Sections F) :=
  {x | x.2 ∈ B.obj x.1}

private def sectionsEquiv {D : Type} [SmallCategory D] {F : D ⥤ Type}
    (B : Subfunctor F) : Sections B.toFunctor ≃ subSections B where
  toFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  invFun x := ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
  left_inv := by rintro ⟨d, x, hx⟩; rfl
  right_inv := by rintro ⟨⟨d, x⟩, hx⟩; rfl

private lemma mk_sections_range {D : Type} [SmallCategory D]
    {F G : D ⥤ Type} (f : F ⟶ G) : #(subSections (Subfunctor.range f)) ≤ #(Sections F) := by
  apply Cardinal.mk_le_of_surjective (f := fun (x : Sections F) ↦
    (⟨⟨x.1, f.app x.1 x.2⟩, ⟨x.2, rfl⟩⟩ : subSections (Subfunctor.range f)))
  rintro ⟨⟨d, x⟩, y, hy⟩
  exact ⟨⟨d, y⟩, Subtype.ext (congrArg (Sigma.mk d) hy)⟩

private lemma mk_sections_ofSection {D : Type} [SmallCategory D]
    {F : Dᵒᵖ ⥤ Type} {d : Dᵒᵖ} (x : F.obj d) :
    #(subSections (Subfunctor.ofSection x)) ≤ #(Arrow Dᵒᵖ) := by
  calc
    _ ≤ #(Σ e : Dᵒᵖ, d ⟶ e) := by
      apply Cardinal.mk_le_of_surjective (f := fun (f : Σ e : Dᵒᵖ, d ⟶ e) ↦
        (⟨⟨f.1, F.map f.2 x⟩, ⟨f.2, rfl⟩⟩ : subSections (Subfunctor.ofSection x)))
      rintro ⟨⟨e, y⟩, f, hf⟩
      exact ⟨⟨e, f⟩, Subtype.ext (congrArg (Sigma.mk e) hf)⟩
    _ ≤ _ := Cardinal.mk_le_of_injective (f := fun f : Σ e : Dᵒᵖ, d ⟶ e ↦ Arrow.mk f.2)
      (by rintro ⟨e, f⟩ ⟨e', f'⟩ h; cases h; rfl)

private abbrev CodeCategory (κ : Cardinal.{0}) :=
  InducedCategory (Type) (fun s : Set κ.out ↦ (↥s : Type))

private abbrev decode {D : Type} [SmallCategory D] {κ : Cardinal.{0}}
    (F : D ⥤ CodeCategory κ) : D ⥤ Type :=
  F ⋙ inducedFunctor _

/-- Transport each fiber to a subset of the common cardinal bound. -/
private lemma exists_code {D : Type} [SmallCategory D] {κ : Cardinal.{0}}
    (F : D ⥤ Type) (hF : #(Sections F) ≤ κ) :
    ∃ G : D ⥤ CodeCategory κ, Nonempty (F ≅ decode G) := by
  have hle : #(Sections F) ≤ #κ.out := by simpa using hF
  obtain ⟨code⟩ := (Cardinal.le_def _ _).mp hle
  let embed (d : D) : F.obj d ↪ κ.out :=
    ⟨fun x ↦ code ⟨d, x⟩, fun _ _ h ↦ by cases code.injective h; rfl⟩
  let e (d : D) : F.obj d ≃ Set.range (embed d) := Equiv.ofInjective _ (embed d).injective
  let G : D ⥤ CodeCategory κ :=
    { obj := fun d ↦ Set.range (embed d)
      map := fun {d d'} f ↦ InducedCategory.homMk (↾fun x ↦ e d' (F.map f ((e d).symm x)))
      map_id := by
        intro d
        apply InducedCategory.hom_ext
        ext x
        simp
      map_comp := by
        intro d d' d'' f g
        apply InducedCategory.hom_ext
        ext x
        simp }
  refine ⟨G, ⟨NatIso.ofComponents (fun d ↦ (e d).toIso) ?_⟩⟩
  intro d d' f
  ext x
  change e d' (F.map f x) = e d' (F.map f ((e d).symm (e d x)))
  rw [Equiv.symm_apply_apply]

/-- Lemma VII.3.1, using the small type of coded maps out of the fixed presheaf. -/
private lemma exists_local_retractions {K : Type 1} [Category.{0} K] [HasProducts.{0} K]
    {D : Type} [SmallCategory D] {L : (D ⥤ Type) ⥤ K} {N : K ⥤ D ⥤ Type}
    (adj : L ⊣ N) (ff : N.FullyFaithful)
    (C : ObjectProperty K) (hprod : ∀ J : Type, C.IsClosedUnderLimitsOfShape (Discrete J))
    (X : K)
    (hX : ∀ ⦃Y Z : K⦄ (f : Y ⟶ Z), (∀ W, C W → IsInjectiveWrt f W) → IsInjectiveWrt f X)
    (κ : Cardinal.{0}) :
    ∃ (P : K) (_ : C P) (p : X ⟶ P),
      ∀ (B : Subfunctor (N.obj P)) (hB : Subfunctor.range (N.map p) ≤ B),
        #(Sections B.toFunctor) < κ →
        ∃ r : B.toFunctor ⟶ N.obj X, Subfunctor.lift (N.map p) hB ≫ r = 𝟙 (N.obj X) := by
  classical
  let S := Σ F : D ⥤ CodeCategory κ, N.obj X ⟶ decode F
  let T {Y : K} (f : X ⟶ Y) : Set S :=
    {b | ∃ g : decode b.1 ⟶ N.obj Y, b.2 ≫ g = N.map f}
  let J := {t : Set S // ∃ (Y : K) (_ : C Y) (f : X ⟶ Y), T f = t}
  choose Y hY f hf using fun t : J ↦ t.2
  let P := ∏ᶜ Y
  let p : X ⟶ P := Pi.lift f
  let := hprod J
  refine ⟨P, C.prop_pi Y hY, p, ?_⟩
  intro B hB hsmall
  let b := Subfunctor.lift (N.map p) hB
  obtain ⟨G, ⟨e⟩⟩ := exists_code B.toFunctor hsmall.le
  let c : S := ⟨G, b ≫ e.hom⟩
  have hfactor {Z : K} (hZ : C Z) (g : X ⟶ Z) :
      ∃ k : B.toFunctor ⟶ N.obj Z, b ≫ k = N.map g := by
    let j : J := ⟨T g, Z, hZ, g, rfl⟩
    have hc : c ∈ T (f j) := by
      refine ⟨e.inv ≫ B.ι ≫ N.map (Pi.π Y j), ?_⟩
      change (b ≫ e.hom) ≫ _ = _
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [← Category.assoc, Subfunctor.lift_ι, ← N.map_comp, Pi.lift_comp_π]
    rw [hf j] at hc
    obtain ⟨k, hk⟩ := hc
    exact ⟨e.hom ≫ k, (Category.assoc _ _ _).symm.trans hk⟩
  let := ff.full
  let := ff.faithful
  let eX : L.obj (N.obj X) ≅ X := asIso (adj.counit.app X)
  let u : X ⟶ L.obj B.toFunctor := eX.inv ≫ L.map b
  have hu (Z : K) (hZ : C Z) : IsInjectiveWrt u Z := by
    intro g
    obtain ⟨k, hk⟩ := hfactor hZ g
    refine ⟨(adj.homEquiv _ _).symm k, ?_⟩
    have h := congrArg (adj.homEquiv _ Z).symm hk
    rw [adj.homEquiv_naturality_left_symm] at h
    have hg : (adj.homEquiv (N.obj X) Z).symm (N.map g) = eX.hom ≫ g := by
      calc
        _ = (adj.homEquiv (N.obj X) X).symm (𝟙 (N.obj X)) ≫ g :=
          by simpa only [Category.id_comp] using
            (adj.homEquiv_naturality_right_symm (𝟙 (N.obj X)) g)
        _ = _ := by rw [adj.homEquiv_symm_id]; rfl
    rw [hg] at h
    simp [u, Category.assoc, h]
  obtain ⟨r, hr⟩ := hX u hu (𝟙 X)
  refine ⟨adj.homEquiv _ _ r, ?_⟩
  apply (adj.homEquiv _ X).symm.injective
  rw [adj.homEquiv_naturality_left_symm, Equiv.symm_apply_apply, adj.homEquiv_symm_id]
  have hh := congrArg (fun t ↦ eX.hom ≫ t) hr
  change L.map b ≫ r = eX.hom
  simpa [u] using hh

/-- The subpresheaf generated by the range of a map and a specified set of sections. -/
private def generated {D : Type} [SmallCategory D] {F G : Dᵒᵖ ⥤ Type}
    (f : F ⟶ G) (S : Set (Sections G)) : Subfunctor G :=
  Subfunctor.range f ⊔ ⨆ x : S, Subfunctor.ofSection x.1.2

private lemma generated_small {D : Type} [SmallCategory D] {F G : Dᵒᵖ ⥤ Type}
    {κ : Cardinal.{0}} (hκ : κ.IsRegular) (hD : #(Arrow Dᵒᵖ) < κ)
    (f : F ⟶ G) (hF : #(Sections F) < κ) (S : Set (Sections G)) (hS : #S < κ) :
    #(Sections (generated f S).toFunctor) < κ := by
  rw [Cardinal.mk_congr (sectionsEquiv (generated f S))]
  have heq : subSections (generated f S) =
      subSections (Subfunctor.range f) ∪ ⋃ x : S, subSections (Subfunctor.ofSection x.1.2) := by
    ext x
    change x.2 ∈ (Subfunctor.range f).obj x.1 ∪
        (⨆ x : S, Subfunctor.ofSection x.1.2).obj x.1 ↔ _
    simp [subSections, Subfunctor.iSup_obj]
  rw [heq]
  apply (mk_union_le _ _).trans_lt
  exact add_lt_of_lt hκ.aleph0_le ((mk_sections_range f).trans_lt hF)
    (mk_iUnion_le_sum_mk.trans_lt
      (sum_lt_of_isRegular hκ hS fun x ↦ (mk_sections_ofSection x.1.2).trans_lt hD))

/-- Theorem VII.4.1, backward direction. Glue the local retractions using a fine ultrafilter. -/
private lemma p7_of_starPrinciple : StarPrinciple → P7 := by
  classical
  intro hStar K _ _ C _ hprod hretract
  apply (isInjectivityClass_iff_eq_hull C).2
  intro X hX
  obtain ⟨D, _, L, N, ⟨adj⟩, ⟨ff⟩⟩ := exists_presheaf_presentation K
  let : Reflective N := { toFull := ff.full, toFaithful := ff.faithful, L := L, adj := adj }
  let : HasLimitsOfSize.{0, 0} K := hasLimits_of_reflective N
  let ρ := max ℵ₀ (max #(Sections (N.obj X)) #(Arrow Dᵒᵖ))
  have hρ : ℵ₀ ≤ ρ := le_max_left _ _
  have hXρ : #(Sections (N.obj X)) ≤ ρ := (le_max_left _ _).trans (le_max_right _ _)
  have hDρ : #(Arrow Dᵒᵖ) ≤ ρ := (le_max_right _ _).trans (le_max_right _ _)
  let τ := Order.succ ρ
  choose P hP p hlocal using
    fun (κ : Cardinal.{0}) (_ : τ ≤ κ) (_ : κ.IsRegular) ↦
      exists_local_retractions adj ff C hprod X hX κ
  let lam κ (hτ : τ ≤ κ) (hreg : κ.IsRegular) :=
    max κ #(Sections (N.obj (P κ hτ hreg)))
  obtain ⟨J, _, κ, hτ, hreg, U, hU, hfine⟩ :=
    hStar ρ τ hρ (Order.lt_succ _) lam (fun _ _ _ ↦ le_max_left _ _)
  let Q j := P (κ j) (hτ j) (hreg j)
  let q (j : J) : X ⟶ Q j := p (κ j) (hτ j) (hreg j)
  let ell j := lam (κ j) (hτ j) (hreg j)
  let I := Σ j : J, SmallSubsets (κ j) (ell j)
  have hρκ (j : J) : ρ < κ j := (Order.lt_succ ρ).trans_le (hτ j)
  have hCode (j : J) : #(Sections (N.obj (Q j))) ≤ #(ell j).out := by
    rw [mk_out]
    exact le_max_right _ _
  let code (j : J) := Classical.choice ((Cardinal.le_def _ _).mp (hCode j))
  let S (i : I) : Set (Sections (N.obj (Q i.1))) := code i.1 ⁻¹' i.2.1
  let B (i : I) := generated (N.map (q i.1)) (S i)
  have hRange (i : I) : Subfunctor.range (N.map (q i.1)) ≤ B i := le_sup_left
  have hB (i : I) : #(Sections (B i).toFunctor) < κ i.1 := by
    apply generated_small (hreg i.1) (hDρ.trans_lt (hρκ i.1)) _
      (hXρ.trans_lt (hρκ i.1))
    exact (Cardinal.mk_le_of_injective
      (f := fun x : S i ↦ (⟨code i.1 x.1, x.2⟩ : i.2.1))
      (fun x y h ↦ Subtype.ext ((code i.1).injective (congrArg Subtype.val h)))).trans_lt i.2.2
  choose r hr using fun i : I ↦ hlocal (κ i.1) (hτ i.1) (hreg i.1) (B i) (hRange i) (hB i)
  let P' := ∏ᶜ Q
  let p' : X ⟶ P' := Pi.lift q
  let π (j : J) := N.map (Pi.π Q j)
  let Good (d : Dᵒᵖ) (y : (N.obj P').obj d) : Set I :=
    {i | (π i.1).app d y ∈ (B i).obj d}
  have hGood (d : Dᵒᵖ) (y : (N.obj P').obj d) : Good d y ∈ U := by
    let a (j : J) : SmallSubsets (κ j) (ell j) :=
      ⟨{code j ⟨d, (π j).app d y⟩}, by simpa using one_lt_aleph0.trans_le (hreg j).aleph0_le⟩
    apply Filter.mem_of_superset (f := (U : Filter I)) (hfine a)
    intro i hi
    let x : S i := ⟨⟨d, (π i.1).app d y⟩, hi (Set.mem_singleton _)⟩
    apply (le_sup_right (a := Subfunctor.range (N.map (q i.1))) :
      (⨆ x : S i, Subfunctor.ofSection x.1.2) ≤ B i) d
    exact (le_iSup (fun x : S i ↦ Subfunctor.ofSection x.1.2) x) d
      (Subfunctor.mem_ofSection_obj x.1.2)
  have hsmall (d : Dᵒᵖ) : #((N.obj X).obj d) < τ :=
    ((Cardinal.mk_le_of_injective (f := fun x : (N.obj X).obj d ↦
      (⟨d, x⟩ : Sections (N.obj X))) (by intro a b h; cases h; rfl)).trans hXρ).trans_lt
        (Order.lt_succ ρ)
  let value (d : Dᵒᵖ) (y : (N.obj P').obj d) (i : Good d y) : (N.obj X).obj d :=
    (r i.1).app d ⟨(π i.1.1).app d y, i.2⟩
  choose select hselect using fun d y ↦ exists_large_value hU (hsmall d) (hGood d y) (value d y)
  let R : N.obj P' ⟶ N.obj X :=
    { app := fun d ↦ ↾select d
      naturality := by
        intro d e f
        ext y
        change select e ((N.obj P').map f y) = (N.obj X).map f (select d y)
        obtain ⟨i, ⟨he, hye⟩, ⟨hd, hyd⟩⟩ := U.nonempty_of_mem
          (Filter.inter_mem (f := (U : Filter I)) (hselect e ((N.obj P').map f y)) (hselect d y))
        rw [← hye, ← hyd]
        have hn := NatTrans.naturality_apply (r i) f (⟨(π i.1).app d y, hd⟩ : (B i).toFunctor.obj d)
        change value e _ ⟨i, he⟩ = (N.obj X).map f (value d y ⟨i, hd⟩)
        rw [← hn]
        apply congrArg ((r i).app e)
        apply Subtype.ext
        exact NatTrans.naturality_apply (π i.1) f y }
  have hsplit : N.map p' ≫ R = 𝟙 (N.obj X) := by
    ext d x
    change select d ((N.map p').app d x) = x
    obtain ⟨i, hi, hx⟩ := U.nonempty_of_mem (hselect d ((N.map p').app d x))
    rw [← hx]
    have hq : N.map p' ≫ π i.1 = N.map (q i.1) := by
      rw [← N.map_comp, Pi.lift_comp_π]
    have h := congrArg (fun f : N.obj X ⟶ N.obj X ↦ f.app d x) (hr i)
    change (r i).app d ⟨(N.map (q i.1)).app d x, _⟩ = x at h
    refine Eq.trans (congrArg ((r i).app d) (Subtype.ext ?_)) h
    exact congrArg (fun f : N.obj X ⟶ N.obj (Q i.1) ↦ f.app d x) hq
  have hs : p' ≫ ff.preimage R = 𝟙 X := ff.map_injective (by simpa using hsplit)
  let := hprod J
  exact hretract ⟨p', ff.preimage R, hs⟩ (C.prop_pi Q (fun j ↦ hP (κ j) (hτ j) (hreg j)))

-- Composition in `SingleObj` is reversed multiplication, as required for a left action.
private abbrev EndSets (Ω : Type) := SingleObj (Function.End Ω) ⥤ Type

private def actionFunctor (Ω A : Type) [MulAction (Function.End Ω) A] : EndSets Ω where
  obj _ := A
  map m := ↾fun x ↦ (show Function.End Ω from m) • x
  map_id _ := by
    ext x
    exact one_smul (Function.End Ω) x
  map_comp m n := by
    ext x
    exact mul_smul (show Function.End Ω from n) (show Function.End Ω from m) x

private def reducedSetoid {I Ω : Type} (F : Filter I) : Setoid (I → Ω) where
  r f g := {i | f i = g i} ∈ F
  iseqv := by
    constructor
    · intro f
      simp
    · intro f g h
      exact Filter.mem_of_superset h (fun _ hi ↦ hi.symm)
    · intro f g t h₁ h₂
      exact Filter.mem_of_superset (Filter.inter_mem h₁ h₂) (fun _ hi ↦ hi.1.trans hi.2)

private abbrev ReducedPower {I : Type} (Ω : Type) (F : Filter I) :=
  Quotient (reducedSetoid (Ω := Ω) F)

private instance reducedAction {I Ω : Type} (F : Filter I) :
    MulAction (Function.End Ω) (ReducedPower Ω F) where
  smul m := Quotient.map (fun f ↦ m ∘ f) (by
    intro f g h
    change {i | m (f i) = m (g i)} ∈ F
    exact Filter.mem_of_superset (show {i | f i = g i} ∈ F from h) (fun _ hi ↦ congrArg m hi))
  one_smul q := Quotient.inductionOn q (fun _ ↦ rfl)
  mul_smul m n q := Quotient.inductionOn q (fun _ ↦ rfl)

private def reducedConst {I Ω : Type} (F : Filter I) :
    actionFunctor Ω Ω ⟶ actionFunctor Ω (ReducedPower Ω F) :=
  SingleObj.natTrans (↾fun x ↦ Quotient.mk _ (fun _ ↦ x)) (by intro m; ext x; rfl)

/-- Every small product of retracts of products of the generators is again such a retract. -/
private def productRetracts {K : Type 1} [Category.{0} K] [HasProducts.{0} K]
    {A : Type 1} (Q : A → K) : ObjectProperty K :=
  fun X ↦ ∃ (J : Type) (a : J → A), Nonempty (Retract X (∏ᶜ fun j ↦ Q (a j)))

private lemma productRetracts_retract {K : Type 1} [Category.{0} K] [HasProducts.{0} K]
    {A : Type 1} (Q : A → K) {X Y : K} (r : Retract X Y) :
    productRetracts Q Y → productRetracts Q X := by
  rintro ⟨J, a, ⟨s⟩⟩
  exact ⟨J, a, ⟨r.trans s⟩⟩

private lemma productRetracts_product {K : Type 1} [Category.{0} K] [HasProducts.{0} K]
    {A : Type 1} (Q : A → K) (J : Type) :
    (productRetracts Q).IsClosedUnderLimitsOfShape (Discrete J) where
  limitsOfShape_le := by
    rintro X ⟨c⟩
    let Y (j : J) := c.diag.obj (Discrete.mk j)
    choose I a hr using fun j : J ↦ c.prop_diag_obj (Discrete.mk j)
    let r (j : J) := (hr j).some
    let T (j : J) (i : I j) := Q (a j i)
    let rprod : Retract (∏ᶜ Y) (∏ᶜ fun j ↦ ∏ᶜ T j) :=
      ⟨Limits.Pi.map (fun j ↦ (r j).i), Limits.Pi.map (fun j ↦ (r j).r), by
        rw [Limits.Pi.map_comp_map]
        simpa only [Retract.retract] using Limits.Pi.map_id (f := Y)⟩
    have := c.hasLimit
    let e := (c.isLimit.conePointUniqueUpToIso (limit.isLimit c.diag)) ≪≫
      (Pi.isoLimit (X := c.diag)).symm
    exact ⟨Σ j : J, I j, fun i ↦ a i.1 i.2,
      ⟨e.retract.trans (rprod.trans (piPiIso I T).retract)⟩⟩

private lemma productRetracts_generator {K : Type 1} [Category.{0} K] [HasProducts.{0} K]
    {A : Type 1} (Q : A → K) (a : A) : productRetracts Q (Q a) :=
  ⟨PUnit.{1}, fun _ ↦ a, ⟨(productUniqueIso (fun _ : PUnit.{1} ↦ Q a)).symm.retract⟩⟩

/-- Proposition VII.2.1, Step 2, for the upper-cone filters. -/
private lemma action_in_hull {Ω : Type} {τ : Cardinal.{0}}
    (lam : (κ : Cardinal.{0}) → τ ≤ κ → κ.IsRegular → Cardinal.{0}) :
    let A := {κ : Cardinal.{0} // τ ≤ κ ∧ κ.IsRegular}
    let Q (a : A) := actionFunctor Ω (ReducedPower Ω
      (coneFilter a.1 (lam a.1 a.2.1 a.2.2) a.2.2.aleph0_le))
    ∀ ⦃X Y : EndSets Ω⦄ (u : X ⟶ Y),
      (∀ Z, productRetracts Q Z → IsInjectiveWrt u Z) →
      IsInjectiveWrt u (actionFunctor Ω Ω) := by
  intro A Q X Y u hu f
  let d := SingleObj.star (Function.End Ω)
  let β := max (max ℵ₀ τ) (max #(Function.End Ω × Y.obj d) #(X.obj d))
  let κ := Order.succ β
  have hκ : κ.IsRegular := isRegular_succ ((le_max_left ℵ₀ τ).trans (le_max_left _ _))
  have hτ : τ ≤ κ := ((le_max_right ℵ₀ τ).trans (le_max_left _ _)).trans (Order.le_succ _)
  let a : A := ⟨κ, hτ, hκ⟩
  let F := coneFilter κ (lam κ hτ hκ) hκ.aleph0_le
  let dconst : actionFunctor Ω Ω ⟶ Q a := reducedConst F
  obtain ⟨g, hg⟩ := hu (Q a) (productRetracts_generator Q a) (f ≫ dconst)
  change u ≫ g = f ≫ dconst at hg
  have hrep (v : Y.obj d) :
      ∃ t : SmallSubsets κ (lam κ hτ hκ) → Ω, Quotient.mk (reducedSetoid F) t = g.app d v :=
    Quotient.exists_rep _
  choose t ht using hrep
  have heqv (m : Function.End Ω) (v : Y.obj d) :
      {s | t (Y.map (show d ⟶ d from m) v) s = m (t v s)} ∈ F := by
    let m' : d ⟶ d := m
    have hn := NatTrans.naturality_apply g m' v
    rw [← ht (Y.map m' v), ← ht v] at hn
    exact Quotient.exact (s := reducedSetoid F) hn
  have hext (x : X.obj d) :
      {s | t (u.app d x) s = f.app d x} ∈ F := by
    apply Quotient.exact (s := reducedSetoid F)
    rw [ht]
    exact congrArg (fun k : X ⟶ Q a ↦ k.app d x) hg
  have hEqvSize : #(Function.End Ω × Y.obj d) < κ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (Order.lt_succ β)
  have hExtSize : #(X.obj d) < κ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt (Order.lt_succ β)
  have hEqv := coneFilter_complete _ _ hκ _ hEqvSize _ (fun z ↦ heqv z.1 z.2)
  have hExt := coneFilter_complete _ _ hκ _ hExtSize _ hext
  let : F.NeBot := coneFilter_neBot _ _ hκ.aleph0_le
  obtain ⟨s, hs₁, hs₂⟩ := Filter.nonempty_of_mem (Filter.inter_mem (f := F) hEqv hExt)
  refine ⟨SingleObj.natTrans (↾fun v ↦ t v s) (fun m ↦ ?_), ?_⟩
  · ext v
    exact Set.mem_iInter.mp hs₁ (m, v)
  · apply NatTrans.ext
    funext j
    cases j
    ext x
    exact Set.mem_iInter.mp hs₂ x

/-- Theorem VII.4.1, forward direction. Evaluate on the product of the reduced powers
to obtain a fine ultrafilter. -/
private lemma starPrinciple_of_p7 : P7 → StarPrinciple := by
  classical
  intro hP7 ρ τ hρ _ lam _
  let Ω := ρ.out
  have hΩ : ℵ₀ ≤ #Ω := by simpa [Ω] using hρ
  let : Infinite Ω := aleph0_le_mk_iff.mp hΩ
  let A := {κ : Cardinal.{0} // τ ≤ κ ∧ κ.IsRegular}
  let F (a : A) := coneFilter a.1 (lam a.1 a.2.1 a.2.2) a.2.2.aleph0_le
  let Q (a : A) := actionFunctor Ω (ReducedPower Ω (F a))
  let C := productRetracts Q
  have hC : C.IsClosedUnderIsomorphisms :=
    ⟨fun e h ↦ productRetracts_retract Q e.symm.retract h⟩
  have hInj := hP7 (EndSets Ω) C hC (productRetracts_product Q) (fun _ _ r ↦ productRetracts_retract Q r)
  have hObj : C (actionFunctor Ω Ω) :=
    (isInjectivityClass_iff_eq_hull C).1 hInj _ (action_in_hull lam)
  obtain ⟨J, a, ⟨r⟩⟩ := hObj
  let κ (j : J) := (a j).1
  let hτ (j : J) : τ ≤ κ j := (a j).2.1
  let hreg (j : J) : (κ j).IsRegular := (a j).2.2
  let Ij (j : J) := SmallSubsets (κ j) (lam (κ j) (hτ j) (hreg j))
  let I := Σ j : J, Ij j
  let d := SingleObj.star (Function.End Ω)
  let W : EndSets Ω :=
    { obj := fun _ ↦ ∀ j, ReducedPower Ω (F (a j))
      map := fun m ↦ ↾fun x j ↦ (Q (a j)).map m (x j)
      map_id := by
        intro b
        ext x j
        exact one_smul (Function.End Ω) (x j)
      map_comp := by
        intro b c e m n
        ext x j
        exact mul_smul (show Function.End Ω from n) (show Function.End Ω from m) (x j) }
  let π (j : J) : W ⟶ Q (a j) := SingleObj.natTrans (↾fun x ↦ x j) (fun _ ↦ rfl)
  let eval : W ⟶ actionFunctor Ω Ω := Pi.lift π ≫ r.r
  let pack (f : I → Ω) : W.obj d := fun j ↦ Quotient.mk (reducedSetoid (F (a j))) (fun s ↦ f ⟨j, s⟩)
  let h : EndHom Ω (I → Ω) Ω :=
    ⟨fun f ↦ eval.app d (pack f), fun m f ↦ NatTrans.naturality_apply eval m (pack f)⟩
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne Ω
  have hJ : Nonempty J := by
    obtain ⟨i, -⟩ := mem_range_of_endHom (inferInstance : Nontrivial Ω) h (fun _ ↦ x₁)
    exact ⟨i.1⟩
  let e := endPowHomEquivUltrafilter hΩ I
  let U := (e h).1
  have hComplete : IsCardinalComplete (Order.succ ρ) U := by
    simpa [Ω] using (e h).2
  refine ⟨J, hJ, κ, hτ, hreg, U, hComplete, ?_⟩
  intro b
  let E : Set I := {i | (b i.1).1 ⊆ i.2.1}
  let χ (i : I) := if i ∈ E then x₁ else x₀
  have hpack : pack χ = pack (fun _ ↦ x₁) := by
    funext j
    apply Quotient.sound
    refine ⟨b j, fun s hs ↦ ?_⟩
    exact ite_eq_left (show (⟨j, s⟩ : I) ∈ E from hs)
  have hχ : h χ = x₁ := by
    calc
      h χ = h (fun _ ↦ x₁) := congrArg (eval.app d) hpack
      _ = x₁ := by
        obtain ⟨_, ht⟩ := mem_range_of_endHom (inferInstance : Nontrivial Ω) h (fun _ ↦ x₁)
        exact ht.symm
  have hf := endPowHom_fiber hΩ (e h).2 χ
  change χ ⁻¹' {e.symm (e h) χ} ∈ U at hf
  rw [e.symm_apply_apply, hχ] at hf
  apply Filter.mem_of_superset (f := (U : Filter I)) hf
  intro i hi
  change χ i = x₁ at hi
  change i ∈ E
  by_contra hn
  exact hne ((ite_eq_right hn).symm.trans hi)

/-- The filter extension in Proposition VII.3.2 gives a fine ultrafilter with one index. -/
private lemma starPrinciple_of_asc : ASC_infty → StarPrinciple := by
  intro hASC ρ τ hρ _ lam _
  let δ := Order.succ (max ρ τ)
  have hρδ : ρ < δ := (le_max_left ρ τ).trans_lt (Order.lt_succ _)
  obtain ⟨κ, hδκ, hκ, hExt⟩ := hASC δ (hρ.trans_lt hρδ)
    (isRegular_succ (hρ.trans (le_max_left ρ τ)))
  have hτκ : τ ≤ κ := (le_max_right ρ τ).trans ((Order.le_succ _).trans hδκ)
  let ell := lam κ hτκ hκ
  let I := SmallSubsets κ ell
  obtain ⟨U, hUF, hU⟩ := hExt I _ (coneFilter_neBot κ ell hκ.aleph0_le)
    (coneFilter_complete κ ell hκ)
  let embed : I → Σ _ : PUnit.{1}, I := fun s ↦ ⟨PUnit.unit, s⟩
  refine ⟨PUnit.{1}, ⟨PUnit.unit⟩, fun _ ↦ κ, fun _ ↦ hτκ, fun _ ↦ hκ,
    U.map embed, ?_, ?_⟩
  · intro J hJ A hA
    change embed ⁻¹' (⋂ j, A j) ∈ U
    rw [Set.preimage_iInter]
    exact hU J (hJ.trans_le (Order.succ_le_of_lt hρδ)) _ (fun j ↦ hA j)
  · intro a
    change embed ⁻¹' _ ∈ U
    exact hUF ⟨a PUnit.unit, fun _ hs ↦ hs⟩

/-- The lower bound of Proposition VII.2.1 follows by applying the fine-ultrafilter principle
with `lam κ = κ`. -/
private lemma measurable_above_of_starPrinciple :
    StarPrinciple → ∀ ρ : Cardinal.{0}, ℵ₀ ≤ ρ → ∃ κ : Cardinal.{0}, ρ < κ ∧ IsMeasurableCardinal κ := by
  classical
  intro hStar ρ hρ
  obtain ⟨J, _, κ, hτ, hreg, U, hU, hfine⟩ :=
    hStar ρ (Order.succ ρ) hρ (Order.lt_succ _) (fun κ _ _ ↦ κ) (fun _ _ _ ↦ le_rfl)
  let I := Σ j : J, SmallSubsets (κ j) (κ j)
  have hΩ : ℵ₀ ≤ #ρ.out := by simpa using hρ
  have hComplete : IsCardinalComplete (Order.succ (#ρ.out)) U := by simpa using hU
  by_contra hNo
  have hNo' : ¬ ∃ μ : Cardinal.{0}, #ρ.out < μ ∧ IsMeasurableCardinal μ := by
    simpa using hNo
  let h := (endPowHomEquivUltrafilter hΩ I).symm ⟨U, hComplete⟩
  obtain ⟨i, hi, -⟩ := existsUnique_coordEval_of_no_measurable hΩ hNo' I h
  obtain ⟨x, hx⟩ := Cardinal.compl_nonempty_of_mk_lt_mk
    (show #i.2.1 < #(κ i.1).out by simpa using i.2.2)
  let a (j : J) : SmallSubsets (κ j) (κ j) :=
    if e : i.1 = j then
      ⟨{e ▸ x}, by simpa using one_lt_aleph0.trans_le (hreg j).aleph0_le⟩
    else ⟨∅, by simpa using aleph0_pos.trans_le (hreg j).aleph0_le⟩
  have hmiss : i ∉ {p : I | (a p.1).1 ⊆ p.2.1} := by
    intro hm
    exact hx (hm (by simp [a]))
  let : Infinite ρ.out := aleph0_le_mk_iff.mp hΩ
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne ρ.out
  let f (p : I) := if p = i then x₀ else x₁
  have hf := endPowHom_fiber hΩ hComplete f
  change f ⁻¹' {h f} ∈ U at hf
  rw [hi] at hf
  have hs : ({i} : Set I) ∈ U := by
    apply Filter.mem_of_superset (f := (U : Filter I)) hf
    intro p hp
    change f p = f i at hp
    by_contra hp'
    exact hne (by simpa [f, show p ≠ i from hp'] using hp.symm)
  obtain ⟨p, hp, ha⟩ := U.nonempty_of_mem (Filter.inter_mem (f := (U : Filter I)) hs (hfine a))
  exact hmiss ((Set.mem_singleton_iff.mp hp) ▸ ha)

/-- Main theorem matching `LPAC.Challenges.Problem07.problem07_main`. -/
theorem problem07_main :
    (P7 ↔ StarPrinciple) ∧
    (ASC_infty → P7) ∧
    (P7 → ∀ ρ : Cardinal.{0}, ℵ₀ ≤ ρ → ∃ κ : Cardinal.{0}, ρ < κ ∧ IsMeasurableCardinal κ) :=
  ⟨⟨starPrinciple_of_p7, p7_of_starPrinciple⟩,
   fun h ↦ p7_of_starPrinciple (starPrinciple_of_asc h),
   fun h ↦ measurable_above_of_starPrinciple (starPrinciple_of_p7 h)⟩

end LPAC.Problem07
