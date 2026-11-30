import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.Topology.Category.TopCat.Limits.Products
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import Mathlib.CategoryTheory.Limits.Filtered
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.SetTheory.Cardinal.Arithmetic
import LPAC.Defs.Injectivity

open CategoryTheory CategoryTheory.Limits LPAC.Defs Cardinal Set

namespace LPAC.Problem08a

/-- The property of being a preconnected topological space in `TopCat.{u}`. -/
private abbrev connectedTop.{u} : ObjectProperty TopCat.{u} :=
  fun X ↦ PreconnectedSpace X

/-- Blueprint Step 1: Preconnectedness is closed under isomorphisms in `TopCat`. -/
private lemma connectedTop_isClosedUnderIsomorphisms.{u} :
    connectedTop.{u}.IsClosedUnderIsomorphisms := by
  constructor
  intro X Y e hX
  have : PreconnectedSpace X := hX
  let h := TopCat.homeoOfIso e
  exact h.surjective.denseRange.preconnectedSpace h.continuous

/-- Blueprint Step 2: Preconnectedness is closed under small products in `TopCat`. -/
private lemma connectedTop_isClosedUnderProducts.{u} (J : Type u) :
    connectedTop.{u}.IsClosedUnderLimitsOfShape (Discrete J) := by
  constructor
  rintro X ⟨p⟩
  let F : J → TopCat.{u} := fun j ↦ p.diag.obj ⟨j⟩
  have (j : J) : PreconnectedSpace (F j) := p.prop_diag_obj ⟨j⟩
  let e : p.diag ≅ Discrete.functor F := Discrete.natIsoFunctor
  let hp := (IsLimit.postcomposeHomEquiv e p.cone).symm p.isLimit
  have hProduct : connectedTop (TopCat.piFan F).pt := by
    change PreconnectedSpace (∀ j, F j)
    infer_instance
  exact connectedTop_isClosedUnderIsomorphisms.of_iso
    ((TopCat.piFanIsLimit F).conePointUniqueUpToIso hp) hProduct

/-- Blueprint Step 3: Preconnectedness is closed under small filtered colimits in `TopCat`. -/
private lemma connectedTop_isClosedUnderFilteredColimits.{u}
    (J : Type u) [SmallCategory J] [IsFiltered J] :
    connectedTop.{u}.IsClosedUnderColimitsOfShape J := by
  constructor
  rintro X ⟨p⟩
  change PreconnectedSpace X
  apply preconnectedSpace_of_forall_constant
  intro f hf x y
  have hp := isColimitOfPreserves (forget TopCat.{u}) p.isColimit
  obtain ⟨k, x', y', hx, hy⟩ := Types.FilteredColimit.jointly_surjective_of_isColimit₂ hp x y
  change p.ι.app k x' = x at hx
  change p.ι.app k y' = y at hy
  have : PreconnectedSpace (p.diag.obj k) := p.prop_diag_obj k
  rw [← hx, ← hy]
  exact (hf.comp (p.ι.app k).hom.continuous).isConst_of_preconnectedSpace x' y'

/-- Co-`<κ` topology on a type `α` of infinite cardinality `κ`:
open sets are `∅` and sets whose complement has cardinality `< #α`. -/
@[instance_reducible]
private def coSmallTopology.{u} (α : Type u) (hinf : ℵ₀ ≤ Cardinal.mk α) :
    TopologicalSpace α where
  IsOpen s := s = ∅ ∨ Cardinal.mk (sᶜ : Set α) < Cardinal.mk α
  isOpen_univ := Or.inr (by simpa using (Cardinal.aleph0_pos.trans_le hinf))
  isOpen_inter s t hs ht := by
    rcases hs with rfl | hs
    · exact Or.inl (empty_inter _)
    rcases ht with rfl | ht
    · exact Or.inl (inter_empty _)
    right
    rw [compl_inter]
    exact (mk_union_le _ _).trans_lt (add_lt_of_lt hinf hs ht)
  isOpen_sUnion S hS := by
    by_cases h : (⋃₀ S).Nonempty
    · obtain ⟨x, hx⟩ := h
      obtain ⟨s, hs, hxs⟩ := mem_sUnion.mp hx
      rcases hS s hs with rfl | hsmall
      · exact hxs.elim
      exact Or.inr ((mk_le_mk_of_subset (compl_subset_compl.mpr
        (subset_sUnion_of_mem hs))).trans_lt hsmall)
    · exact Or.inl (not_nonempty_iff_eq_empty.mp h)

/-- Blueprint Step 4: Any space with the co-`<#α` topology (for infinite `#α`) is preconnected. -/
private lemma preconnectedSpace_coSmallTopology.{u} (α : Type u) (hinf : ℵ₀ ≤ Cardinal.mk α) :
    @PreconnectedSpace α (coSmallTopology α hinf) := by
  let _ := coSmallTopology α hinf
  apply preconnectedSpace_iff_univ.mpr
  apply IsPreirreducible.isPreconnected
  intro s t hs ht hsn htn
  change s = ∅ ∨ Cardinal.mk (sᶜ : Set α) < Cardinal.mk α at hs
  change t = ∅ ∨ Cardinal.mk (tᶜ : Set α) < Cardinal.mk α at ht
  have hs' := hs.resolve_left (by simpa using hsn.ne_empty)
  have ht' := ht.resolve_left (by simpa using htn.ne_empty)
  have hsmall : Cardinal.mk ((s ∩ t)ᶜ : Set α) < Cardinal.mk α := by
    rw [compl_inter]
    exact (mk_union_le _ _).trans_lt (add_lt_of_lt hinf hs' ht')
  rw [univ_inter, nonempty_iff_ne_empty]
  intro h
  simp [h, mk_univ] at hsmall

/-- Blueprint Step 5: Every subspace of size `< #α` in the co-`<#α` topology is discrete. -/
private lemma discreteTopology_subspace_coSmallTopology.{u}
    (α : Type u) (hinf : ℵ₀ ≤ Cardinal.mk α) (S : Set α) (hS : Cardinal.mk S < Cardinal.mk α) :
    @DiscreteTopology S (@instTopologicalSpaceSubtype α (· ∈ S) (coSmallTopology α hinf)) := by
  let _ := coSmallTopology α hinf
  apply discreteTopology_iff_forall_isOpen.mpr
  intro E
  let V : Set α := Subtype.val '' (Eᶜ : Set S)
  have hVS : V ⊆ S := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hOpen : IsOpen Vᶜ := by
    right
    rw [compl_compl]
    exact (mk_le_mk_of_subset hVS).trans_lt hS
  refine isOpen_induced_iff.mpr ⟨Vᶜ, hOpen, ?_⟩
  rw [preimage_compl, show (Subtype.val : S → α) ⁻¹' V = Eᶜ from
    preimage_image_eq _ Subtype.val_injective, compl_compl]

/-- Blueprint Step 6: `connectedTop` is not an injectivity class in `TopCat.{u}`
(witnessed by the two-point discrete space `ULift.{u} Bool`). -/
private lemma not_isInjectivityClass_connectedTop.{u} :
    ¬ IsInjectivityClass connectedTop.{u} := by
  rintro ⟨W, hW⟩
  let D2 := TopCat.of (ULift.{u} Bool)
  have hD2finite : Cardinal.mk D2 < ℵ₀ := mk_lt_aleph0_iff.mpr (by
    change Finite (ULift.{u} Bool)
    infer_instance)
  have hD2 : isInjectiveClass W D2 := by
    intro A B a ha f
    let κ := Order.succ (max ℵ₀ (Cardinal.mk B))
    let α := κ.out
    have hκ : max ℵ₀ (Cardinal.mk B) < Cardinal.mk α := by
      rw [show Cardinal.mk α = κ from mk_out κ]
      exact Order.lt_succ _
    have hα : ℵ₀ ≤ Cardinal.mk α := (le_max_left _ _).trans hκ.le
    let _ := coSmallTopology α hα
    let T := TopCat.of α
    have hT : connectedTop T := preconnectedSpace_coSmallTopology α hα
    rw [hW] at hT
    obtain ⟨e⟩ := (Cardinal.le_def D2 α).mp (hD2finite.le.trans hα)
    let i : D2 ⟶ T := TopCat.ofHom ⟨e, continuous_of_discreteTopology⟩
    obtain ⟨g, hg⟩ := hT a ha (f ≫ i)
    let S : Set α := range g ∪ range i
    have hS : Cardinal.mk S < Cardinal.mk α :=
      (mk_union_le _ _).trans_lt (add_lt_of_lt hα
        (mk_range_le.trans_lt ((le_max_right _ _).trans_lt hκ))
        (mk_range_le.trans_lt (hD2finite.trans_le hα)))
    have : DiscreteTopology S := discreteTopology_subspace_coSmallTopology α hα S hS
    let iS : D2 → S := fun x ↦ ⟨i x, Or.inr (mem_range_self x)⟩
    have hiS : Function.Injective iS := fun _ _ h ↦ e.injective (congrArg Subtype.val h)
    obtain ⟨r, hr⟩ := hiS.hasLeftInverse
    have hgS (b : B) : g b ∈ S := Or.inl (mem_range_self b)
    refine ⟨TopCat.ofHom ⟨fun b ↦ r ⟨g b, hgS b⟩,
      continuous_of_discreteTopology.comp (g.hom.continuous.subtype_mk hgS)⟩, ?_⟩
    apply TopCat.ext
    intro x
    have hx : g (a x) = i (f x) := ConcreteCategory.congr_hom hg x
    change r ⟨g (a x), hgS (a x)⟩ = f x
    rw [show (⟨g (a x), hgS (a x)⟩ : S) = iS (f x) from Subtype.ext hx]
    exact hr (f x)
  rw [← hW] at hD2
  have : PreconnectedSpace D2 := hD2
  have h : Continuous (id : D2 → D2) := continuous_id
  have heq := h.isConst_of_preconnectedSpace (⟨false⟩ : ULift.{u} Bool) ⟨true⟩
  exact Bool.false_ne_true (congrArg ULift.down heq)

/-- Main theorem matching `LPAC.Challenges.Problem08a.problem08a_main`. -/
theorem problem08a_main.{u} :
    let connectedTop : ObjectProperty TopCat.{u} := fun X ↦ PreconnectedSpace X
    connectedTop.IsClosedUnderIsomorphisms ∧
    (∀ (J : Type u), connectedTop.IsClosedUnderLimitsOfShape (Discrete J)) ∧
    (∀ (J : Type u) [SmallCategory J] [IsFiltered J],
      connectedTop.IsClosedUnderColimitsOfShape J) ∧
    ¬ IsInjectivityClass connectedTop :=
  ⟨connectedTop_isClosedUnderIsomorphisms,
   connectedTop_isClosedUnderProducts,
   connectedTop_isClosedUnderFilteredColimits,
   not_isInjectivityClass_connectedTop⟩

end LPAC.Problem08a
