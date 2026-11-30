import Mathlib.Topology.Category.CompHaus.Basic
import Mathlib.Topology.Category.CompHaus.Limits
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.UnitInterval
import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import Mathlib.CategoryTheory.ObjectProperty.Local
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Adjunction.Opposites
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Arithmetic
import LPAC.Solutions.Problem08b

open CategoryTheory CategoryTheory.Limits Cardinal

namespace LPAC.Problem08CompHaus

/-!
# Problem VIII(b) in `CompHaus.{0}` (`Theorem VIII.5.1` in `latex/chapters/08.tex`)

The long circles from Section VIII.4 remain compact when their factors are compact.
Limit closure and the two-point orthogonality test transfer along `compHausToTop`.
In the other direction, the VP hypothesis gives a reflection whose units present the class.
-/

-- The shared construction lives in a legacy file, so refer to its private
-- declarations by their kernel names here.
open Lean in
local macro "top%" n:ident : term =>
  pure (mkIdentFrom n (mkPrivateNameCore `LPAC.Solutions.Problem08b (`LPAC.Problem08b ++ n.getId)))

private theorem separate_point (X : CompHaus.{0}) (x : X) (K : Set X)
    (hK : IsClosed K) (hx : x ∉ K) :
    ∃ φ : ContinuousMap X (Set.Icc (0 : ℝ) 1), φ x = 0 ∧ ∀ y ∈ K, φ y = 1 := by
  obtain ⟨g, h0, h1, hg⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := x)) hK (Set.disjoint_singleton_left.mpr hx)
  exact ⟨⟨fun y ↦ ⟨g y, hg y⟩, g.continuous.subtype_mk hg⟩,
    Subtype.ext (h0 (Set.mem_singleton x)), fun y hy ↦ Subtype.ext (h1 hy)⟩

private theorem circle_compact {I : Type} [LinearOrder I] (D : (top% MarkedFactors) I)
    [∀ i, CompactSpace ((top% MarkedFactors.X) D i)]
    [∀ i, T2Space ((top% MarkedFactors.X) D i)] :
    CompactSpace ((top% MarkedFactors.Circle) D) := by
  let : CompactSpace ((top% MarkedFactors.Line) D) :=
    isCompact_iff_compactSpace.mp (((top% MarkedFactors.line_isClosed) D).isCompact)
  exact Quotient.compactSpace

private theorem map_precomp_bijective_iff {A B Z : CompHaus.{0}} (u : A ⟶ B) :
    Function.Bijective
      (fun g : compHausToTop.obj B ⟶ compHausToTop.obj Z ↦ compHausToTop.map u ≫ g) ↔
    Function.Bijective (fun g : B ⟶ Z ↦ u ≫ g) := by
  let ff := CompHausLike.fullyFaithfulCompHausLikeToTop (fun _ ↦ True)
  let eA := ff.homEquiv (X := A) (Y := Z)
  let eB := ff.homEquiv (X := B) (Y := Z)
  have h : (fun g : compHausToTop.obj B ⟶ compHausToTop.obj Z ↦ compHausToTop.map u ≫ g) ∘ eB =
      eA ∘ (fun g : B ⟶ Z ↦ u ≫ g) := by
    funext g
    exact (compHausToTop.map_comp u g).symm
  rw [← Function.Bijective.of_comp_iff _ eB.bijective, h,
    Function.Bijective.of_comp_iff' eA.bijective]

private theorem counterexample_of_separation (T : Ordinal.{0} → CompHaus.{0})
    [∀ a, ConnectedSpace (T a)] [∀ a, Nontrivial (T a)]
    (rigid : (top% StiffMaps) (compHausToTop.obj ∘ T))
    (sep : (top% SmallSeparation) (compHausToTop.obj ∘ T)) :
    ∃ (C : ObjectProperty CompHaus.{0}),
      C.IsClosedUnderIsomorphisms ∧
      (∀ (J : Type 0) [SmallCategory J], C.IsClosedUnderLimitsOfShape J) ∧
      ∀ (W : MorphismProperty CompHaus.{0}), C ≠ W.isLocal := by
  let F := compHausToTop
  let T' := F.obj ∘ T
  let : ∀ a, ConnectedSpace (T' a) := fun a ↦ inferInstanceAs (ConnectedSpace (T a))
  let : ∀ a, Nontrivial (T' a) := fun a ↦ inferInstanceAs (Nontrivial (T a))
  let : ∀ a, T2Space (T' a) := fun a ↦ inferInstanceAs (T2Space (T a))
  let P := (top% productClass) T'
  let : P.IsClosedUnderIsomorphisms := (top% productClass_replete) T'
  let C : ObjectProperty CompHaus.{0} := fun X ↦
    IsEmpty X ∨ ∃ (I : Type) (α : I → Ordinal.{0}),
      Nonempty (X ≅ CompHaus.of (∀ i, T (α i)))
  have hC : C = P.inverseImage F := by
    let ff := CompHausLike.fullyFaithfulCompHausLikeToTop (fun _ ↦ True)
    funext X
    apply propext
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨I, α, ⟨e⟩⟩
      exact ⟨I, α, ⟨F.mapIso e⟩⟩
    · rintro ⟨I, α, ⟨e⟩⟩
      exact ⟨I, α, ⟨ff.preimageIso e⟩⟩
  refine ⟨C, ?_⟩
  rw [hC]
  refine ⟨inferInstance, ?_, ?_⟩
  · intro J _
    let : P.IsClosedUnderLimitsOfShape J := (top% products_limit_closed) T' rigid J
    infer_instance
  · intro W eq
    have hT (a : Ordinal.{0}) : W.isLocal (T a) :=
      eq ▸ (show (P.inverseImage F) (T a) from (top% mem_productClass) T' a)
    have hBool : W.isLocal (CompHaus.of Bool) := by
      intro A B u hu
      let W' := MorphismProperty.single (F.map u)
      have hT' (a : Ordinal.{0}) : W'.isLocal (T' a) :=
        (MorphismProperty.isLocal_single_iff_bijective ..).2
          ((map_precomp_bijective_iff u).2 (hT a u hu))
      exact (map_precomp_bijective_iff u).1
        ((top% bool_local_of_separation) sep W' hT' (F.map u) (MorphismProperty.prop_single _))
    exact (top% bool_not_mem_productClass) T'
      (show (P.inverseImage F) (CompHaus.of Bool) from eq ▸ hBool)

theorem problem08_comphaus_of_stiff_compact
    (M : Ordinal.{0} → CompHaus.{0})
    (hNondeg : ∀ α, Nontrivial (M α) ∧ ConnectedSpace (M α))
    (hDiff : ∀ α β (f : M α ⟶ M β), α ≠ β → ∃ y : M β, ∀ x : M α, f x = y)
    (hSelf : ∀ α (f : M α ⟶ M α), (∀ x : M α, f x = x) ∨ (∃ y : M α, ∀ x : M α, f x = y)) :
    ∃ (C : ObjectProperty CompHaus.{0}),
      C.IsClosedUnderIsomorphisms ∧
      (∀ (J : Type 0) [SmallCategory J], C.IsClosedUnderLimitsOfShape J) ∧
      ∀ (W : MorphismProperty CompHaus.{0}), C ≠ W.isLocal := by
  classical
  let F := compHausToTop
  let M' := F.obj ∘ M
  let : ∀ a, Nontrivial (M' a) := fun a ↦ (hNondeg a).1
  let : ∀ a, ConnectedSpace (M' a) := fun a ↦ (hNondeg a).2
  let : ∀ a, T2Space (M' a) := fun a ↦ inferInstanceAs (T2Space (M a))
  let : ∀ a, CompactSpace (M' a) := fun a ↦ inferInstanceAs (CompactSpace (M a))
  let ff := CompHausLike.fullyFaithfulCompHausLikeToTop (fun _ ↦ True)
  have rigid : (top% StiffMaps) M' :=
    ⟨fun α β f h ↦ hDiff α β (ff.preimage f) h, fun α f ↦ hSelf α (ff.preimage f)⟩
  by_cases sep : (top% SmallSeparation) M'
  · exact @counterexample_of_separation M (fun a ↦ (hNondeg a).2) (fun a ↦ (hNondeg a).1)
      rigid sep
  obtain ⟨μ, _, hpoor⟩ := (top% poor_of_not_small) sep
  let D (δ : Ordinal.{0}) := (top% marking) M' ((top% circleTag) μ δ)
  let T (δ : Ordinal.{0}) : CompHaus.{0} :=
    letI := circle_compact (D δ)
    CompHaus.of ((top% MarkedFactors.Circle) (D δ))
  let T' := F.obj ∘ T
  let : ∀ a, ConnectedSpace (T a) := fun a ↦ inferInstanceAs
    (ConnectedSpace ((top% MarkedFactors.Circle) (D a)))
  have wide (δ : Ordinal.{0}) :=
    (top% MarkedFactors.wide_separation) (D δ) ((top% circleCard_large) μ δ)
  let : ∀ a, Nontrivial (T a) := fun a ↦ by
    obtain ⟨x, y, hxy, _⟩ := wide a
    exact ⟨⟨x, y, hxy⟩⟩
  have hsep : (top% SmallSeparation) T' := by
    intro bound _
    obtain ⟨a, b, hab, hU⟩ := wide bound.ord
    refine ⟨bound.ord, a, b, hab, fun S ha hb hS ↦ hU S ha hb (hS.trans_lt ?_)⟩
    simpa only [card_ord] using (top% circleCard_above_card) μ bound.ord
  have hrigid : (top% StiffMaps) T' := by
    constructor
    · intro δ ε f h
      exact (top% maps_between_circles) rigid hpoor ((top% circleCard_above) μ ε)
        ((top% circleCard_large) μ ε) ((top% circleTag_disjoint) μ h) f f.hom.continuous
    · intro δ f
      exact (top% maps_on_circle) rigid (fun a ↦ separate_point (M a)) hpoor
        ((top% circleCard_above) μ δ) ((top% circleCard_large) μ δ)
        ((top% circleTag_injective) μ δ) f f.hom.continuous
  exact counterexample_of_separation T hrigid hsep

theorem problem08_comphaus_of_vp
    (hLP : IsLocallyPresentable.{0} (CompHaus.{0}ᵒᵖ))
    (hVP : ∀ (K : Type 1) [Category.{0, 1} K] [IsLocallyPresentable.{0} K]
      (C : ObjectProperty K) [C.IsClosedUnderIsomorphisms],
      (∀ (J : Type 0) [SmallCategory J], C.IsClosedUnderColimitsOfShape J) →
      C.ι.IsLeftAdjoint)
    (C : ObjectProperty CompHaus.{0}) [C.IsClosedUnderIsomorphisms]
    (hLim : ∀ (J : Type 0) [SmallCategory J], C.IsClosedUnderLimitsOfShape J) :
    ∃ (W : MorphismProperty CompHaus.{0}), C = W.isLocal := by
  let := hLP
  let : C.op.ι.IsLeftAdjoint := hVP _ C.op fun J _ ↦
    (C.isClosedUnderLimitsOfShape_op_iff_op J).mp (hLim Jᵒᵖ)
  let : C.ι.op.IsLeftAdjoint :=
    inferInstanceAs (C.opEquivalence.inverse ⋙ C.op.ι).IsLeftAdjoint
  let : C.ι.IsRightAdjoint := (Adjunction.ofIsLeftAdjoint C.ι.op).unop.isRightAdjoint
  let adj := Adjunction.ofIsRightAdjoint C.ι
  let ff := Functor.FullyFaithful.ofFullyFaithful C.ι
  let W := MorphismProperty.ofHoms adj.unit.app
  have local_obj (Z : C.FullSubcategory) : W.isLocal (C.ι.obj Z) := by
    rintro _ _ _ ⟨X⟩
    let e := ff.homEquiv (X := C.ι.leftAdjoint.obj X) (Y := Z)
    have h : (fun g : C.ι.obj (C.ι.leftAdjoint.obj X) ⟶ C.ι.obj Z ↦ adj.unit.app X ≫ g) ∘ e =
        adj.homEquiv X Z := by
      funext g
      exact (adj.homEquiv_unit X Z g).symm
    exact (Function.Bijective.of_comp_iff _ e.bijective).mp (h.symm ▸ (adj.homEquiv X Z).bijective)
  refine ⟨W, funext fun X ↦ propext ⟨fun h ↦ local_obj ⟨X, h⟩, ?_⟩⟩
  intro h
  let η := adj.unit.app X
  have hη : W η := ⟨X⟩
  obtain ⟨r, (hr : η ≫ r = 𝟙 X)⟩ := (h η hη).2 (𝟙 X)
  have hr' : r ≫ η = 𝟙 _ := (local_obj (C.ι.leftAdjoint.obj X) η hη).1 (by
    change η ≫ (r ≫ η) = η ≫ 𝟙 _
    simp [← Category.assoc, hr])
  exact C.prop_of_iso (Iso.mk η r hr hr').symm ((C.ι.leftAdjoint.obj X).property)

end LPAC.Problem08CompHaus
