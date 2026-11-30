import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.SetTheory.Ordinal.Family
import LPAC.Defs.LargeCardinals

open CategoryTheory CategoryTheory.Limits Cardinal LPAC.Defs

namespace LPAC.Problem06

attribute [local instance] fact_isRegular_aleph0

/-!
# Problem VI: Directed colimits and cone-reflectivity (`Theorem VI.1.1` in `latex/chapters/06.tex`)

We prove:
1. `Digraph` is locally finitely presentable (`IsLocallyFinitelyPresentable.{0} Digraph`).
2. (`P_6 ⇒ VP`, already for `λ = ℵ₀` and `K = Digraph`): If every full replete subcategory
   `C ⊆ Digraph` closed under filtered colimits satisfies `SolutionSetCondition.{0} C.ι`,
   then `VopenkasPrinciple` holds.
-/

private lemma hom_ext {G H : Digraph} {f g : G ⟶ H}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g :=
  DigraphHom.ext (funext h)

private lemma hom_congr {G H : Digraph} {f g : G ⟶ H} (h : f = g) (x : G.V) :
    f.toFun x = g.toFun x :=
  congrArg (fun k : G ⟶ H ↦ k.toFun x) h

private def vertexFunctor : Digraph ⥤ Type 0 where
  obj G := G.V
  map f := TypeCat.ofHom f.toFun
  map_id _ := rfl
  map_comp _ _ := rfl

section Colimits

variable {J : Type 0} [SmallCategory J] (F : J ⥤ Digraph)

/-- The vertex quotient carries precisely the images of edges at the stages. -/
private def colimitGraph : Digraph where
  V := (F ⋙ vertexFunctor).ColimitType
  E x y := ∃ (j : J) (a b : (F.obj j).V), (F.obj j).E a b ∧
    (F ⋙ vertexFunctor).ιColimitType j a = x ∧ (F ⋙ vertexFunctor).ιColimitType j b = y

private def graphCocone : Cocone F where
  pt := colimitGraph F
  ι.app j := ⟨(F ⋙ vertexFunctor).ιColimitType j, fun h ↦ ⟨j, _, _, h, rfl, rfl⟩⟩
  ι.naturality _ _ u := hom_ext fun x ↦ (F ⋙ vertexFunctor).ιColimitType_map u x

private def graphCoconeIsColimit : IsColimit (graphCocone F) where
  desc s := by
    let c : (F ⋙ vertexFunctor).CoconeTypes :=
      { pt := s.pt.V
        ι j := (s.ι.app j).toFun
        ι_naturality u := funext (hom_congr (s.w u)) }
    refine ⟨(F ⋙ vertexFunctor).descColimitType c, ?_⟩
    rintro _ _ ⟨j, a, b, hab, rfl, rfl⟩
    exact (s.ι.app j).map_rel hab
  fac _ _ := hom_ext fun _ ↦ rfl
  uniq s m hm := by
    apply hom_ext
    intro x
    obtain ⟨j, a, rfl⟩ := (F ⋙ vertexFunctor).ιColimitType_jointly_surjective x
    exact hom_congr (hm j) a

private noncomputable def vertexCoconeIsColimit :
    IsColimit (vertexFunctor.mapCocone (graphCocone F)) :=
  Types.TypeMax.colimitCoconeIsColimit (F ⋙ vertexFunctor)

end Colimits

private theorem digraphHasColimits : HasColimitsOfSize.{0, 0} Digraph where
  has_colimits_of_shape _ := ⟨fun F ↦ ⟨_, graphCoconeIsColimit F⟩⟩

private def vGraph : Digraph := ⟨PUnit, fun _ _ ↦ False⟩

private def eGraph : Digraph := ⟨Bool, fun a b ↦ a = false ∧ b = true⟩

private def vertexHom {G : Digraph} (x : G.V) : vGraph ⟶ G :=
  ⟨fun _ ↦ x, fun h ↦ False.elim h⟩

private def edgeHom {G : Digraph} {a b : G.V} (h : G.E a b) : eGraph ⟶ G :=
  ⟨(fun (x : Bool) ↦ match x with
    | false => a
    | true => b), by
    intro x y hxy
    change x = false ∧ y = true at hxy
    obtain ⟨rfl, rfl⟩ := hxy
    exact h⟩

private def vertexEquiv (G : Digraph) : (vGraph ⟶ G) ≃ G.V where
  toFun f := f.toFun PUnit.unit
  invFun := vertexHom
  left_inv f := hom_ext fun x ↦ by cases x; rfl
  right_inv _ := rfl

private def edgeEquiv (G : Digraph) :
    (eGraph ⟶ G) ≃ {p : G.V × G.V // G.E p.1 p.2} where
  toFun f := ⟨(f.toFun false, f.toFun true), f.map_rel (And.intro rfl rfl)⟩
  invFun p := edgeHom p.property
  left_inv f := hom_ext fun x ↦ by cases x <;> rfl
  right_inv := by rintro ⟨⟨a, b⟩, hab⟩; rfl

private lemma vGraphPresentable : IsCardinalPresentable.{0} vGraph ℵ₀ := by
  apply (isFinitelyPresentable_iff_preservesFilteredColimitsOfSize (X := vGraph)).2
  refine ⟨fun J _ _ ↦ ⟨fun {F} ↦ ?_⟩⟩
  apply preservesColimit_of_preserves_colimit_cocone (graphCoconeIsColimit F)
  refine Types.FilteredColimit.isColimitOf' _ _ ?_ ?_
  · intro f
    obtain ⟨j, a, ha⟩ := (F ⋙ vertexFunctor).ιColimitType_jointly_surjective
      (f.toFun PUnit.unit)
    refine ⟨j, vertexHom a, (vertexEquiv _).injective ?_⟩
    exact ha.symm
  · intro i f g h
    have hV := hom_congr h PUnit.unit
    obtain ⟨j, u, hu⟩ := (Types.FilteredColimit.isColimit_eq_iff'
      (vertexCoconeIsColimit F) (f.toFun PUnit.unit) (g.toFun PUnit.unit)).mp hV
    exact ⟨j, u, (vertexEquiv _).injective hu⟩

private lemma eGraphPresentable : IsCardinalPresentable.{0} eGraph ℵ₀ := by
  apply (isFinitelyPresentable_iff_preservesFilteredColimitsOfSize (X := eGraph)).2
  refine ⟨fun J _ _ ↦ ⟨fun {F} ↦ ?_⟩⟩
  apply preservesColimit_of_preserves_colimit_cocone (graphCoconeIsColimit F)
  refine Types.FilteredColimit.isColimitOf' _ _ ?_ ?_
  · intro f
    obtain ⟨j, a, b, hab, ha, hb⟩ := ((edgeEquiv _) f).property
    refine ⟨j, edgeHom hab, hom_ext ?_⟩
    intro x
    cases x
    · exact ha.symm
    · exact hb.symm
  · intro i f g h
    change (eGraph ⟶ F.obj i) at f g
    let hc := vertexCoconeIsColimit F
    obtain ⟨j, u, hu⟩ := (Types.FilteredColimit.isColimit_eq_iff'
      hc (f.toFun false) (g.toFun false)).mp (hom_congr h false)
    -- Equalize the second endpoint after the first has been equalized.
    have hTrue :
        (F ⋙ vertexFunctor).ιColimitType j ((F ⋙ vertexFunctor).map u (f.toFun true)) =
        (F ⋙ vertexFunctor).ιColimitType j ((F ⋙ vertexFunctor).map u (g.toFun true)) :=
      ((F ⋙ vertexFunctor).ιColimitType_map u (f.toFun true)).trans
        ((hom_congr h true).trans ((F ⋙ vertexFunctor).ιColimitType_map u (g.toFun true)).symm)
    obtain ⟨k, v, hv⟩ := (Types.FilteredColimit.isColimit_eq_iff' hc
      ((F.map u).toFun (f.toFun true)) ((F.map u).toFun (g.toFun true))).mp hTrue
    refine ⟨k, u ≫ v, hom_ext ?_⟩
    intro x
    change (F.map (u ≫ v)).toFun (f.toFun x) = (F.map (u ≫ v)).toFun (g.toFun x)
    rw [F.map_comp]
    cases x
    · exact congrArg (F.map v).toFun hu
    · exact hv

private lemma pairStrongGenerator : (ObjectProperty.pair vGraph eGraph).IsStrongGenerator := by
  have hv : ObjectProperty.pair vGraph eGraph vGraph := by simp
  have he : ObjectProperty.pair vGraph eGraph eGraph := by simp
  rw [ObjectProperty.isStrongGenerator_iff]
  constructor
  · intro X Y f g h
    exact hom_ext fun x ↦ hom_congr (h vGraph hv (vertexHom x)) PUnit.unit
  · intro X Y i _ h
    have hinj : Function.Injective i.toFun := by
      intro a b hab
      have eq : vertexHom a ≫ i = vertexHom b ≫ i :=
        (vertexEquiv Y).injective hab
      exact hom_congr ((cancel_mono i).mp eq) PUnit.unit
    have hsurj : Function.Surjective i.toFun := by
      intro y
      obtain ⟨f, hf⟩ := h vGraph hv (vertexHom y)
      exact ⟨f.toFun PUnit.unit, hom_congr hf PUnit.unit⟩
    have reflects {a b : X.V} (hab : Y.E (i.toFun a) (i.toFun b)) : X.E a b := by
      obtain ⟨f, hf⟩ := h eGraph he (edgeHom hab)
      have ha : f.toFun false = a := hinj (hom_congr hf false)
      have hb : f.toFun true = b := hinj (hom_congr hf true)
      rw [← ha, ← hb]
      exact ((edgeEquiv X) f).property
    let e := Equiv.ofBijective i.toFun ⟨hinj, hsurj⟩
    refine ⟨⟨⟨e.symm, ?_⟩, ?_, ?_⟩⟩
    · intro a b hab
      apply reflects
      change Y.E (e (e.symm a)) (e (e.symm b))
      simpa using hab
    · exact hom_ext e.symm_apply_apply
    · exact hom_ext e.apply_symm_apply

/-- The single-vertex and single-edge digraphs form a small strong generator. -/
private lemma isLocallyFinitelyPresentable_digraph :
    IsLocallyFinitelyPresentable.{0} Digraph := by
  let _ := digraphHasColimits
  refine (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator Digraph ℵ₀).mpr
    ⟨ObjectProperty.pair vGraph eGraph, inferInstance, pairStrongGenerator, ?_⟩
  intro G hG
  rcases (ObjectProperty.pair_iff _ _ _).mp hG with rfl | rfl
  · exact vGraphPresentable
  · exact eGraphPresentable

/-- The isomorphism closure of a rigid ordinal-indexed family is closed under
small filtered colimits. A solution set at the empty graph would enumerate
all its isomorphism classes. -/
private lemma vopenkasPrinciple_of_p6_digraph
    (hP6 : ∀ (C : ObjectProperty Digraph),
      C.IsClosedUnderIsomorphisms →
      (∀ (J : Type 0) [SmallCategory J] [IsFiltered J], C.IsClosedUnderColimitsOfShape J) →
      SolutionSetCondition.{0} C.ι) :
    VopenkasPrinciple := by
  classical
  intro D ⟨hNoHom, hEnd⟩
  let C : ObjectProperty Digraph := (ObjectProperty.ofObj D).isoClosure
  have index_eq {α β : Ordinal.{0}} (f : D α ⟶ D β) : α = β :=
    by_contradiction fun h ↦ (hNoHom α β h).false f
  have members {X : Digraph} (hX : C X) : ∃ α, Nonempty (X ≅ D α) := by
    obtain ⟨_, ⟨α⟩, e⟩ := hX
    exact ⟨α, e⟩
  have closed (J : Type 0) [SmallCategory J] [IsFiltered J] :
      C.IsClosedUnderColimitsOfShape J := by
    constructor
    rintro X ⟨p⟩
    choose idx iso using fun j ↦ members (p.prop_diag_obj j)
    let _ : Nonempty J := IsFiltered.nonempty
    let j₀ : J := Classical.arbitrary J
    let α := idx j₀
    have same_index (j k : J) (u : j ⟶ k) : idx j = idx k :=
      index_eq ((iso j).some.inv ≫ p.diag.map u ≫ (iso k).some.hom)
    have hj (j : J) : idx j = α := by
      obtain ⟨k, u, v, _⟩ := IsFilteredOrEmpty.cocone_objs j j₀
      exact (same_index j k u).trans (same_index j₀ k v).symm
    let e (j : J) : p.diag.obj j ≅ D α := (iso j).some ≪≫ eqToIso (congrArg D (hj j))
    let n : p.diag ≅ (Functor.const J).obj (D α) :=
      NatIso.ofComponents e (by
        intro j k u
        change p.diag.map u ≫ (e k).hom = (e j).hom ≫ 𝟙 (D α)
        have h := hEnd α ((e j).inv ≫ p.diag.map u ≫ (e k).hom)
        simpa using congrArg (fun f ↦ (e j).hom ≫ f) h)
    let _ : IsConnected J := IsFiltered.isConnected J
    let q := p.toColimitPresentation.changeDiag n.symm
    exact ⟨D α, ⟨α⟩, ⟨q.isColimit.coconePointUniqueUpToIso (isColimitConstCocone J (D α))⟩⟩
  let emptyG : Digraph := ⟨PEmpty, fun x _ ↦ PEmpty.elim x⟩
  obtain ⟨ι, B, _, hFactor⟩ := hP6 C inferInstance closed emptyG
  choose idx iso using fun i ↦ members (B i).property
  apply not_small_ordinal.{0, 0}
  apply small_of_surjective (f := idx)
  intro α
  let X : C.FullSubcategory := ⟨D α, D α, ⟨α⟩, ⟨Iso.refl _⟩⟩
  let f : emptyG ⟶ C.ι.obj X := ⟨PEmpty.elim, fun {x} ↦ PEmpty.elim x⟩
  obtain ⟨i, g, _⟩ := hFactor X f
  exact ⟨i, index_eq ((iso i).some.inv ≫ C.ι.map g)⟩

/-- Main theorem matching `LPAC.Challenges.Problem06.problem06_main`. -/
theorem problem06_main :
    IsLocallyFinitelyPresentable.{0} Digraph ∧
    ((∀ (C : ObjectProperty Digraph),
        C.IsClosedUnderIsomorphisms →
        (∀ (J : Type 0) [SmallCategory J] [IsFiltered J], C.IsClosedUnderColimitsOfShape J) →
        SolutionSetCondition.{0} C.ι) →
      VopenkasPrinciple) :=
  ⟨isLocallyFinitelyPresentable_digraph, vopenkasPrinciple_of_p6_digraph⟩

end LPAC.Problem06
