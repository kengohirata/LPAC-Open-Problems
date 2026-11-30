import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Presentable.CardinalPure
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.CategoryTheory.Presentable.Dense
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.ObjectProperty.Local
import Mathlib.CategoryTheory.MorphismProperty.IsSmall
import Mathlib.CategoryTheory.Adjunction.Comma
import Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Subfunctor.OfSection
import Mathlib.CategoryTheory.Comma.CardinalArrow
import Mathlib.CategoryTheory.Functor.KanExtension.DenseIff
import Mathlib.CategoryTheory.Functor.KanExtension.DenseAtYoneda
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.Order.TransfiniteIteration
import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import LPAC.Defs.LargeCardinals

open CategoryTheory CategoryTheory.Limits CategoryTheory.Presheaf Cardinal LPAC.Defs

namespace LPAC.Problem01Upper

/-!
# Problem I upper bound (`Proposition I.4.1`) and slice characterization (`Lemma I.5.1`)

Reference: `latex/chapters/01.tex`, Sections I.3–I.5.
-/

/-- Lemma I.3.1. Glue local solutions of constraints involving finitely
many variables with value domains of size `< δ`, assuming every proper `κ`-complete filter
extends to a `δ`-complete ultrafilter. -/
private lemma exists_global_solution
    {δ κ : Cardinal.{0}} (hδ_uncount : ℵ₀ < δ) (_hδ_reg : δ.IsRegular)
    (hκ_reg : κ.IsRegular) (hδκ : δ ≤ κ)
    (hExt : ∀ (I : Type 0) (F : Filter I), F.NeBot → IsCompleteFilter κ F →
      ∃ U : Ultrafilter I, (U : Filter I) ≤ F ∧ IsCardinalComplete δ U)
    {Var : Type 0} (Dom : Var → Type 0)
    (_hDom_ne : ∀ x, Nonempty (Dom x))
    (hDom_lt : ∀ x, Cardinal.mk (Dom x) < δ)
    {E : Type 0} (vars : E → Finset Var)
    (sat : (e : E) → (∀ x : vars e, Dom x.1) → Prop)
    (hLocal : ∀ (s : Set E), Cardinal.mk s < κ →
      ∃ val : ∀ x, Dom x, ∀ e ∈ s, sat e (fun x ↦ val x.1)) :
    ∃ val : ∀ x, Dom x, ∀ e : E, sat e (fun x ↦ val x.1) := by
  classical
  have hκ : ℵ₀ ≤ κ := hδ_uncount.le.trans hδκ
  let I := {s : Set E // #s < κ}
  let cone (s : I) : Set I := {t | s.1 ⊆ t.1}
  let F : Filter I :=
    { sets := {A | ∃ s, cone s ⊆ A}
      univ_sets := ⟨⟨∅, by simpa using (Cardinal.aleph0_pos.trans_le hκ)⟩, Set.subset_univ _⟩
      sets_of_superset := fun ⟨s, hs⟩ h ↦ ⟨s, hs.trans h⟩
      inter_sets := by
        rintro A B ⟨s, hs⟩ ⟨t, ht⟩
        refine ⟨⟨s.1 ∪ t.1, (mk_union_le _ _).trans_lt
          (add_lt_of_lt hκ s.2 t.2)⟩, ?_⟩
        intro u hu
        exact ⟨hs (Set.subset_union_left.trans hu), ht (Set.subset_union_right.trans hu)⟩ }
  have hF : F.NeBot := by
    apply Filter.neBot_iff.2
    intro h
    have hempty := Filter.empty_mem_iff_bot.mpr h
    change ∃ s, cone s ⊆ ∅ at hempty
    revert hempty
    rintro ⟨s, hs⟩
    exact hs (Set.Subset.rfl : s ∈ cone s)
  have hComplete : IsCompleteFilter κ F := by
    intro J hJ A hA
    change ∀ j, ∃ s, cone s ⊆ A j at hA
    choose s hs using hA
    change ∃ t, cone t ⊆ ⋂ j, A j
    refine ⟨⟨⋃ j, (s j).1, mk_iUnion_le_sum_mk.trans_lt
      (sum_lt_of_isRegular hκ_reg hJ fun j ↦ (s j).2)⟩, ?_⟩
    intro u hu
    exact Set.mem_iInter.mpr fun j ↦ hs j ((Set.subset_iUnion (fun j ↦ (s j).1) j).trans hu)
  obtain ⟨U, hUF, hU⟩ := hExt I F hF hComplete
  choose sol hsol using fun s : I ↦ hLocal s.1 s.2
  have hfiber (x : Var) : ∃! v : Dom x, {s : I | sol s x = v} ∈ U := by
    have hexists : ∃ v : Dom x, {s : I | sol s x = v} ∈ U := by
      by_contra! hn
      have hempty : (⋂ v : Dom x, {s : I | sol s x = v}ᶜ) = ∅ := by
        ext s
        simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false]
        exact ⟨fun h ↦ h (sol s x) rfl, False.elim⟩
      exact U.empty_notMem (hempty ▸
        hU (Dom x) (hDom_lt x) _ fun v ↦ Ultrafilter.compl_mem_iff_notMem.mpr (hn v))
    obtain ⟨v, hv⟩ := hexists
    refine ⟨v, hv, fun w hw ↦ ?_⟩
    obtain ⟨s, hs, ht⟩ := Filter.nonempty_of_mem (Filter.inter_mem hw hv)
    exact (show sol s x = w from hs).symm.trans ht
  choose val hval using fun x ↦ (hfiber x).exists
  refine ⟨val, fun e ↦ ?_⟩
  have he : {s : I | e ∈ s.1} ∈ U :=
    hUF (show {s : I | e ∈ s.1} ∈ F from
      ⟨⟨{e}, by simpa using (one_lt_aleph0.trans_le hκ)⟩, fun s hs ↦ hs (Set.mem_singleton e)⟩)
  have hv : (⋂ x : vars e, {s : I | sol s x.1 = val x.1}) ∈ U := by
    refine hU (↥(vars e)) ?_ _ (fun x ↦ hval x.1)
    rw [Cardinal.mk_fintype]
    exact natCast_lt_aleph0.trans hδ_uncount
  obtain ⟨s, hs, hx⟩ := Filter.nonempty_of_mem (Filter.inter_mem he hv)
  have hEq : (fun x : vars e ↦ sol s x.1) = (fun x : vars e ↦ val x.1) :=
    funext fun x ↦ Set.mem_iInter.mp hx x
  rw [← hEq]
  exact hsol s e hs

private abbrev Sections {C : Type} [SmallCategory C] (X : Cᵒᵖ ⥤ Type) :=
  Σ c : Cᵒᵖ, X.obj c

private def subSections {C : Type} [SmallCategory C] {X : Cᵒᵖ ⥤ Type}
    (S : Subfunctor X) : Set (Sections X) :=
  {x | x.2 ∈ S.obj x.1}

private def sectionsEquiv {C : Type} [SmallCategory C] {X : Cᵒᵖ ⥤ Type}
    (S : Subfunctor X) : Sections S.toFunctor ≃ ↥(subSections S) where
  toFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  invFun x := ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

private lemma sections_iSup {C : Type} [SmallCategory C] {X : Cᵒᵖ ⥤ Type}
    {I : Type} (S : I → Subfunctor X) : subSections (⨆ i, S i) = ⋃ i, subSections (S i) := by
  ext x
  simp [subSections, Subfunctor.iSup_obj]

private lemma mk_sections_range {C : Type} [SmallCategory C]
    {Y X : Cᵒᵖ ⥤ Type} (f : Y ⟶ X) : #(subSections (Subfunctor.range f)) ≤ #(Sections Y) := by
  apply Cardinal.mk_le_of_surjective (f := fun (y : Sections Y) ↦
    (⟨⟨y.1, f.app y.1 y.2⟩, ⟨y.2, rfl⟩⟩ : ↥(subSections (Subfunctor.range f))))
  rintro ⟨⟨c, x⟩, y, hy⟩
  exact ⟨⟨c, y⟩, Subtype.ext (congrArg (Sigma.mk c) hy)⟩

private lemma mk_sections_ofSection {C : Type} [SmallCategory C]
    {X : Cᵒᵖ ⥤ Type} {c : Cᵒᵖ} (x : X.obj c) :
    #(subSections (Subfunctor.ofSection x)) ≤ #(Arrow Cᵒᵖ) := by
  apply (Cardinal.mk_le_of_surjective (f := fun (f : Σ d : Cᵒᵖ, c ⟶ d) ↦
    (⟨⟨f.1, X.map f.2 x⟩, ⟨f.2, rfl⟩⟩ : ↥(subSections (Subfunctor.ofSection x)))) ?_).trans
  · exact Cardinal.mk_le_of_injective (f := fun f : Σ d : Cᵒᵖ, c ⟶ d ↦ Arrow.mk f.2)
      (by rintro ⟨d, f⟩ ⟨d', f'⟩ h; cases h; rfl)
  · intro y
    obtain ⟨f, hf⟩ := y.2
    exact ⟨⟨y.1.1, f⟩, Subtype.ext (congrArg (Sigma.mk y.1.1) hf)⟩

private lemma small_sections_presentable {C : Type} [SmallCategory C]
    {κ : Cardinal.{0}} [Fact κ.IsRegular] (hC : #(Arrow Cᵒᵖ) < κ)
    (X : Cᵒᵖ ⥤ Type) (hX : #(Sections X) < κ) : IsCardinalPresentable X κ := by
  let D := CostructuredArrow (yoneda (C := C)) X
  have hD : #D ≤ #(Sections X) := Cardinal.mk_le_of_injective
    (f := fun (a : D) ↦ (⟨Opposite.op a.left, yonedaEquiv a.hom⟩ : Sections X)) (by
      rintro ⟨a, ⟨⟨⟩⟩, f⟩ ⟨b, ⟨⟨⟩⟩, g⟩ h
      have hb : a = b := congrArg (fun x : Sections X ↦ x.1.unop) h
      subst b
      have hh : yonedaEquiv f = yonedaEquiv g := (Sigma.mk.inj_iff.mp h).2.eq
      cases yonedaEquiv.injective hh
      rfl)
  have hArr : #(Arrow D) ≤ #D * #D * #(Arrow Cᵒᵖ) := by
    calc
      #(Arrow D) ≤ #((D × D) × Arrow Cᵒᵖ) := ?_
      _ = _ := by simp [Cardinal.mk_prod]
    apply Cardinal.mk_le_of_injective (f := fun a : Arrow D ↦
      ((a.left, a.right), Arrow.mk a.hom.left.op))
    rintro ⟨a, b, f⟩ ⟨a', b', g⟩ h
    have ha : a = a' := congrArg (fun x ↦ x.1.1) h
    have hb : b = b' := congrArg (fun x ↦ x.1.2) h
    subst a' b'
    congr 1
    apply CostructuredArrow.hom_ext
    exact Quiver.Hom.op_inj (Arrow.mk_injective _ _ (congrArg Prod.snd h))
  have : ∀ a : D, IsCardinalPresentable
      ((CostructuredArrow.proj (yoneda (C := C)) X ⋙ yoneda).obj a) κ :=
    fun a ↦ isCardinalPresentable_of_iso (uliftYonedaIsoYoneda.{0}.app a.left) κ
  refine isCardinalPresentable_of_isColimit _ (Functor.denseAt (yoneda (C := C)) X) κ ?_
  rw [hasCardinalLT_iff_cardinal_mk_lt]
  have hk : ℵ₀ ≤ κ := (Fact.out : κ.IsRegular).aleph0_le
  exact hArr.trans_lt (mul_lt_of_lt hk
    (mul_lt_of_lt hk (hD.trans_lt hX) (hD.trans_lt hX)) hC)

/-- Corollary I.3.2. Small presheaves are pure-injective under the filter hypothesis.
For a local system, the subpresheaves generated by the listed parameters and variables
supply the purity square. The restriction equations hold already in the latter subpresheaf. -/
private lemma extend_to_small_presheaf {C : Type} [SmallCategory C]
    {δ κ : Cardinal.{0}} (hδ : ℵ₀ < δ) (hδreg : δ.IsRegular) [Fact κ.IsRegular]
    (hδκ : δ ≤ κ) (hC : #(Arrow Cᵒᵖ) < κ)
    (hExt : ∀ (I : Type) (F : Filter I), F.NeBot → IsCompleteFilter κ F →
      ∃ U : Ultrafilter I, (U : Filter I) ≤ F ∧ IsCardinalComplete δ U)
    {Y X D : Cᵒᵖ ⥤ Type} (hD : #(Sections D) < δ)
    (i : Y ⟶ X) [IsCardinalPure κ i] (h : Y ⟶ D) :
    ∃ g : X ⟶ D, i ≫ g = h := by
  classical
  let Var := Sections X
  let Dom (x : Var) := D.obj x.1
  let E := Sections Y ⊕ (Σ a : Arrow Cᵒᵖ, X.obj a.left)
  let param (y : Sections Y) : Var := ⟨y.1, i.app y.1 y.2⟩
  let source (a : Σ a : Arrow Cᵒᵖ, X.obj a.left) : Var := ⟨a.1.left, a.2⟩
  let target (a : Σ a : Arrow Cᵒᵖ, X.obj a.left) : Var :=
    ⟨a.1.right, X.map a.1.hom a.2⟩
  let vars : E → Finset Var := Sum.elim (fun y ↦ {param y})
    (fun a ↦ {source a, target a})
  let sat : (e : E) → (∀ x : vars e, Dom x.1) → Prop
    | .inl y, v => v ⟨param y, Finset.mem_singleton_self _⟩ = h.app y.1 y.2
    | .inr a, v =>
        D.map a.1.hom (v ⟨source a, Finset.mem_insert_self _ _⟩) =
          v ⟨target a, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hsmall (S : Subfunctor X) (hs : #(subSections S) < κ) :
      IsCardinalPresentable S.toFunctor κ :=
    small_sections_presentable hC _ ((Cardinal.mk_congr (sectionsEquiv S)).trans_lt hs)
  have hbot : IsCardinalPresentable ((⊥ : Subfunctor Y).toFunctor) κ := by
    apply small_sections_presentable hC
    have : IsEmpty (Sections ((⊥ : Subfunctor Y).toFunctor)) := ⟨fun x ↦ x.2.2⟩
    simpa using ((Fact.out : κ.IsRegular).aleph0_le.trans_lt' Cardinal.aleph0_pos)
  have hDom (x : Var) : Nonempty (Dom x) := by
    let S := Subfunctor.ofSection x.2
    have := hsmall S ((mk_sections_ofSection x.2).trans_lt hC)
    let l : (⊥ : Subfunctor Y).toFunctor ⟶ Y := Subfunctor.ι _
    let t : (⊥ : Subfunctor Y).toFunctor ⟶ S.toFunctor :=
      { app := fun _ ↦ ↾fun x ↦ x.2.elim
        naturality := fun _ _ _ ↦ by ext x; exact x.2.elim }
    have sq : CommSq t l S.ι i := ⟨by ext c x; exact x.2.elim⟩
    obtain ⟨ρ, _⟩ := IsCardinalPure.exists_of_commSq κ sq
    exact ⟨h.app x.1 (ρ.app x.1 ⟨x.2, Subfunctor.mem_ofSection_obj x.2⟩)⟩
  have hDomSize (x : Var) : #(Dom x) < δ :=
    (Cardinal.mk_le_of_injective (f := fun d : Dom x ↦ (⟨x.1, d⟩ : Sections D))
      (by intro a b hab; cases hab; rfl)).trans_lt hD
  have localSolution (s : Set E) (hs : #s < κ) :
      ∃ val : ∀ x, Dom x, ∀ e ∈ s, sat e (fun x ↦ val x.1) := by
    let P₀ : E → Subfunctor Y := Sum.elim (fun y ↦ Subfunctor.ofSection y.2) (fun _ ↦ ⊥)
    let Q₀ : E → Subfunctor X := Sum.elim (fun y ↦ Subfunctor.ofSection (param y).2)
      (fun a ↦ Subfunctor.ofSection (source a).2)
    let P := ⨆ e : s, P₀ e.1
    let Q := ⨆ e : s, Q₀ e.1
    have hUnion {Z : Cᵒᵖ ⥤ Type} (S : s → Subfunctor Z)
        (hS : ∀ e, #(subSections (S e)) < κ) : #(subSections (⨆ e, S e)) < κ := by
      rw [sections_iSup]
      exact Cardinal.mk_iUnion_le_sum_mk.trans_lt (sum_lt_of_isRegular Fact.out hs hS)
    have : IsCardinalPresentable P.toFunctor κ := by
      apply small_sections_presentable hC
      rw [Cardinal.mk_congr (sectionsEquiv P)]
      apply hUnion
      rintro ⟨y | a, _⟩
      · exact (mk_sections_ofSection y.2).trans_lt hC
      · have : IsEmpty ↥(subSections (⊥ : Subfunctor Y)) := ⟨fun x ↦ x.2⟩
        simpa [P₀] using ((Fact.out : κ.IsRegular).aleph0_le.trans_lt' Cardinal.aleph0_pos)
    have : IsCardinalPresentable Q.toFunctor κ := hsmall Q (hUnion _ (by
      rintro ⟨y | a, _⟩
      · exact (mk_sections_ofSection (param y).2).trans_lt hC
      · exact (mk_sections_ofSection (source a).2).trans_lt hC))
    have hPQ : P.image i ≤ Q := by
      rw [Subfunctor.image_iSup]
      apply iSup_le
      rintro ⟨y | a, he⟩
      · exact (Subfunctor.ofSection_image y.2 i).le.trans
          (le_iSup (fun e : s ↦ Q₀ e.1) ⟨.inl y, he⟩)
      · rintro c x ⟨y, hy, _⟩
        exact hy.elim
    let t : P.toFunctor ⟶ Q.toFunctor := Subfunctor.lift (P.ι ≫ i)
      (by rw [Subfunctor.range_comp, Subfunctor.range_ι]; exact hPQ)
    obtain ⟨ρ, hρ⟩ := IsCardinalPure.exists_of_commSq κ
      (show CommSq t P.ι Q.ι i from ⟨rfl⟩)
    let val (x : Var) : Dom x :=
      if hx : x.2 ∈ Q.obj x.1 then h.app x.1 (ρ.app x.1 ⟨x.2, hx⟩)
      else (hDom x).some
    refine ⟨val, ?_⟩
    rintro (y | a) he
    · have hy : y.2 ∈ P.obj y.1 :=
        (le_iSup (fun e : s ↦ P₀ e.1) ⟨.inl y, he⟩) _ (Subfunctor.mem_ofSection_obj y.2)
      have hx : (param y).2 ∈ Q.obj y.1 := hPQ _ ⟨y.2, hy, rfl⟩
      change val (param y) = _
      dsimp only [val]
      rw [dite_eq_left (show (param y).2 ∈ Q.obj (param y).1 from hx)]
      exact congrArg (h.app y.1) (congr_fun (congrArg (fun f ↦ (f.app y.1).hom) hρ) ⟨y.2, hy⟩)
    · have hx : (source a).2 ∈ Q.obj a.1.left :=
        (le_iSup (fun e : s ↦ Q₀ e.1) ⟨.inr a, he⟩) _ (Subfunctor.mem_ofSection_obj a.2)
      have hy : (target a).2 ∈ Q.obj a.1.right := Q.map a.1.hom hx
      change D.map a.1.hom (val (source a)) = val (target a)
      dsimp only [val]
      rw [dite_eq_left (show (source a).2 ∈ Q.obj (source a).1 from hx),
        dite_eq_left (show (target a).2 ∈ Q.obj (target a).1 from hy)]
      exact (NatTrans.naturality_apply (ρ ≫ h) a.1.hom ⟨a.2, hx⟩).symm
  obtain ⟨val, hval⟩ := exists_global_solution hδ hδreg Fact.out hδκ hExt Dom hDom
    hDomSize vars sat localSolution
  let g : X ⟶ D :=
    { app := fun c ↦ ↾fun x ↦ val ⟨c, x⟩
      naturality := fun c d f ↦ by
        ext x
        exact (hval (.inr ⟨Arrow.mk f, x⟩)).symm }
  refine ⟨g, ?_⟩
  ext c y
  exact hval (.inl ⟨c, y⟩)

private lemma mk_subSections_iSup_le {C : Type} [SmallCategory C]
    {X : Cᵒᵖ ⥤ Type} {μ : Cardinal.{0}} (hμ : ℵ₀ ≤ μ) {I : Type}
    (hI : #I ≤ μ) (S : I → Subfunctor X) (hS : ∀ i, #(subSections (S i)) ≤ μ) :
    #(subSections (⨆ i, S i)) ≤ μ := by
  rw [sections_iSup]
  exact (Cardinal.mk_iUnion_le _).trans
    ((mul_le_mul' hI (ciSup_le' hS)).trans_eq (mul_eq_self hμ))

/-- Close a bounded subpresheaf under witnesses to the purity squares. The small model
makes the collection of possible top arrows a set. -/
private lemma bounded_pure_subfunctor {C : Type} [SmallCategory C] (κ : Cardinal.{0})
    [Fact κ.IsRegular] :
    ∃ μ : Cardinal.{0}, #(Arrow Cᵒᵖ) ≤ μ ∧ ℵ₀ ≤ μ ∧
      ∀ (X : Cᵒᵖ ⥤ Type) (S : Subfunctor X), #(subSections S) ≤ μ →
        ∃ T : Subfunctor X, S ≤ T ∧ #(subSections T) ≤ μ ∧ IsCardinalPure κ T.ι := by
  classical
  let P := (isCardinalPresentable (Cᵒᵖ ⥤ Type) κ).FullSubcategory
  let J := SmallModel.{0} P
  let e : P ≌ J := equivSmallModel P
  let A : J ⥤ (Cᵒᵖ ⥤ Type) := e.inverse ⋙ (isCardinalPresentable _ κ).ι
  -- Bound the arrows and the section sets of the chosen presentable representatives.
  let θ := Order.succ (max ℵ₀ (max #(Arrow Cᵒᵖ)
    (max #(Arrow J) #(Σ j : J, Sections (A.obj j)))))
  have hθreg : θ.IsRegular := isRegular_succ (le_max_left _ _)
  let : Fact θ.IsRegular := ⟨hθreg⟩
  have hθC : #(Arrow Cᵒᵖ) < θ :=
    (le_max_left _ _ |>.trans (le_max_right ℵ₀ _)).trans_lt (Order.lt_succ _)
  have hθJ : #(Arrow J) < θ :=
    (le_max_left _ _ |>.trans (le_max_right #(Arrow Cᵒᵖ) _) |>.trans
      (le_max_right ℵ₀ _)).trans_lt (Order.lt_succ _)
  have hθA (j : J) : #(Sections (A.obj j)) < θ := by
    refine (Cardinal.mk_le_of_injective (f := fun x : Sections (A.obj j) ↦ (⟨j, x⟩ : Σ j : J, Sections (A.obj j))) ?_).trans_lt ?_
    · intro x y h
      exact (Sigma.mk.inj_iff.mp h).2.eq
    · exact (le_max_right #(Arrow J) _ |>.trans (le_max_right #(Arrow Cᵒᵖ) _) |>.trans
        (le_max_right ℵ₀ _)).trans_lt (Order.lt_succ _)
  let μ : Cardinal.{0} := 2 ^ θ
  have hθμ : θ ≤ μ := (cantor θ).le
  have hμ : ℵ₀ ≤ μ := hθreg.aleph0_le.trans hθμ
  have hpow : μ ^ θ = μ := by
    change (2 ^ θ) ^ θ = 2 ^ θ
    rw [← power_mul, mul_eq_self hθreg.aleph0_le]
  refine ⟨μ, hθC.le.trans hθμ, hμ, ?_⟩
  intro X S hS
  let Square (B : Subfunctor X) :=
    {q : Σ a : Arrow J, A.obj a.left ⟶ B.toFunctor //
      ∃ g : A.obj q.1.right ⟶ X, A.map q.1.hom ≫ g = q.2 ≫ B.ι}
  let step (B : Subfunctor X) : Subfunctor X :=
    B ⊔ ⨆ q : Square B, Subfunctor.range q.2.choose
  have hstep_le (B : Subfunctor X) : B ≤ step B := le_sup_left
  have hstep (B : Subfunctor X) (hB : #(subSections B) ≤ μ) :
      #(subSections (step B)) ≤ μ := by
    have hhom (a : Arrow J) : #(A.obj a.left ⟶ B.toFunctor) ≤ μ := by
      calc
        _ ≤ #(Sections (A.obj a.left) → Sections B.toFunctor) := by
          apply Cardinal.mk_le_of_injective (f := fun f (x : Sections (A.obj a.left)) ↦
            (⟨x.1, f.app x.1 x.2⟩ : Sections B.toFunctor))
          intro f g hfg
          ext c x
          exact (Sigma.mk.inj_iff.mp (congrFun hfg ⟨c, x⟩)).2.eq
        _ = #(Sections B.toFunctor) ^ #(Sections (A.obj a.left)) := by simp
        _ ≤ μ ^ θ := by
          have hB' : #(Sections B.toFunctor) ≤ μ :=
            (Cardinal.mk_congr (sectionsEquiv B)).le.trans hB
          exact (power_le_power_right hB').trans
            (power_le_power_left (Cardinal.aleph0_pos.trans_le hμ).ne' (hθA _).le)
        _ = μ := hpow
    have hindex : #(Square B) ≤ μ := by
      apply (Cardinal.mk_subtype_le _).trans
      rw [Cardinal.mk_sigma]
      exact (sum_le_mk_mul_iSup _).trans
        ((mul_le_mul' (hθJ.le.trans hθμ) (ciSup_le' hhom)).trans_eq (mul_eq_self hμ))
    change #(↥(subSections B ∪ subSections (⨆ q : Square B, Subfunctor.range q.2.choose))) ≤ μ
    exact (mk_union_le _ _).trans (add_le_of_le hμ hB
      (mk_subSections_iSup_le hμ hindex _ (fun q ↦
        (mk_sections_range _).trans ((hθA q.1.1.right).le.trans hθμ))))
  let : NoMaxOrder θ.ord.ToType := Cardinal.noMaxOrder hθreg.aleph0_le
  have : Nonempty θ.ord.ToType := Cardinal.nonempty_ord_toType hθreg.ne_zero
  let := WellFoundedLT.toOrderBot θ.ord.ToType
  let stage (j : θ.ord.ToType) := supTransfiniteIterate step j S
  let T := ⨆ j, stage j
  have hstage (j : θ.ord.ToType) : #(subSections (stage j)) ≤ μ := by
    change #(subSections (supTransfiniteIterate step j S)) ≤ μ
    induction j using SuccOrder.limitRecOn with
    | isMin j hj =>
        rwa [supTransfiniteIterate_of_isMin _ _ hj]
    | succ j hj ih =>
        rw [supTransfiniteIterate_succ_of_not_isMax _ _ hj]
        exact hstep _ ih
    | isSuccLimit j hj ih =>
        rw [supTransfiniteIterate_limit _ _ hj]
        apply mk_subSections_iSup_le hμ (I := Set.Iio j) _
          (fun k ↦ supTransfiniteIterate step k.1 S) (fun k ↦ ih k.1 k.2)
        exact (Cardinal.mk_subtype_le _).trans (by simpa using hθμ)
  refine ⟨T, ?_, mk_subSections_iSup_le hμ (by simpa using hθμ) stage hstage, ?_⟩
  · rw [← supTransfiniteIterate_bot step S (J := θ.ord.ToType)]
    exact le_iSup stage ⊥
  have hmono : Monotone stage := fun _ _ h ↦ supTransfiniteIterate_mono S hstep_le h
  have factor (a : J) (l : A.obj a ⟶ T.toFunctor) :
      ∃ (j : θ.ord.ToType) (l' : A.obj a ⟶ (stage j).toFunctor),
        l' ≫ Subfunctor.homOfLe (le_iSup stage j) = l := by
    have hmem (x : Sections (A.obj a)) :
        ∃ j, (l.app x.1 x.2).1 ∈ (stage j).obj x.1 :=
      Set.mem_iUnion.mp ((congrArg
        (fun S : Set (X.obj x.1) ↦ (l.app x.1 x.2).1 ∈ S)
        (Subfunctor.iSup_obj stage x.1)).mp (l.app x.1 x.2).2)
    choose j hj using hmem
    have hcard : HasCardinalLT (Sections (A.obj a)) θ :=
      (hasCardinalLT_iff_cardinal_mk_lt _ _).2 (hθA a)
    let k := IsCardinalFiltered.max j hcard
    have hk : Subfunctor.range (l ≫ T.ι) ≤ stage k := by
      rintro c _ ⟨x, rfl⟩
      exact hmono (leOfHom (IsCardinalFiltered.toMax j hcard ⟨c, x⟩)) c (hj ⟨c, x⟩)
    refine ⟨k, Subfunctor.lift _ hk, ?_⟩
    apply (cancel_mono T.ι).1
    calc
      _ = Subfunctor.lift (l ≫ T.ι) hk ≫
          (Subfunctor.homOfLe (le_iSup stage k) ≫ T.ι) := Category.assoc _ _ _
      _ = Subfunctor.lift (l ≫ T.ι) hk ≫ (stage k).ι :=
        congrArg (fun f ↦ Subfunctor.lift (l ≫ T.ι) hk ≫ f)
          (Subfunctor.homOfLe_ι (le_iSup stage k))
      _ = l ≫ T.ι := Subfunctor.lift_ι ..
  constructor
  intro P₁ Q₁ t l r hP₁ hQ₁ sq
  let P' : P := ⟨P₁, hP₁⟩
  let Q' : P := ⟨Q₁, hQ₁⟩
  let p := ((isCardinalPresentable _ κ).ι).mapIso (e.unitIso.app P')
  let q := ((isCardinalPresentable _ κ).ι).mapIso (e.unitIso.app Q')
  let a : Arrow J := Arrow.mk (e.functor.map (ObjectProperty.homMk (X := P') (Y := Q') t))
  have ha : A.map a.hom = p.inv ≫ t ≫ q.hom := by
    have hn := congrArg (fun f ↦ f.hom) (e.unitIso.hom.naturality
      (ObjectProperty.homMk (X := P') (Y := Q') t))
    change t ≫ q.hom = p.hom ≫ A.map a.hom at hn
    rw [hn, Iso.inv_hom_id_assoc]
  obtain ⟨j, l', hl'⟩ := factor a.left (p.inv ≫ l)
  have hsq : A.map a.hom ≫ (q.inv ≫ r) = l' ≫ (stage j).ι := by
    rw [ha, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, sq.w]
    calc
      _ = (l' ≫ Subfunctor.homOfLe (le_iSup stage j)) ≫ T.ι :=
        congrArg (fun f ↦ f ≫ T.ι) hl'.symm
      _ = _ := Category.assoc _ _ _ |>.trans
        (congrArg (fun f ↦ l' ≫ f) (Subfunctor.homOfLe_ι (le_iSup stage j)))
  let w : Square (stage j) := ⟨⟨a, l'⟩, ⟨q.inv ≫ r, hsq⟩⟩
  let g := w.2.choose
  have hg : A.map a.hom ≫ g = l' ≫ (stage j).ι := w.2.choose_spec
  have hRange : Subfunctor.range g ≤ T :=
    (le_iSup (fun v : Square (stage j) ↦ Subfunctor.range v.2.choose) w).trans
      (le_sup_right.trans (show step (stage j) ≤ T from by
        change step (supTransfiniteIterate step j S) ≤ T
        rw [← supTransfiniteIterate_succ step S j]
        exact le_iSup stage (Order.succ j)))
  refine ⟨q.hom ≫ Subfunctor.lift g hRange, ?_⟩
  apply (cancel_mono T.ι).1
  simp only [Category.assoc, Subfunctor.lift_ι]
  have htg : t ≫ q.hom ≫ g = p.hom ≫ (A.map a.hom ≫ g) := by
    rw [ha]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [htg, hg]
  have hlj : l' ≫ (stage j).ι = (p.inv ≫ l) ≫ T.ι := by
    calc
      _ = (l' ≫ Subfunctor.homOfLe (le_iSup stage j)) ≫ T.ι :=
        (congrArg (fun f ↦ l' ≫ f) (Subfunctor.homOfLe_ι (le_iSup stage j)).symm).trans
          (Category.assoc _ _ _).symm
      _ = _ := congrArg (fun f ↦ f ≫ T.ι) hl'
  rw [hlj]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The reflective presheaf presentation of a locally presentable category. -/
private lemma exists_presheaf_presentation (L : Type 1) [Category.{0} L]
    [IsLocallyPresentable.{0} L] :
    ∃ (C : Type) (_ : SmallCategory C) (F : (Cᵒᵖ ⥤ Type) ⥤ L)
      (J : L ⥤ Cᵒᵖ ⥤ Type), Nonempty (F ⊣ J) ∧ Nonempty J.FullyFaithful := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{0} L
  let P := (isCardinalPresentable L κ).FullSubcategory
  let C := SmallModel.{0} P
  let e : P ≌ C := equivSmallModel P
  let A : C ⥤ L := e.inverse ⋙ (isCardinalPresentable L κ).ι
  have : A.IsDense :=
    (Functor.IsDense.comp_left_iff_of_isEquivalence _ _).2 inferInstance
  exact ⟨C, inferInstance, shrinkYoneda.{0}.leftKanExtension A,
    restrictedShrinkYoneda.{0} A,
    ⟨Presheaf.restrictedShrinkYonedaAdjunction (shrinkYoneda.{0}.leftKanExtensionUnit A)⟩,
    ⟨Functor.FullyFaithful.ofFullyFaithful _⟩⟩

/-- A cocontinuous functor out of a locally presentable category is a left adjoint.
Apply the presheaf adjoint theorem and restrict the resulting adjunction along the
fully faithful right adjoint of the presentation. -/
private lemma isLeftAdjoint_of_locallyPresentable {L D : Type 1}
    [Category.{0} L] [Category.{0} D] [IsLocallyPresentable.{0} L]
    [HasColimitsOfSize.{0, 0} D] (I : L ⥤ D) [PreservesColimitsOfSize.{0, 0} I] :
    I.IsLeftAdjoint := by
  obtain ⟨C, _, F, J, ⟨adj⟩, ⟨hJ⟩⟩ := exists_presheaf_presentation L
  let := hJ.full
  let := hJ.faithful
  let := adj.leftAdjoint_preservesColimits
  let H := F ⋙ I
  let := Presheaf.isLeftAdjoint_of_preservesColimits H
  let G := H.rightAdjoint
  let adjH : H ⊣ G := Adjunction.ofIsLeftAdjoint H
  have unitIso (B : D) : IsIso (adj.unit.app (G.obj B)) := by
    let X := G.obj B
    let u : X ⟶ J.obj (F.obj X) := adj.unit.app X
    have hFu : IsIso (F.map u) := isIso_of_comp_hom_eq_id _ (adj.left_triangle_components X)
    have hHu : IsIso (H.map u) := I.map_isIso (F.map u)
    let s : J.obj (F.obj X) ⟶ X :=
      adjH.homEquiv _ _ (inv (H.map u) ≫ adjH.counit.app B)
    have hs : u ≫ s = 𝟙 X := by
      change u ≫ adjH.homEquiv _ _ _ = 𝟙 X
      rw [← adjH.homEquiv_naturality_left, IsIso.hom_inv_id_assoc]
      apply (adjH.homEquiv X B).symm.injective
      rw [Equiv.symm_apply_apply]
      rw [adjH.homEquiv_counit, H.map_id, Category.id_comp]
    have hs' : s ≫ u = 𝟙 (J.obj (F.obj X)) := by
      obtain ⟨f, hf⟩ := hJ.map_surjective (s ≫ u)
      have h : u ≫ J.map f = u ≫ J.map (𝟙 (F.obj X)) := by
        rw [hf, ← Category.assoc, hs, Category.id_comp, J.map_id, Category.comp_id]
      have hf' : f = 𝟙 (F.obj X) := (adj.homEquiv X _).injective
        ((adj.homEquiv_unit (f := f)).trans (h.trans (adj.homEquiv_unit (f := 𝟙 _)).symm))
      rw [← hf, hf', J.map_id]
    exact ⟨⟨s, hs, hs'⟩⟩
  let comm₁ : J ⋙ H ≅ I ⋙ 𝟭 D :=
    (Functor.associator J F I).symm ≪≫ Functor.isoWhiskerRight (asIso adj.counit) I ≪≫
      I.leftUnitor ≪≫ I.rightUnitor.symm
  let u : G ≅ G ⋙ (F ⋙ J) :=
    NatIso.ofComponents (fun B ↦ @asIso _ _ _ _ (adj.unit.app (G.obj B)) (unitIso B))
      (fun f ↦ adj.unit.naturality (G.map f))
  let comm₂ : 𝟭 D ⋙ G ≅ (G ⋙ F) ⋙ J :=
    G.leftUnitor ≪≫ u ≪≫ (Functor.associator G F J).symm
  exact (adjH.restrictFullyFaithful hJ (Functor.FullyFaithful.ofFullyFaithful _)
    comm₁ comm₂).isLeftAdjoint

private lemma mk_kernel_sections_le {C : Type} [SmallCategory C]
    {U V : Cᵒᵖ ⥤ Type} (s : U ⟶ V) :
    #(Sections (pullback s s)) ≤ #(Sections U) * #(Sections U) := by
  calc
    _ ≤ #(Sections U × Sections U) := by
      apply Cardinal.mk_le_of_injective (f := fun x : Sections (pullback s s) ↦
        ((⟨x.1, (pullback.fst s s).app x.1 x.2⟩ : Sections U),
         (⟨x.1, (pullback.snd s s).app x.1 x.2⟩ : Sections U)))
      rintro ⟨c, x⟩ ⟨d, y⟩ h
      have hcd : c = d := congrArg (fun z : Sections U × Sections U ↦ z.1.1) h
      subst d
      have hp := (IsPullback.of_hasPullback s s).map ((evaluation Cᵒᵖ (Type 0)).obj c)
      have hxy : x = y := Types.ext_of_isPullback hp
        ((Sigma.mk.inj_iff.mp (congrArg Prod.fst h)).2.eq)
        ((Sigma.mk.inj_iff.mp (congrArg Prod.snd h)).2.eq)
      cases hxy
      rfl
    _ = _ := by simp [Cardinal.mk_prod]

/-- Proposition I.4.1, Steps 1 and 2.
Under `ASC_infty`, in any presheaf category `Cᵒᵖ ⥤ Type 0`, for any small class of morphisms
`W`, the co-orthogonality class `W.isColocal` is coreflective (`W.isColocal.ι.IsLeftAdjoint`). -/
private lemma isLeftAdjoint_isColocal_presheaf
    (hASC : ASC_infty)
    (C : Type 0) [SmallCategory C]
    (W : MorphismProperty (Cᵒᵖ ⥤ Type 0)) [MorphismProperty.IsSmall.{0} W] :
    W.isColocal.ι.IsLeftAdjoint := by
  classical
  obtain ⟨ι, U, V, s, rfl⟩ :=
    (MorphismProperty.isSmall_iff_eq_ofHoms.{0} W).1 inferInstance
  let W := MorphismProperty.ofHoms s
  let b := max ℵ₀ (max #(Arrow Cᵒᵖ) #(Σ j : ι, Sections (U j) ⊕ Sections (V j)))
  let δ := Order.succ b
  have hδreg : δ.IsRegular := isRegular_succ (le_max_left _ _)
  have hδ : ℵ₀ < δ := (le_max_left _ _).trans_lt (Order.lt_succ b)
  have hCδ : #(Arrow Cᵒᵖ) < δ :=
    (le_max_left _ _ |>.trans (le_max_right ℵ₀ _)).trans_lt (Order.lt_succ b)
  have hUV : #(Σ j : ι, Sections (U j) ⊕ Sections (V j)) < δ :=
    (le_max_right #(Arrow Cᵒᵖ) _ |>.trans (le_max_right ℵ₀ _)).trans_lt (Order.lt_succ b)
  have hU (j : ι) : #(Sections (U j)) < δ :=
    (Cardinal.mk_le_of_injective (f := fun x : Sections (U j) ↦
      (⟨j, .inl x⟩ : Σ j : ι, Sections (U j) ⊕ Sections (V j)))
      (by intro x y h; cases h; rfl)).trans_lt hUV
  have hV (j : ι) : #(Sections (V j)) < δ :=
    (Cardinal.mk_le_of_injective (f := fun x : Sections (V j) ↦
      (⟨j, .inr x⟩ : Σ j : ι, Sections (U j) ⊕ Sections (V j)))
      (by intro x y h; cases h; rfl)).trans_lt hUV
  obtain ⟨κ, hδκ, hκreg, hExt⟩ := hASC δ hδ hδreg
  let : Fact κ.IsRegular := ⟨hκreg⟩
  have hC := hCδ.trans_le hδκ
  have closed {Y X : Cᵒᵖ ⥤ Type} (i : Y ⟶ X) [IsCardinalPure κ i]
      (hX : W.isColocal X) : W.isColocal Y := by
    intro A B f hf
    change MorphismProperty.ofHoms s f at hf
    cases hf with
    | mk j =>
      let f := s j
      have hXf := hX f (show W f from ⟨j⟩)
      refine ⟨fun g₁ g₂ he ↦ ?_, fun g ↦ ?_⟩
      · change g₁ ≫ f = g₂ ≫ f at he
        let k := pullback.lift g₁ g₂ he
        have hkSize : #(Sections (pullback f f)) < δ :=
          (mk_kernel_sections_le f).trans_lt
            (mul_lt_of_lt hδ.le (hU j) (hU j))
        obtain ⟨k', hk'⟩ :=
          extend_to_small_presheaf hδ hδreg hδκ hC hExt hkSize i k
        have hcomm : k' ≫ pullback.fst f f = k' ≫ pullback.snd f f :=
          hXf.1 (by simp only [Category.assoc, pullback.condition])
        calc
          g₁ = i ≫ (k' ≫ pullback.fst f f) := by simp [← Category.assoc, hk', k]
          _ = i ≫ (k' ≫ pullback.snd f f) := by rw [hcomm]
          _ = g₂ := by simp [← Category.assoc, hk', k]
      · obtain ⟨g', hg'⟩ := extend_to_small_presheaf hδ hδreg hδκ hC hExt (hV j) i g
        obtain ⟨k, hk⟩ := hXf.2 g'
        have hk' : k ≫ f = g' := hk
        exact ⟨i ≫ k, (Category.assoc _ _ _).trans (congrArg (i ≫ ·) hk' |>.trans hg')⟩
  obtain ⟨μ, hCμ, hμ, hull⟩ := bounded_pure_subfunctor (C := C) κ
  let γ := Order.succ μ
  let : Fact γ.IsRegular := ⟨isRegular_succ hμ⟩
  let S : ObjectProperty W.isColocal.FullSubcategory := fun X ↦ #(Sections X.obj) ≤ μ
  have size_presentable (X : W.isColocal.FullSubcategory) (hX : S X) :
      IsCardinalPresentable X.obj γ :=
    small_sections_presentable (hCμ.trans_lt (Order.lt_succ μ)) _
      (hX.trans_lt (Order.lt_succ μ))
  have : ObjectProperty.EssentiallySmall.{0} S := by
    let P : ObjectProperty (Cᵒᵖ ⥤ Type) := isCardinalPresentable _ γ
    let Q : ObjectProperty (Cᵒᵖ ⥤ Type) := fun X ↦ W.isColocal X ∧ P X
    have : ObjectProperty.EssentiallySmall.{0} Q := .of_le (Q := P) (fun _ h ↦ h.2)
    obtain ⟨R, _, hRQ, hQR⟩ := ObjectProperty.EssentiallySmall.exists_small_le.{0} Q
    let T : ObjectProperty W.isColocal.FullSubcategory := fun X ↦ R X.obj
    have : ObjectProperty.Small.{0} T := by
      exact small_of_injective (f := fun X : Subtype T ↦ (⟨X.1.obj, X.2⟩ : Subtype R))
        (fun _ _ h ↦ Subtype.ext (ObjectProperty.FullSubcategory.ext (congrArg Subtype.val h)))
    refine ⟨T, inferInstance, fun X hX ↦ ?_⟩
    obtain ⟨Y, hY, ⟨e⟩⟩ := hQR X.obj ⟨X.property, size_presentable X hX⟩
    exact ⟨⟨Y, (hRQ Y hY).1⟩, hY, ⟨ObjectProperty.isoMk W.isColocal e⟩⟩
  have : HasColimitsOfSize.{0, 0} W.isColocal.FullSubcategory := ⟨fun _ _ ↦ inferInstance⟩
  have : PreservesColimitsOfSize.{0, 0} W.isColocal.ι :=
    { preservesColimitsOfShape := fun {_} [_] ↦ inferInstance }
  have : W.isColocal.ι.IsCardinalAccessible γ :=
    { preservesColimitOfShape := fun _ _ _ ↦ inferInstance }
  have hgen : S.IsCardinalFilteredGenerator γ := by
    constructor
    · intro X hX
      have hp : IsCardinalPresentable (W.isColocal.ι.obj X) γ := size_presentable X hX
      have hco : (uliftCoyoneda.{0}.obj (Opposite.op (W.isColocal.ι.obj X))).IsCardinalAccessible γ :=
        (isCardinalPresentable_iff_isCardinalAccessible_uliftCoyoneda_obj.{0} _ _).1 hp
      rw [isCardinalPresentable_iff, isCardinalPresentable_iff_isCardinalAccessible_uliftCoyoneda_obj.{0}]
      exact Functor.isCardinalAccessible_of_natIso (W.isColocal.fullyFaithfulι.homNatIso' X) γ
    · intro X
      let J := {Y : Subfunctor X.obj // #(subSections Y) ≤ μ ∧ IsCardinalPure κ Y.ι}
      have hj : IsCardinalFiltered J γ := by
        apply isCardinalFiltered_preorder
        intro K f hK
        have hKμ : #K ≤ μ :=
          Order.lt_succ_iff.mp hK
        obtain ⟨T, hT, hsize, hpure⟩ := hull X.obj (⨆ k, (f k).1)
          (mk_subSections_iSup_le hμ hKμ _ (fun k ↦ (f k).2.1))
        exact ⟨⟨T, hsize, hpure⟩, fun k ↦ (le_iSup (fun k ↦ (f k).1) k).trans hT⟩
      have hfilt := isFiltered_of_isCardinalFiltered J γ
      let F : J ⥤ W.isColocal.FullSubcategory :=
        { obj := fun Y ↦ ⟨Y.1.toFunctor, by
            have := Y.2.2
            exact closed Y.1.ι X.property⟩
          map := fun f ↦ ObjectProperty.homMk (Subfunctor.homOfLe (leOfHom f)) }
      let c : Cocone F :=
        { pt := X
          ι.app := fun Y ↦ ObjectProperty.homMk Y.1.ι
          ι.naturality := fun _ _ f ↦ by
            apply ObjectProperty.hom_ext
            exact Subfunctor.homOfLe_ι (leOfHom f) }
      have hc : IsColimit c := by
        apply isColimitOfReflects W.isColocal.ι
        apply evaluationJointlyReflectsColimits
        intro a
        apply Types.FilteredColimit.isColimitOf'
        · intro x
          obtain ⟨T, hT, hsize, hpure⟩ := hull X.obj (Subfunctor.ofSection x)
            ((mk_sections_ofSection x).trans hCμ)
          exact ⟨⟨T, hsize, hpure⟩, ⟨x, hT _ (Subfunctor.mem_ofSection_obj x)⟩, rfl⟩
        · intro Y x y h
          exact ⟨Y, 𝟙 Y, congrArg _ (Subtype.ext h)⟩
      exact ⟨J, inferInstance, hj, ⟨⟨⟨F, c.ι, hc⟩, fun Y ↦
        (Cardinal.mk_congr (sectionsEquiv Y.1)).le.trans Y.2.1⟩⟩⟩
  have : IsCardinalLocallyPresentable W.isColocal.FullSubcategory γ :=
    { toHasCardinalFilteredGenerator := hgen.hasCardinalFilteredGenerator }
  have : IsLocallyPresentable.{0} W.isColocal.FullSubcategory :=
    ⟨⟨γ, inferInstance, inferInstance⟩⟩
  exact isLeftAdjoint_of_locallyPresentable W.isColocal.ι

/-- Proposition I.4.1, Step 3.
Transfer coreflectivity of `W.isColocal` from presheaf categories to any locally presentable
category `L` using its reflective presheaf presentation (restricted Yoneda on a small full
subcategory of `λ`-presentable objects + left Kan extension). -/
theorem problem01_asc_upper :
    ASC_infty →
    ∀ (L : Type 1) [Category.{0} L] [IsLocallyPresentable.{0} L]
      (W : MorphismProperty L) [MorphismProperty.IsSmall.{0} W],
      W.isColocal.ι.IsLeftAdjoint := by
  classical
  intro hASC L _ _ W _
  obtain ⟨C, _, F, J, ⟨adj⟩, ⟨hJ⟩⟩ := exists_presheaf_presentation L
  obtain ⟨ι, U, V, s, rfl⟩ :=
    (MorphismProperty.isSmall_iff_eq_ofHoms.{0} W).1 inferInstance
  let W' := MorphismProperty.ofHoms (fun i ↦ J.map (s i))
  have test {X : L} : (MorphismProperty.ofHoms s).isColocal X ↔
      ∀ i, Function.Bijective (fun f : X ⟶ U i ↦ f ≫ s i) := by
    constructor
    · intro h i
      exact h _ ⟨i⟩
    · intro h _ _ f hf
      cases hf
      exact h _
  have test' {X : Cᵒᵖ ⥤ Type 0} : W'.isColocal X ↔
      ∀ i, Function.Bijective (fun f : X ⟶ J.obj (U i) ↦ f ≫ J.map (s i)) := by
    constructor
    · intro h i
      exact h _ ⟨i⟩
    · intro h _ _ f hf
      cases hf
      exact h _
  have compBijection {α β α' β' : Type} (a : α ≃ α') (b : β ≃ β')
      (f : α → β) (g : α' → β') (h : ∀ x, b (f x) = g (a x)) :
      Function.Bijective f ↔ Function.Bijective g := by
    have hc : b ∘ f = g ∘ a := funext h
    rw [← Function.Bijective.of_comp_iff' b.bijective f, hc]
    exact Function.Bijective.of_comp_iff g a.bijective
  have hF (X : Cᵒᵖ ⥤ Type 0) : (MorphismProperty.ofHoms s).isColocal (F.obj X) ↔
      W'.isColocal X := by
    rw [test, test']
    exact forall_congr' fun i ↦ compBijection (adj.homEquiv X (U i))
      (adj.homEquiv X (V i)) _ _ (fun f ↦ adj.homEquiv_naturality_right f (s i))
  have hJcol (X : L) : (MorphismProperty.ofHoms s).isColocal X ↔ W'.isColocal (J.obj X) := by
    rw [test, test']
    exact forall_congr' fun i ↦ compBijection (hJ.homEquiv (X := X) (Y := U i))
      (hJ.homEquiv (X := X) (Y := V i)) _ _ (fun f ↦ J.map_comp f (s i))
  let := isLeftAdjoint_isColocal_presheaf hASC C W'
  let coref := Adjunction.ofIsLeftAdjoint W'.isColocal.ι
  apply isLeftAdjoint_iff_hasTerminal_costructuredArrow.2
  intro B
  let T := (W'.isColocal.ι.rightAdjoint).obj (J.obj B)
  let c : T.obj ⟶ J.obj B := coref.counit.app (J.obj B)
  have hc (S : Cᵒᵖ ⥤ Type 0) (hS : W'.isColocal S) :
      Function.Bijective (fun f : S ⟶ T.obj ↦ f ≫ c) := by
    let S' : W'.isColocal.FullSubcategory := ⟨S, hS⟩
    have hh := ((coref.homEquiv S' (J.obj B)).symm).bijective
    let e : (S' ⟶ T) ≃ (S ⟶ T.obj) := W'.isColocal.fullyFaithfulι.homEquiv
    apply (Function.Bijective.of_comp_iff _ e.bijective).1
    have heq : (fun f : S' ⟶ T ↦ e f ≫ c) = (coref.homEquiv S' (J.obj B)).symm :=
      funext fun f ↦ (coref.homEquiv_counit (g := f)).symm
    change Function.Bijective (fun f : S' ⟶ T ↦ e f ≫ c)
    rw [heq]
    exact hh
  let d : F.obj T.obj ⟶ B := (adj.homEquiv _ _).symm c
  let η : T.obj ⟶ J.obj (F.obj T.obj) := adj.unit.app T.obj
  have hd : η ≫ J.map d = c :=
    (adj.homEquiv_unit (f := d)).symm.trans (Equiv.apply_symm_apply _ _)
  have hFT := (hF T.obj).2 T.property
  obtain ⟨t, ht₀⟩ := (hc (J.obj (F.obj T.obj)) ((hJcol _).1 hFT)).2 (J.map d)
  have ht : t ≫ c = J.map d := ht₀
  have hηt : η ≫ t = 𝟙 T.obj := by
    apply (hc T.obj T.property).1
    change (η ≫ t) ≫ c = 𝟙 T.obj ≫ c
    rw [Category.assoc, ht, hd, Category.id_comp]
  have htη : t ≫ η = 𝟙 (J.obj (F.obj T.obj)) := by
    have eq : η ≫ (t ≫ η) = η ≫ 𝟙 (J.obj (F.obj T.obj)) := by
      rw [← Category.assoc, hηt, Category.id_comp, Category.comp_id]
    obtain ⟨u, hu⟩ := hJ.map_surjective (t ≫ η)
    rw [← hu, ← J.map_id] at eq ⊢
    exact congrArg J.map ((adj.homEquiv _ _).injective (by
      simpa only [Adjunction.homEquiv_unit] using eq))
  let R : (MorphismProperty.ofHoms s).isColocal.FullSubcategory := ⟨F.obj T.obj, hFT⟩
  have hR (X : L) (hX : (MorphismProperty.ofHoms s).isColocal X) :
      Function.Bijective (fun f : X ⟶ R.obj ↦ f ≫ d) := by
    apply (compBijection (hJ.homEquiv.trans (Iso.homToEquiv
      (show J.obj R.obj ≅ T.obj from ⟨t, η, htη, hηt⟩)))
      hJ.homEquiv _ (fun f : J.obj X ⟶ T.obj ↦ f ≫ c) ?_).2 (hc _ ((hJcol _).1 hX))
    intro f
    change J.map (f ≫ d) = (J.map f ≫ t) ≫ c
    rw [J.map_comp, Category.assoc, show t ≫ c = J.map d from ht]
  let D : CostructuredArrow (MorphismProperty.ofHoms s).isColocal.ι B :=
    CostructuredArrow.mk (Y := R) d
  have hD : IsTerminal D := IsTerminal.ofUniqueHom (fun X ↦
    CostructuredArrow.homMk (ObjectProperty.homMk ((hR _ X.left.property).2 X.hom |>.choose))
      ((hR _ X.left.property).2 X.hom |>.choose_spec)) (by
    intro X f
    apply CostructuredArrow.hom_ext
    apply ObjectProperty.hom_ext
    exact (hR _ X.left.property).1 ((CostructuredArrow.w f).trans
      ((hR _ X.left.property).2 X.hom |>.choose_spec).symm))
  exact hD.hasTerminal

/-- Lemma I.5.1.
Initial objects in `E_B ⊆ Over B` are precisely `W.isColocal`-coreflections of `B`. -/
theorem problem01_slice_initial
    {K : Type 1} [Category.{0} K] [HasPullbacks K]
    (W : MorphismProperty K) (B : K) :
    let EB : ObjectProperty (Over B) :=
      fun p ↦ ∀ (A : K), W.isColocal A → Function.Bijective (fun (f : A ⟶ p.left) ↦ f ≫ p.hom)
    ∀ (r : EB.FullSubcategory),
      Nonempty (IsInitial r) ↔
        W.isColocal r.obj.left ∧
        ∀ (A : K), W.isColocal A → Function.Bijective (fun (f : A ⟶ r.obj.left) ↦ f ≫ r.obj.hom) := by
  intro EB r
  refine ⟨?_, ?_⟩
  · rintro ⟨hr⟩
    refine ⟨?_, r.property⟩
    intro U V s hs
    have sections (h : r.obj.left ⟶ V) :
        ∃ k : r.obj.left ⟶ pullback h s,
          k ≫ pullback.fst h s = 𝟙 _ ∧
          ∀ l : r.obj.left ⟶ pullback h s, l ≫ pullback.fst h s = 𝟙 _ → l = k := by
      let t := pullback.fst h s
      have ht (A : K) (hA : W.isColocal A) :
          Function.Bijective (fun f : A ⟶ pullback h s ↦ f ≫ t) := by
        refine ⟨fun f g hfg ↦ pullback.hom_ext hfg ?_, fun a ↦ ?_⟩
        · apply (hA s hs).1
          change (f ≫ pullback.snd h s) ≫ s = (g ≫ pullback.snd h s) ≫ s
          calc
            _ = (f ≫ pullback.fst h s) ≫ h := by simp only [Category.assoc, pullback.condition]
            _ = (g ≫ pullback.fst h s) ≫ h := by rw [show f ≫ t = g ≫ t from hfg]
            _ = _ := by simp only [Category.assoc, pullback.condition]
        · obtain ⟨b, hb⟩ := (hA s hs).2 (a ≫ h)
          exact ⟨pullback.lift a b hb.symm, pullback.lift_fst _ _ _⟩
      let rt : EB.FullSubcategory :=
        ⟨Over.mk (t ≫ r.obj.hom), fun A hA ↦ by
          change Function.Bijective (fun f : A ⟶ pullback h s ↦ f ≫ (t ≫ r.obj.hom))
          simpa only [Function.comp_def, Category.assoc] using
            (r.property A hA).comp (ht A hA)⟩
      let k : r ⟶ rt := hr.to rt
      let p : rt ⟶ r := ObjectProperty.homMk (Over.homMk t rfl)
      have hk : k.hom.left ≫ t = 𝟙 _ :=
        congrArg (fun f : r ⟶ r ↦ f.hom.left) (hr.hom_ext (k ≫ p) (𝟙 r))
      refine ⟨k.hom.left, hk, fun l hl ↦ ?_⟩
      let l' : r ⟶ rt := ObjectProperty.homMk (Over.homMk l (by
        change l ≫ t ≫ r.obj.hom = r.obj.hom
        rw [← Category.assoc, hl, Category.id_comp]))
      exact congrArg (fun f : r ⟶ rt ↦ f.hom.left) (hr.hom_ext l' k)
    refine ⟨fun f g hfg ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨k, _, hk⟩ := sections (f ≫ s)
      let l₁ : r.obj.left ⟶ pullback (f ≫ s) s := pullback.lift (𝟙 _) f (Category.id_comp _)
      let l₂ : r.obj.left ⟶ pullback (f ≫ s) s := pullback.lift (𝟙 _) g ((Category.id_comp _).trans hfg)
      have hl : l₁ = l₂ := (hk l₁ (by simp [l₁])).trans (hk l₂ (by simp [l₂])).symm
      simpa [l₁, l₂] using congrArg (fun l ↦ l ≫ pullback.snd (f ≫ s) s) hl
    · obtain ⟨k, hk, _⟩ := sections h
      refine ⟨k ≫ pullback.snd h s, ?_⟩
      change (k ≫ pullback.snd h s) ≫ s = h
      rw [Category.assoc, ← pullback.condition, ← Category.assoc, hk, Category.id_comp]
  · rintro ⟨hR, _⟩
    choose f hf using fun p : EB.FullSubcategory ↦
      (p.property _ hR).2 r.obj.hom
    refine ⟨IsInitial.ofUniqueHom (fun p ↦ ObjectProperty.homMk (Over.homMk (f p) (hf p))) ?_⟩
    intro p g
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    exact (p.property _ hR).1 ((Over.w g.hom).trans (hf p).symm)

end LPAC.Problem01Upper
