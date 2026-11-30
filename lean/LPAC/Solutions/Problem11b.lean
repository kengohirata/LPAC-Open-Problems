import Mathlib.CategoryTheory.Presentable.Dense
import Mathlib.CategoryTheory.Functor.KanExtension.DenseIff
import Mathlib.CategoryTheory.Functor.KanExtension.DenseAtYoneda
import Mathlib.CategoryTheory.Presentable.Limits
import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Presentable.CardinalPure
import Mathlib.CategoryTheory.Presentable.Uniformization
import Mathlib.CategoryTheory.Presentable.Directed
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Yoneda
import Mathlib.CategoryTheory.Elements
import Mathlib.SetTheory.Cardinal.Arithmetic
import LPAC.Defs.LargeCardinals
import LPAC.Defs.InfinitaryLogic

open CategoryTheory CategoryTheory.Limits Cardinal

namespace LPAC.Problem11b

universe uC

/-!
# Problem XI(b)

The pure factorization follows Adámek–Rosický, Proposition 2.33, as formalized in
`Problem11a.lean`. The filter-extension argument follows Sections XI.2–XI.4
of `latex/chapters/11.tex`.
-/

open Cardinal.SharplyLT Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT

/-- Iterate a successor enlargement, using sharpness to close the unions at limit stages. -/
private lemma exists_closed_subset.{w} {lam γ : Cardinal.{w}}
    [hLam : Fact lam.IsRegular] [Fact γ.IsRegular] (hSharp : lam.SharplyLT γ)
    {I : Type w} [PartialOrder I] [IsCardinalFiltered I lam]
    (K₀ : Subtype (IsCardinalFilteredAndHasCardinalLT lam γ I))
    (next : Subtype (IsCardinalFilteredAndHasCardinalLT lam γ I) →
      Subtype (IsCardinalFilteredAndHasCardinalLT lam γ I))
    (hNext : ∀ S, S ≤ next S) :
    ∃ K, K₀ ≤ K ∧ ∀ i ∈ K.val, ∃ S, i ∈ S.val ∧ next S ≤ K := by
  classical
  let J := lam.ord.ToType
  have : Nonempty J := Cardinal.nonempty_ord_toType hLam.out.ne_zero
  let : OrderBot J := WellFoundedLT.toOrderBot J
  have : NoMaxOrder J := Cardinal.noMaxOrder hLam.out.aleph0_le
  have hJ : HasCardinalLT J γ := by
    simpa [J, hasCardinalLT_iff_cardinal_mk_lt] using hSharp.lt
  let close (S : Set I) (hS : HasCardinalLT S γ) :
      Subtype (IsCardinalFilteredAndHasCardinalLT lam γ I) :=
    ⟨(hSharp.exists_isCardinalFiltered_set S hS).choose,
      (hSharp.exists_isCardinalFiltered_set S hS).choose_spec.2⟩
  have le_close (S : Set I) (hS : HasCardinalLT S γ) : S ⊆ (close S hS).val :=
    (hSharp.exists_isCardinalFiltered_set S hS).choose_spec.1
  let atLimit (j : J) (_ : Order.IsSuccLimit j)
      (prev : ∀ k : J, k < j → Subtype (IsCardinalFilteredAndHasCardinalLT lam γ I)) :=
    close (⋃ k : Set.Iio j, (prev k k.prop).val)
      (hasCardinalLT_iUnion _ (hJ.of_injective _ Subtype.val_injective)
        (fun k ↦ (prev k k.prop).prop.2))
  let stage (j : J) : Subtype (IsCardinalFilteredAndHasCardinalLT lam γ I) :=
    SuccOrder.limitRecOn j (fun _ _ ↦ K₀) (fun _ _ S ↦ next S) atLimit
  have hZero : stage ⊥ = K₀ := SuccOrder.limitRecOn_isMin _ _ _ isMin_bot
  have hSucc (j : J) : stage (Order.succ j) = next (stage j) :=
    SuccOrder.limitRecOn_succ _ _ _ j
  have hLimit (j : J) (hj : Order.IsSuccLimit j) :
      stage j = atLimit j hj (fun k _ ↦ stage k) :=
    SuccOrder.limitRecOn_of_isSuccLimit _ _ _ hj
  have hStage : Monotone stage := by
    intro j k
    induction k using SuccOrder.limitRecOn with
    | isMin k hk =>
      intro hjk
      rw [hk.eq_of_le hjk]
    | succ k hk ih =>
      intro hjk
      rcases eq_or_lt_of_le hjk with rfl | hjk
      · rfl
      · rw [hSucc]
        exact (ih (Order.le_of_lt_succ hjk)).trans (hNext _)
    | isSuccLimit k hk _ =>
      intro hjk
      rcases eq_or_lt_of_le hjk with rfl | hjk
      · rfl
      · change (stage j).val ⊆ (stage k).val
        rw [hLimit k hk]
        exact (Set.subset_iUnion (fun l : Set.Iio k ↦ (stage l.val).val) ⟨j, hjk⟩).trans
          (le_close _ (hasCardinalLT_iUnion _ (hJ.of_injective _ Subtype.val_injective)
            (fun l : Set.Iio k ↦ (stage l.val).prop.2)))
  let U : Set I := ⋃ j, (stage j).val
  have hU : IsCardinalFiltered U lam := by
    refine isCardinalFiltered_preorder _ _ (fun T f hT ↦ ?_)
    rw [← hasCardinalLT_iff_cardinal_mk_lt] at hT
    have (t : T) : ∃ j : J, (f t).val ∈ (stage j).val := Set.mem_iUnion.mp (f t).prop
    choose a ha using this
    let j := IsCardinalFiltered.max a hT
    let f' (t : T) : (stage j).val :=
      ⟨(f t).val, hStage (leOfHom (IsCardinalFiltered.toMax a hT t)) (ha t)⟩
    have : IsCardinalFiltered (stage j).val lam := (stage j).prop.1
    exact ⟨⟨(IsCardinalFiltered.max f' hT).val,
      Set.mem_iUnion.mpr ⟨j, (IsCardinalFiltered.max f' hT).prop⟩⟩,
      fun t ↦ leOfHom (IsCardinalFiltered.toMax f' hT t)⟩
  refine ⟨⟨U, hU, hasCardinalLT_iUnion _ hJ (fun j ↦ (stage j).prop.2)⟩, ?_, ?_⟩
  · exact hZero ▸ Set.subset_iUnion (fun j ↦ (stage j).val) (⊥ : J)
  · intro i hi
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hi
    exact ⟨stage j, hj, hSucc j ▸ Set.subset_iUnion (fun j ↦ (stage j).val) (Order.succ j)⟩

private lemma exists_pure_factorization.{w, v, u}
    (C : Type u) [Category.{v} C] (lam : Cardinal.{w}) [hLam : Fact lam.IsRegular]
    [IsCardinalAccessibleCategory.{w} C lam] (A : C) :
    ∃ (γ : Cardinal.{w}) (_ : Fact γ.IsRegular),
      lam.SharplyLT γ ∧ IsCardinalPresentable A γ ∧ IsCardinalAccessibleCategory C γ ∧
      ∀ {B : C} (e : A ⟶ B),
        ∃ (M : C) (_ : IsCardinalPresentable M γ) (u : A ⟶ M) (m : M ⟶ B),
          IsCardinalPure lam m ∧ u ≫ m = e := by
  classical
  let : IsAccessibleCategory.{w} C := ⟨⟨lam, hLam, inferInstance⟩⟩
  have : IsPresentable.{w} A := inferInstance
  obtain ⟨μ, _, _⟩ := Functor.IsAccessible.exists_cardinal (coyoneda.obj (Opposite.op A))
  obtain ⟨ιG, G, hG⟩ := ObjectProperty.EssentiallySmall.exists_eq_isoClosure_ofObj.{w}
    (isCardinalPresentable C lam)
  have representative (X : C) (hX : IsCardinalPresentable X lam) :
      ∃ j, Nonempty (X ≅ G j) := by
    obtain ⟨_, ⟨j⟩, e⟩ := hG.le X hX
    exact ⟨j, e⟩
  have (j : ιG) : IsCardinalPresentable (G j) lam :=
    hG.ge _ (ObjectProperty.le_isoClosure _ _ ⟨j⟩)
  let homCard (p : ιG × ιG) := #(Shrink.{w} (G p.1 ⟶ G p.2))
  obtain ⟨bound, hBound⟩ := Cardinal.exists_le_of_small homCard
  let θ := Order.succ (max lam (max μ (max (#ιG) bound)))
  have hLamBound : lam ≤ max lam (max μ (max (#ιG) bound)) := le_max_left _ _
  have : Fact θ.IsRegular := ⟨Cardinal.isRegular_succ (hLam.out.aleph0_le.trans hLamBound)⟩
  obtain ⟨γ, hγ, hSharp, hθ⟩ := Cardinal.SharplyLT.exists_of_pair lam θ
  have hBase : max lam (max μ (max (#ιG) bound)) < γ :=
    (Order.le_succ _).trans_lt hθ.lt
  have : IsCardinalPresentable A γ :=
    isCardinalPresentable_of_le A ((le_max_left μ _).trans ((le_max_right lam _).trans hBase.le))
  have hι : HasCardinalLT ιG γ := by
    rw [hasCardinalLT_iff_cardinal_mk_lt]
    exact ((le_max_left (#ιG) bound).trans
      ((le_max_right μ _).trans (le_max_right lam _))).trans_lt hBase
  have hHom (i j : ιG) : HasCardinalLT (G i ⟶ G j) γ := by
    rw [hasCardinalLT_iff_of_equiv (equivShrink.{w} _), hasCardinalLT_iff_cardinal_mk_lt]
    exact ((hBound (i, j)).trans ((le_max_right (#ιG) bound).trans
      ((le_max_right μ _).trans (le_max_right lam _)))).trans_lt hBase
  refine ⟨γ, hγ, hSharp, inferInstance, hSharp.isCardinalAccessibleCategory C, ?_⟩
  intro B e
  obtain ⟨I, _, _, ⟨p⟩⟩ :
      ∃ (I : Type w) (_ : PartialOrder I) (_ : IsCardinalFiltered I lam),
        Nonempty ((isCardinalPresentable C lam).ColimitOfShape I B) := by
    obtain ⟨J, _, _, ⟨q⟩⟩ :=
      (isCardinalFilteredGenerator_isCardinalPresentable C lam).exists_colimitsOfShape B
    obtain ⟨I, _, _, F, _⟩ := IsCardinalFiltered.exists_cardinal_directed J lam
    exact ⟨I, inferInstance, inferInstance, ⟨q.reindex F⟩⟩
  let Stages := Subtype (IsCardinalFilteredAndHasCardinalLT lam γ I)
  have : IsCardinalFiltered Stages γ :=
    isCardinalFiltered_subtype hSharp.exists_isCardinalFiltered_set
  obtain ⟨K₀, u₀, hu₀⟩ :
      ∃ (K₀ : Stages) (u₀ : A ⟶ colimit lam γ p K₀),
        u₀ ≫ colimit.π lam γ p K₀ = e :=
    IsCardinalPresentable.exists_hom_of_isColimit γ (isColimit lam γ p) e
  have hHomStage (j : ιG) (i : I) : HasCardinalLT (G j ⟶ p.diag.obj i) γ := by
    obtain ⟨k, ⟨iso⟩⟩ := representative _ (p.prop_diag_obj i)
    exact (hasCardinalLT_iff_of_equiv iso.homToEquiv γ).2 (hHom j k)
  -- A solvable square is already solvable at some later object of the diagram.
  have solve (i : I) (j₁ j₂ : ιG) (t : G j₁ ⟶ G j₂) (l : G j₁ ⟶ p.diag.obj i)
      (r : G j₂ ⟶ B) (hr : t ≫ r = l ≫ p.ι.app i) :
      ∃ (k : I) (a : i ≤ k) (ρ : G j₂ ⟶ p.diag.obj k),
        t ≫ ρ = l ≫ p.diag.map (homOfLE a) := by
    obtain ⟨i', r', rfl⟩ := IsCardinalPresentable.exists_hom_of_isColimit lam p.isColimit r
    obtain ⟨k, a, b, hk⟩ := IsCardinalPresentable.exists_eq_of_isColimit lam p.isColimit
      l (t ≫ r') (by simpa only [Category.assoc] using hr.symm)
    refine ⟨k, leOfHom a, r' ≫ p.diag.map b, ?_⟩
    rw [← Category.assoc, ← Subsingleton.elim a (homOfLE (leOfHom a))]
    exact hk.symm
  -- Choose one later index for each solvable square based in a given stage.
  have enlarge (S : Stages) : ∃ T : Stages, S ≤ T ∧
      ∀ (i : S.val) (j₁ j₂ : ιG) (t : G j₁ ⟶ G j₂) (l : G j₁ ⟶ p.diag.obj i.val)
        (r : G j₂ ⟶ B), t ≫ r = l ≫ p.ι.app i.val →
        ∃ (k : T.val) (a : i.val ≤ k.val) (ρ : G j₂ ⟶ p.diag.obj k.val),
          t ≫ ρ = l ≫ p.diag.map (homOfLE a) := by
    let Square := Σ (i : S.val) (j₁ j₂ : ιG),
      (G j₁ ⟶ G j₂) × (G j₁ ⟶ p.diag.obj i.val)
    let Solvable := {s : Square // ∃ r : G s.2.2.1 ⟶ B,
      s.2.2.2.1 ≫ r = s.2.2.2.2 ≫ p.ι.app s.1.val}
    have hSquare : HasCardinalLT Square γ :=
      hasCardinalLT_sigma _ _ S.prop.2 (fun i ↦
        hasCardinalLT_sigma _ _ hι (fun j₁ ↦
          hasCardinalLT_sigma _ _ hι (fun j₂ ↦
            hasCardinalLT_prod hγ.out.aleph0_le (hHom j₁ j₂) (hHomStage j₁ i.val))))
    have hSolve (s : Solvable) := solve s.val.1.val s.val.2.1 s.val.2.2.1
      s.val.2.2.2.1 s.val.2.2.2.2 s.prop.choose s.prop.choose_spec
    choose k a ρ hk using hSolve
    have hSolvable : HasCardinalLT Solvable γ := hSquare.of_injective
      (fun (s : Solvable) ↦ s.val) Subtype.val_injective
    have hRange : HasCardinalLT (Set.range k) γ :=
      hSolvable.of_surjective _ Set.rangeFactorization_surjective
    obtain ⟨T, hST, hT, hSize⟩ := hSharp.exists_isCardinalFiltered_set
      (S.val ∪ Set.range k) (hasCardinalLT_union hγ.out.aleph0_le S.prop.2 hRange)
    refine ⟨⟨T, hT, hSize⟩, Set.subset_union_left.trans hST, ?_⟩
    intro i j₁ j₂ t l r hr
    let s : Solvable := ⟨⟨i, j₁, j₂, t, l⟩, r, hr⟩
    exact ⟨⟨k s, hST (Or.inr (Set.mem_range_self s))⟩, a s, ρ s, hk s⟩
  choose next hNext hLift using enlarge
  obtain ⟨K, hK₀, hK⟩ := exists_closed_subset hSharp K₀ next hNext
  let M := colimit lam γ p K
  let m := colimit.π lam γ p K
  have hM : IsCardinalPresentable M γ := by
    have (i : K.val) : IsCardinalPresentable ((K.val.mono_coe.functor ⋙ p.diag).obj i) γ :=
      (isCardinalPresentable_monotone C hSharp.le) _ (p.prop_diag_obj i.val)
    exact isCardinalPresentable_of_isColimit _ (colimit.isColimit _) _
      ((hasCardinalLT_arrow_iff_of_isThin _ _ hγ.out.aleph0_le).2 K.prop.2)
  refine ⟨M, hM, u₀ ≫ colimit.map lam γ p hK₀, m, ⟨?_⟩, ?_⟩
  · intro X Y t l r hX hY sq
    obtain ⟨j₁, ⟨x⟩⟩ := representative X hX
    obtain ⟨j₂, ⟨y⟩⟩ := representative Y hY
    have : IsCardinalFiltered K.val lam := K.prop.1
    obtain ⟨i, l', hl'⟩ := IsCardinalPresentable.exists_hom_of_isColimit lam
      (colimit.isColimit (K.val.mono_coe.functor ⋙ p.diag)) (x.inv ≫ l)
    obtain ⟨S, hi, hSK⟩ := hK i.val i.prop
    have hl : l' ≫ colimit.ι lam γ p K i.val i.prop = x.inv ≫ l := hl'
    have hr : (x.inv ≫ t ≫ y.hom) ≫ y.inv ≫ r = l' ≫ p.ι.app i.val := by
      calc
        _ = x.inv ≫ l ≫ m := by simp [sq.w]
        _ = _ := by rw [← Category.assoc, ← hl, Category.assoc, colimit.ι_π]
    obtain ⟨k, a, ρ, hρ⟩ :=
      hLift S ⟨i.val, hi⟩ j₁ j₂ (x.inv ≫ t ≫ y.hom) l' (y.inv ≫ r) hr
    let k' : K.val := ⟨k.val, hSK k.prop⟩
    let ιk := colimit.ι lam γ p K k'.val k'.prop
    have hw : p.diag.map (homOfLE a) ≫ ιk = colimit.ι lam γ p K i.val i.prop := by
      let f : i ⟶ k' := homOfLE a
      have hf := Limits.colimit.w (K.val.mono_coe.functor ⋙ p.diag) f
      change p.diag.map ((K.val.mono_coe.functor).map f) ≫ ιk = _
      rw [Subsingleton.elim ((K.val.mono_coe.functor).map f) (homOfLE a)]
      exact hf
    refine ⟨y.hom ≫ ρ ≫ ιk, ?_⟩
    rw [← cancel_epi x.inv]
    calc
      _ = ((x.inv ≫ t ≫ y.hom) ≫ ρ) ≫ ιk := by simp only [Category.assoc]
      _ = l' ≫ colimit.ι lam γ p K i.val i.prop := by rw [hρ, Category.assoc, hw]
      _ = _ := hl
  · change (u₀ ≫ colimit.map lam γ p hK₀) ≫ colimit.π lam γ p K = e
    rw [Category.assoc, colimit.map_π lam γ p hK₀]
    exact hu₀

theorem problem11b_pure_iff.{w, v, u}
    (C : Type u) [Category.{v} C] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory.{w} C κ] :
    (∀ A : C, ∃ (ι : Type w) (B : ι → C) (q : ∀ i, A ⟶ B i),
      (∀ i, Epi (q i)) ∧
      ∀ {Y : C} (e : A ⟶ Y), Epi e →
        ∃ (i : ι) (iso : B i ≅ Y), q i ≫ iso.hom = e) ↔
    (∀ A : C, ∃ (ι : Type w) (B : ι → C) (q : ∀ i, A ⟶ B i),
      (∀ i, Epi (q i) ∧ IsCardinalPure κ (q i)) ∧
      ∀ {Y : C} (e : A ⟶ Y), Epi e → IsCardinalPure κ e →
        ∃ (i : ι) (iso : B i ≅ Y), q i ≫ iso.hom = e) := by
  classical
  constructor
  · intro h A
    obtain ⟨I, B, q, hq, covers⟩ := h A
    refine ⟨{i : I // IsCardinalPure κ (q i)}, fun i ↦ B i.val, fun i ↦ q i.val,
      fun i ↦ ⟨hq _, i.prop⟩, ?_⟩
    intro Y e he hp
    obtain ⟨i, iso, hi⟩ := covers e he
    have : IsCardinalPure κ (q i ≫ iso.hom) := hi ▸ hp
    exact ⟨⟨i, IsCardinalPure.of_postcomp κ (q i) iso.hom⟩, iso, hi⟩
  · intro h A
    obtain ⟨γ, _, _, _, _, factor⟩ := exists_pure_factorization C κ A
    obtain ⟨D, R, hR⟩ := ObjectProperty.EssentiallySmall.exists_eq_isoClosure_ofObj.{w}
      (isCardinalPresentable C γ)
    choose J B q hq covers using fun j : D ↦ h (R j)
    let I := Σ j : D, Shrink.{w} (A ⟶ R j) × J j
    let target (i : I) := B i.1 i.2.2
    let map (i : I) : A ⟶ target i := (equivShrink.{w} _).symm i.2.1 ≫ q i.1 i.2.2
    refine ⟨{i : I // Epi (map i)}, fun i ↦ target i.val, fun i ↦ map i.val,
      fun i ↦ i.prop, ?_⟩
    intro Y e he
    obtain ⟨M, hM, a, m, hm, fac⟩ := factor e
    obtain ⟨_, ⟨j⟩, ⟨iso⟩⟩ := hR.le M hM
    let p := iso.inv ≫ m
    have : Epi m := epi_of_epi_fac fac
    have hp : Epi p := inferInstanceAs (Epi (iso.inv ≫ m))
    have hpure : IsCardinalPure κ p := inferInstanceAs (IsCardinalPure κ (iso.inv ≫ m))
    obtain ⟨k, e', hk⟩ := covers j p hp hpure
    let i : I := ⟨j, equivShrink.{w} _ (a ≫ iso.hom), k⟩
    have hi : map i ≫ e'.hom = e := by
      dsimp [map, i]
      rw [Equiv.symm_apply_apply, Category.assoc, hk]
      simpa [p] using fac
    have hi' : map i = e ≫ e'.inv := by rw [← hi, Category.assoc]; simp
    exact ⟨⟨i, hi'.symm ▸ (inferInstance : Epi (e ≫ e'.inv))⟩, e', hi⟩

open Opposite LPAC.Defs CategoryTheory.Presheaf

section Presentation

variable {C : Type uC} [Category.{0} C] (κ : Cardinal.{0}) [Fact κ.IsRegular]
  [IsCardinalAccessibleCategory.{0} C κ]

private abbrev Generators := SmallModel.{0} (isCardinalPresentable C κ).FullSubcategory

private noncomputable abbrev generator : Generators (C := C) κ ⥤ C :=
  (equivSmallModel (isCardinalPresentable C κ).FullSubcategory).inverse ⋙
    (isCardinalPresentable C κ).ι

private instance (d : Generators (C := C) κ) :
    IsCardinalPresentable ((generator κ).obj d) κ :=
  ((equivSmallModel (isCardinalPresentable C κ).FullSubcategory).inverse.obj d).property

private instance : (generator (C := C) κ).IsDense :=
  (Functor.IsDense.comp_left_iff_of_isEquivalence _ _).2 inferInstance

private lemma restricted_preserves {J : Type} [SmallCategory J] [IsCardinalFiltered J κ] :
    PreservesColimitsOfShape J (restrictedYoneda (generator (C := C) κ)) :=
  preservesColimitsOfShape_of_evaluation _ J fun d ↦
    preservesColimitsOfShape_of_isCardinalPresentable_of_essentiallySmall
      ((generator κ).obj d.unop) κ J

private def elementsRestrictedEquivalence {D : Type} [SmallCategory D]
    (G : D ⥤ C) (X : C) :
    ((restrictedYoneda G).obj X).Elementsᵒᵖ ≌ CostructuredArrow G X where
  functor :=
    { obj x := CostructuredArrow.mk x.unop.val
      map f := CostructuredArrow.homMk f.unop.hom.unop f.unop.map_val }
  inverse :=
    { obj x := op (Functor.elementsMk _ (op x.left) x.hom)
      map f := (Functor.Elements.homMk f.left.op (CostructuredArrow.w f)).op }
  unitIso := Iso.refl _
  counitIso := NatIso.ofComponents
    (fun x ↦ CostructuredArrow.isoMk (Iso.refl _) (by simp))

private instance restricted_elements_filtered (X : C) :
    IsCardinalFiltered (((restrictedYoneda (generator κ)).obj X).Elementsᵒᵖ) κ := by
  let e := (equivSmallModel (isCardinalPresentable C κ).FullSubcategory).inverse
  let F := CostructuredArrow.pre e (isCardinalPresentable C κ).ι X
  have hF := IsCardinalFiltered.of_equivalence κ F.asEquivalence.symm
  exact IsCardinalFiltered.of_equivalence κ (elementsRestrictedEquivalence (generator κ) X).symm

private noncomputable def representablesIso {D : Type} [SmallCategory D] (G : D ⥤ C)
    [G.Full] [G.Faithful] : yoneda ≅ G ⋙ restrictedYoneda G :=
  NatIso.ofComponents (fun d ↦ NatIso.ofComponents
    (fun e ↦ ((Functor.FullyFaithful.ofFullyFaithful G).homEquiv (X := e.unop) (Y := d)).toIso)
    (by intro a b f; ext g; exact G.map_comp f.unop g))
    (by intro a b f; ext e g; exact G.map_comp g f)

private lemma restricted_image (P : (Generators (C := C) κ)ᵒᵖ ⥤ Type)
    [IsCardinalFiltered P.Elementsᵒᵖ κ] :
    ∃ X : C, Nonempty ((restrictedYoneda (generator κ)).obj X ≅ P) := by
  let G := generator (C := C) κ
  let N := restrictedYoneda G
  let π := (Functor.Elements.π P).leftOp
  have : PreservesColimitsOfShape P.Elementsᵒᵖ N := restricted_preserves κ
  let c : Cocone (π ⋙ yoneda) :=
    { pt := P
      ι :=
        { app j := yonedaEquiv.symm j.unop.val
          naturality i j f := by
            apply yonedaEquiv.injective
            change yonedaEquiv (yoneda.map f.unop.hom.unop ≫ yonedaEquiv.symm j.unop.val) =
              yonedaEquiv (yonedaEquiv.symm i.unop.val)
            rw [← yonedaEquiv_naturality, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            exact f.unop.map_val } }
  have hc : IsColimit c := by
    exact (IsColimit.whiskerEquivalenceEquiv (Functor.Elements.costructuredArrowYonedaEquivalence P))
      (yoneda.denseAt P)
  have := HasCardinalFilteredColimits.hasColimitsOfShape C κ P.Elementsᵒᵖ
  let h := isColimitOfPreserves N (colimit.isColimit (π ⋙ G))
  let e : π ⋙ yoneda ≅ (π ⋙ G) ⋙ N :=
    Functor.isoWhiskerLeft π (representablesIso G) ≪≫ (Functor.associator π G N).symm
  exact ⟨_, ⟨h.coconePointUniqueUpToIso ((IsColimit.precomposeHomEquiv e.symm c).symm hc)⟩⟩

private lemma restricted_image_iff (P : (Generators (C := C) κ)ᵒᵖ ⥤ Type) :
    IsCardinalFiltered P.Elementsᵒᵖ κ ↔
      ∃ X : C, Nonempty ((restrictedYoneda (generator κ)).obj X ≅ P) := by
  constructor
  · intro h
    exact restricted_image κ P
  · rintro ⟨X, ⟨e⟩⟩
    let E : ((restrictedYoneda (generator κ)).obj X).Elements ≌ P.Elements :=
      Cat.equivOfIso (Functor.elementsFunctor.mapIso e)
    exact IsCardinalFiltered.of_equivalence κ E.op

end Presentation

section Ultraproduct

variable {I : Type} {U : Ultrafilter I}

/-- A section on a large domain. Empty fibers require no default values. -/
private structure SectionOn (U : Ultrafilter I) (X : I → Type) where
  dom : Set I
  large : dom ∈ U
  val : ∀ i ∈ dom, X i

private def SectionOn.agree {X : I → Type} (x y : SectionOn U X) : Set I :=
  {i | ∃ (hx : i ∈ x.dom) (hy : i ∈ y.dom), x.val i hx = y.val i hy}

private instance sectionSetoid (X : I → Type) : Setoid (SectionOn U X) where
  r x y := x.agree y ∈ U
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro x
      exact Filter.mem_of_superset x.large fun i hi ↦ ⟨hi, hi, rfl⟩
    · intro x y h
      exact Filter.mem_of_superset h fun i ⟨hx, hy, hxy⟩ ↦ ⟨hy, hx, hxy.symm⟩
    · intro x y z h₁ h₂
      exact Filter.mem_of_superset (Filter.inter_mem h₁ h₂)
        fun i ⟨⟨hx, _, hxy⟩, ⟨_, hz, hyz⟩⟩ ↦ ⟨hx, hz, hxy.trans hyz⟩

private abbrev Reduced (U : Ultrafilter I) (X : I → Type) :=
  Quotient (sectionSetoid (U := U) X)

private abbrev ShortSets (τ : Cardinal.{0}) (J : Type) := {s : Set J // #s < τ}

private def coneFilter (τ : Cardinal.{0}) (J : Type) (hτ : ℵ₀ ≤ τ) :
    Filter (ShortSets τ J) where
  sets := {A | ∃ s : ShortSets τ J, ∀ t : ShortSets τ J, s.val ⊆ t.val → t ∈ A}
  univ_sets := ⟨⟨∅, by simpa using aleph0_pos.trans_le hτ⟩, fun _ _ ↦ Set.mem_univ _⟩
  sets_of_superset := fun ⟨s, hs⟩ hab ↦ ⟨s, fun t ht ↦ hab (hs t ht)⟩
  inter_sets := by
    rintro A B ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨⟨s.val ∪ t.val, (mk_union_le _ _).trans_lt (add_lt_of_lt hτ s.prop t.prop)⟩, ?_⟩
    intro u hu
    exact ⟨hs u (Set.subset_union_left.trans hu), ht u (Set.subset_union_right.trans hu)⟩

private lemma coneFilter_neBot (τ : Cardinal.{0}) (J : Type) (hτ : ℵ₀ ≤ τ) :
    (coneFilter τ J hτ).NeBot := by
  apply Filter.neBot_iff.2
  intro h
  obtain ⟨s, hs⟩ := Filter.empty_mem_iff_bot.mpr h
  exact hs s Set.Subset.rfl

private lemma coneFilter_complete (τ : Cardinal.{0}) (J : Type) (hτ : τ.IsRegular) :
    IsCompleteFilter τ (coneFilter τ J hτ.aleph0_le) := by
  intro K hK A hA
  change ∀ k, ∃ s : ShortSets τ J, ∀ t : ShortSets τ J, s.val ⊆ t.val → t ∈ A k at hA
  choose s hs using hA
  refine ⟨⟨⋃ k, (s k).val, mk_iUnion_le_sum_mk.trans_lt
    (sum_lt_of_isRegular hτ hK fun k ↦ (s k).prop)⟩, ?_⟩
  intro t ht
  exact Set.mem_iInter.mpr fun k ↦ hs k t ((Set.subset_iUnion (fun k ↦ (s k).val) k).trans ht)

private lemma exists_fine (θ τ : Cardinal.{0}) (hτ : τ.IsRegular)
    (extend : ∀ (I : Type) (F : Filter I), F.NeBot → IsCompleteFilter τ F →
      ∃ U : Ultrafilter I, (U : Filter I) ≤ F ∧ IsCardinalComplete θ U)
    (J : Type) :
    ∃ U : Ultrafilter (ShortSets τ J), IsCardinalComplete θ U ∧
      ∀ j : J, {s | j ∈ s.val} ∈ U := by
  obtain ⟨U, hUF, hU⟩ := extend _ _ (coneFilter_neBot τ J hτ.aleph0_le)
    (coneFilter_complete τ J hτ)
  exact ⟨U, hU, fun j ↦ hUF ⟨⟨{j}, by simpa using one_lt_aleph0.trans_le hτ.aleph0_le⟩,
    fun _ h ↦ h (Set.mem_singleton j)⟩⟩

private lemma large_all {θ : Cardinal.{0}} (hU : IsCardinalComplete θ U)
    {J : Type} (hJ : #J < θ) (p : J → I → Prop) (h : ∀ j, {i | p j i} ∈ U) :
    {i | ∀ j, p j i} ∈ U := by
  simpa only [Set.ofPred_forall] using hU J hJ (fun j ↦ {i | p j i}) h

private lemma large_exists {θ : Cardinal.{0}} (hU : IsCardinalComplete θ U)
    {J : Type} (hJ : #J < θ) (p : J → I → Prop) :
    {i | ∃ j, p j i} ∈ U ↔ ∃ j, {i | p j i} ∈ U := by
  constructor
  · intro h
    by_contra! hn
    have hc := large_all hU hJ (fun j i ↦ ¬ p j i)
      (fun j ↦ Ultrafilter.compl_mem_iff_notMem.mpr (hn j))
    obtain ⟨i, ⟨j, hj⟩, hi⟩ := U.nonempty_of_mem (Filter.inter_mem h hc)
    exact hi j hj
  · rintro ⟨j, hj⟩
    exact Filter.mem_of_superset hj fun i hi ↦ ⟨j, hi⟩

section InfinitaryCompactness

variable {Sig : MultiSignature.{0}} {θ : Cardinal.{0}}
  (hU : IsCardinalComplete θ U) (M : I → MultiStruc Sig)

private def SectionOn.assemble {J : Type} {X : J → I → Type} {Y : I → Type}
    (hJ : #J < θ) (x : ∀ j, SectionOn U (X j)) (f : ∀ i, (∀ j, X j i) → Y i) :
    SectionOn U Y :=
  ⟨{i | ∀ j, i ∈ (x j).dom}, large_all hU hJ _ (fun j ↦ (x j).large),
    fun i hi ↦ f i (fun j ↦ (x j).val i (hi j))⟩

private def SectionOn.holds {J : Type} {X : J → I → Type}
    (x : ∀ j, SectionOn U (X j)) (p : ∀ i, (∀ j, X j i) → Prop) : Set I :=
  {i | ∃ hi : ∀ j, i ∈ (x j).dom, p i (fun j ↦ (x j).val i (hi j))}

private noncomputable def ultraproduct (hop : ∀ op, #(Sig.opArity op) < θ) : MultiStruc Sig where
  carrier s := Reduced U (fun i ↦ (M i).carrier s)
  interpOp f x := ⟦SectionOn.assemble hU (hop f) (fun j ↦ (x j).out)
    (fun i ↦ (M i).interpOp f)⟧
  interpRel r x := SectionOn.holds (fun j ↦ (x j).out) (fun i ↦ (M i).interpRel r) ∈ U

private lemma section_agree_of_eq {X : I → Type} {x y : SectionOn U X}
    (h : (⟦x⟧ : Reduced U X) = ⟦y⟧) : x.agree y ∈ U :=
  Quotient.exact h

variable (hop : ∀ op, #(Sig.opArity op) < θ)

private def quotientAssignment {Γ : SortedCtx Sig} {S : Set I} (hS : S ∈ U)
    (ρ : ∀ i ∈ S, Assignment Γ (M i)) : Assignment Γ (ultraproduct hU M hop) :=
  fun v ↦ ⟦⟨S, hS, fun i hi ↦ ρ i hi v⟩⟧

private lemma eval_quotientAssignment {Γ : SortedCtx Sig} {S : Set I} (hS : S ∈ U)
    (ρ : ∀ i ∈ S, Assignment Γ (M i)) {s : Sig.SortIdx} (t : MultiTerm Sig Γ s) :
    t.eval (quotientAssignment hU M hop hS ρ) =
      ⟦⟨S, hS, fun i hi ↦ t.eval (ρ i hi)⟩⟧ := by
  induction t with
  | var v => rfl
  | app f ts ih =>
    let sec (j : Sig.opArity f) : SectionOn U (fun i ↦ (M i).carrier (Sig.opArgSort f j)) :=
      ((ts j).eval (quotientAssignment hU M hop hS ρ)).out
    let compare (j : Sig.opArity f) : SectionOn U (fun i ↦ (M i).carrier (Sig.opArgSort f j)) :=
      ⟨S, hS, fun i hi ↦ (ts j).eval (ρ i hi)⟩
    have hj (j : Sig.opArity f) : (sec j).agree (compare j) ∈ U :=
      section_agree_of_eq ((Quotient.out_eq _).trans (ih j))
    apply Quotient.sound
    change (SectionOn.assemble hU (hop f) sec (fun i ↦ (M i).interpOp f)).agree _ ∈ U
    refine Filter.mem_of_superset (Filter.inter_mem hS (large_all hU (hop f) _ hj)) ?_
    intro i hi
    have hdom (j : Sig.opArity f) : i ∈ (sec j).dom := (hi.2 j).choose
    have hval (j : Sig.opArity f) : (sec j).val i (hdom j) = (ts j).eval (ρ i hi.1) :=
      (hi.2 j).choose_spec.choose_spec
    refine ⟨hdom, hi.1, ?_⟩
    exact congrArg ((M i).interpOp f) (funext hval)

set_option backward.isDefEq.respectTransparency false in
/-- Łoś's theorem on a common large domain for the assignment. -/
private lemma realize_quotientAssignment
    (hrel : ∀ r, #(Sig.relArity r) < θ) {Γ : SortedCtx Sig} (φ : InfFormula Sig θ Γ)
    {S : Set I} (hS : S ∈ U) (ρ : ∀ i ∈ S, Assignment Γ (M i)) :
    φ.Realize (quotientAssignment hU M hop hS ρ) ↔
      {i | ∃ hi : i ∈ S, φ.Realize (ρ i hi)} ∈ U := by
  induction φ generalizing S with
  | eq t₁ t₂ =>
    simp only [InfFormula.Realize, eval_quotientAssignment]
    constructor
    · intro h
      exact Filter.mem_of_superset (section_agree_of_eq h) fun i ⟨hi, _, he⟩ ↦ ⟨hi, he⟩
    · intro h
      exact Quotient.sound (Filter.mem_of_superset h fun i ⟨hi, he⟩ ↦ ⟨hi, hi, he⟩)
  | rel r ts =>
    let sec (j : Sig.relArity r) : SectionOn U (fun i ↦ (M i).carrier (Sig.relArgSort r j)) :=
      ((ts j).eval (quotientAssignment hU M hop hS ρ)).out
    let cmp (j : Sig.relArity r) : SectionOn U (fun i ↦ (M i).carrier (Sig.relArgSort r j)) :=
      ⟨S, hS, fun i hi ↦ (ts j).eval (ρ i hi)⟩
    have hj (j : Sig.relArity r) : (sec j).agree (cmp j) ∈ U :=
      section_agree_of_eq ((Quotient.out_eq _).trans (eval_quotientAssignment hU M hop hS ρ (ts j)))
    have hdom := large_all hU (hrel r) _ hj
    change SectionOn.holds sec (fun i ↦ (M i).interpRel r) ∈ U ↔
      {i | ∃ hi : i ∈ S, (M i).interpRel r (fun j ↦ (ts j).eval (ρ i hi))} ∈ U
    constructor
    · intro h
      refine Filter.mem_of_superset (Filter.inter_mem hS (Filter.inter_mem hdom h)) ?_
      rintro i ⟨hi, he, hargs, hr⟩
      have hval (j : Sig.relArity r) : (sec j).val i (hargs j) = (ts j).eval (ρ i hi) :=
        (he j).choose_spec.choose_spec
      exact ⟨hi, funext hval ▸ hr⟩
    · intro h
      refine Filter.mem_of_superset (Filter.inter_mem hdom h) ?_
      rintro i ⟨he, hi, hr⟩
      have hargs (j : Sig.relArity r) : i ∈ (sec j).dom := (he j).choose
      have hval (j : Sig.relArity r) : (sec j).val i (hargs j) = (ts j).eval (ρ i hi) :=
        (he j).choose_spec.choose_spec
      exact ⟨hargs, (funext hval).symm ▸ hr⟩
  | not ψ ih =>
    simp only [InfFormula.Realize, ih]
    rw [← Ultrafilter.compl_mem_iff_notMem]
    constructor
    · intro h
      exact Filter.mem_of_superset (Filter.inter_mem hS h) fun i ⟨hi, hn⟩ ↦
        ⟨hi, fun hp ↦ hn ⟨hi, hp⟩⟩
    · intro h
      exact Filter.mem_of_superset h fun i ⟨_, hn⟩ ⟨_, hp⟩ ↦ hn hp
  | or hJ φ ih =>
    simp only [InfFormula.Realize]
    constructor
    · rintro ⟨j, hj⟩
      exact Filter.mem_of_superset ((ih j hS ρ).mp hj) fun i ⟨hi, hp⟩ ↦ ⟨hi, j, hp⟩
    · intro h
      have he : {i | ∃ j, ∃ hi : i ∈ S, (φ j).Realize (ρ i hi)} ∈ U :=
        Filter.mem_of_superset h fun i ⟨hi, j, hp⟩ ↦ ⟨j, hi, hp⟩
      obtain ⟨j, hj⟩ := (large_exists hU hJ _).mp he
      exact ⟨j, (ih j hS ρ).mpr hj⟩
  | @exists' Γ W hW ws ψ ih =>
    constructor
    · rintro ⟨vals, hvals⟩
      let sec (w : _) : SectionOn U (fun i ↦ (M i).carrier (ws w)) := (vals w).out
      let T := S ∩ {i | ∀ w, i ∈ (sec w).dom}
      have hT : T ∈ U := Filter.inter_mem hS (large_all hU hW _ fun w ↦ (sec w).large)
      let ρ' (i : I) (hi : i ∈ T) : Assignment (Γ.extend W ws) (M i) :=
        fun v ↦ match v with
          | .inl a => ρ i hi.1 a
          | .inr w => (sec w).val i (hi.2 w)
      have hρ : quotientAssignment hU M hop hT ρ' =
          (fun v ↦ match v with
            | .inl a => quotientAssignment hU M hop hS ρ a
            | .inr w => vals w) := by
        funext v
        cases v with
        | inl a =>
          apply Quotient.sound
          exact Filter.mem_of_superset hT fun i hi ↦ ⟨hi, hi.1, rfl⟩
        | inr w =>
          exact (Quotient.sound (Filter.mem_of_superset hT
            fun i hi ↦ ⟨hi, hi.2 w, rfl⟩) :
            quotientAssignment hU M hop hT ρ' (.inr w) = ⟦sec w⟧).trans (Quotient.out_eq _)
      have hv : ψ.Realize (quotientAssignment hU M hop hT ρ') :=
        (congrArg (fun a ↦ ψ.Realize a) hρ).mpr hvals
      refine Filter.mem_of_superset ((ih hT ρ').mp hv) fun i ⟨hi, h⟩ ↦ ?_
      exact ⟨hi.1, fun w ↦ (sec w).val i (hi.2 w), h⟩
    · intro h
      classical
      let T := {i | ∃ hi : i ∈ S, (InfFormula.exists' hW ws ψ).Realize (ρ i hi)}
      have hT : T ∈ U := h
      have hex (i : I) (hi : i ∈ T) := hi
      change ∀ i, i ∈ T → ∃ hi : i ∈ S, ∃ vs : ∀ w, (M i).carrier (ws w),
        ψ.Realize (fun v ↦ match v with | .inl a => ρ i hi a | .inr w => vs w) at hex
      choose hsub vs hs using hex
      let ρ' (i : I) (hi : i ∈ T) : Assignment (Γ.extend W ws) (M i) :=
        fun v ↦ match v with
          | .inl a => ρ i (hsub i hi) a
          | .inr w => vs i hi w
      let vals (w : _) : (ultraproduct hU M hop).carrier (ws w) :=
        ⟦⟨T, hT, fun i hi ↦ vs i hi w⟩⟧
      have hρ : quotientAssignment hU M hop hT ρ' =
          (fun v ↦ match v with
            | .inl a => quotientAssignment hU M hop hS ρ a
            | .inr w => vals w) := by
        funext v
        cases v with
        | inl a =>
          apply Quotient.sound
          exact Filter.mem_of_superset hT fun i hi ↦ ⟨hi, hsub i hi, rfl⟩
        | inr w => rfl
      refine ⟨vals, ?_⟩
      exact (congrArg (fun a ↦ ψ.Realize a) hρ).mp
        ((ih hT ρ').mpr (Filter.mem_of_superset hT fun i hi ↦ ⟨hi, hs i hi⟩))

private lemma models_ultraproduct (hrel : ∀ r, #(Sig.relArity r) < θ)
    (φ : InfSentence Sig θ) :
    φ.Models (ultraproduct hU M hop) ↔ {i | φ.Models (M i)} ∈ U := by
  let ρ : ∀ i ∈ (Set.univ : Set I), Assignment (SortedCtx.empty Sig) (M i) :=
    fun _ _ v ↦ PEmpty.elim v
  have hρ : quotientAssignment hU M hop Filter.univ_mem ρ = fun v ↦ PEmpty.elim v := by
    funext v
    exact PEmpty.elim v
  have h := realize_quotientAssignment hU M hop hrel φ Filter.univ_mem ρ
  rw [hρ] at h
  change φ.Realize (A := ultraproduct hU M hop) (fun v ↦ PEmpty.elim v) ↔
    {i | φ.Realize (A := M i) (fun v ↦ PEmpty.elim v)} ∈ U
  exact h.trans ⟨fun hm ↦ Filter.mem_of_superset hm fun _ ⟨_, hv⟩ ↦ hv,
    fun hm ↦ Filter.mem_of_superset hm fun _ hv ↦ ⟨Set.mem_univ _, hv⟩⟩

end InfinitaryCompactness

private lemma compact_indexed {Sig : MultiSignature.{0}} {θ τ : Cardinal.{0}} (hτ : τ.IsRegular)
    (extend : ∀ (I : Type) (F : Filter I), F.NeBot → IsCompleteFilter τ F →
      ∃ U : Ultrafilter I, (U : Filter I) ≤ F ∧ IsCardinalComplete θ U)
    (hop : ∀ op, #(Sig.opArity op) < θ) (hrel : ∀ r, #(Sig.relArity r) < θ)
    {J : Type} (φ : J → InfSentence Sig θ)
    (h : ∀ H : ShortSets τ J, ∃ M : MultiStruc Sig, ∀ j ∈ H.val, (φ j).Models M) :
    ∃ M : MultiStruc Sig, ∀ j, (φ j).Models M := by
  choose M hM using h
  obtain ⟨U, hU, hfine⟩ := exists_fine θ τ hτ extend J
  exact ⟨ultraproduct hU M hop, fun j ↦ (models_ultraproduct hU M hop hrel (φ j)).mpr
    (Filter.mem_of_superset (hfine j) fun H hH ↦ hM H j hH)⟩

end Ultraproduct

/-- The legs of a cocone over fewer than `κ` objects admit codes in a fixed small type. -/
private abbrev ConeCodes (D : Type) [SmallCategory D] (κ : Cardinal.{0}) :=
  D × Set (κ.out × Arrow D)

private lemma smallCoconeLegs {D J : Type} [SmallCategory D] {κ θ : Cardinal.{0}}
    (hJ : HasCardinalLT J κ) (hθ : #(ConeCodes D κ) < θ) (d : J → D) :
    #(Σ e : D, ∀ j, d j ⟶ e) < θ := by
  rw [hasCardinalLT_iff_cardinal_mk_lt] at hJ
  obtain ⟨inj⟩ := (Cardinal.le_def J κ.out).mp (show #J ≤ #κ.out by simpa using hJ.le)
  let code (x : Σ e : D, ∀ j, d j ⟶ e) : ConeCodes D κ :=
    ⟨x.1, Set.range (fun j ↦ (inj j, Arrow.mk (x.2 j)))⟩
  refine (Cardinal.mk_le_of_injective (f := code) ?_).trans_lt hθ
  rintro ⟨e, u⟩ ⟨e', v⟩ he
  have h : e = e' := congrArg Prod.fst he
  subst e'
  congr 1
  funext j
  have hj : (inj j, Arrow.mk (u j)) ∈ (code ⟨e, u⟩).2 := ⟨j, rfl⟩
  rw [he] at hj
  obtain ⟨k, hk⟩ := hj
  have hkj := inj.injective (congrArg Prod.fst hk)
  subst k
  change (inj j, Arrow.mk (v j)) = (inj j, Arrow.mk (u j)) at hk
  have heq : Arrow.mk (v j) = Arrow.mk (u j) :=
    congrArg (fun p : κ.out × Arrow D ↦ p.2) hk
  exact (Arrow.mk_injective _ _ heq).symm

section PresheafTheory

set_option allowUnsafeReducibility true in
attribute [local reducible] presheafSignature SortedCtx.extend SortedCtx.empty Assignment

variable {D : Type} [SmallCategory D] {κ θ : Cardinal.{0}} [Fact κ.IsRegular]

private def allFormula {Sig : MultiSignature.{0}} {Γ : SortedCtx Sig} {L : Type}
    (hL : #L < θ) (s : L → Sig.SortIdx) (φ : InfFormula Sig θ (Γ.extend L s)) :
    InfFormula Sig θ Γ :=
  .not (.exists' hL s (.not φ))

private def andFormula {Sig : MultiSignature.{0}} {Γ : SortedCtx Sig} {L : Type}
    (hL : #L < θ) (φ : L → InfFormula Sig θ Γ) : InfFormula Sig θ Γ :=
  .not (.or hL (fun j ↦ .not (φ j)))

private def impFormula {Sig : MultiSignature.{0}} {Γ : SortedCtx Sig}
    (h : #Bool < θ) (φ ψ : InfFormula Sig θ Γ) : InfFormula Sig θ Γ :=
  .or h (fun b ↦ if b then .not φ else ψ)

@[simp] private lemma realize_all {Sig : MultiSignature.{0}} {Γ : SortedCtx Sig} {L : Type}
    {M : MultiStruc Sig} (ρ : Assignment Γ M) (hL : #L < θ)
    (s : L → Sig.SortIdx) (φ : InfFormula Sig θ (Γ.extend L s)) :
    (allFormula hL s φ).Realize ρ ↔
      ∀ x : ∀ l, M.carrier (s l), φ.Realize
        (fun v ↦ match v with | .inl a => ρ a | .inr l => x l) := by
  classical
  simp [allFormula, InfFormula.Realize]
  rfl

@[simp] private lemma realize_and {Sig : MultiSignature.{0}} {Γ : SortedCtx Sig} {L : Type}
    {M : MultiStruc Sig} (ρ : Assignment Γ M) (hL : #L < θ) (φ : L → InfFormula Sig θ Γ) :
    (andFormula hL φ).Realize ρ ↔ ∀ l, (φ l).Realize ρ := by
  classical
  simp [andFormula, InfFormula.Realize]

@[simp] private lemma realize_imp {Sig : MultiSignature.{0}} {Γ : SortedCtx Sig}
    {M : MultiStruc Sig} (ρ : Assignment Γ M) (h : #Bool < θ) (φ ψ : InfFormula Sig θ Γ) :
    (impFormula h φ ψ).Realize ρ ↔ (φ.Realize ρ → ψ.Realize ρ) := by
  classical
  simp [impFormula, InfFormula.Realize, Bool.exists_bool]
  tauto

private def restrictionTerm {Γ : SortedCtx (presheafSignature D)} {d e : D}
    (f : d ⟶ e) (t : MultiTerm (presheafSignature D) Γ e) :
    MultiTerm (presheafSignature D) Γ d :=
  @MultiTerm.app (presheafSignature D) Γ ⟨d, e, f⟩ (fun _ ↦ t)

private def restrictValue (M : MultiStruc (presheafSignature D)) {d e : D}
    (f : d ⟶ e) (x : M.carrier e) : M.carrier d :=
  M.interpOp ⟨d, e, f⟩ (fun _ ↦ x)

@[simp] private lemma eval_restriction {Γ : SortedCtx (presheafSignature D)}
    {M : MultiStruc (presheafSignature D)} (ρ : Assignment Γ M) {d e : D}
    (f : d ⟶ e) (t : MultiTerm (presheafSignature D) Γ e) :
    (restrictionTerm f t).eval ρ = restrictValue M f (t.eval ρ) := rfl

private inductive PresheafAxiom (D : Type) [SmallCategory D] (κ : Cardinal.{0}) : Type
  | identity (d : D)
  | composition (a b c : D) (f : a ⟶ b) (g : b ⟶ c)
  | upper (L : ShortSets κ κ.out) (d : L.val → D)
  | coequal (L : ShortSets κ κ.out) (a b : D) (f : L.val → (a ⟶ b))

private abbrev CoequalChoices {L : Type} {a b : D} (f : L → (a ⟶ b)) :=
  Σ e : D, {g : b ⟶ e // ∀ l l', f l ≫ g = f l' ≫ g}

private lemma smallCoequalChoices {L : Type} {a b : D} (f : L → (a ⟶ b))
    (hθ : #(Arrow D) < θ) : #(CoequalChoices f) < θ := by
  let code : CoequalChoices f → Arrow D := fun x ↦ Arrow.mk x.2.val
  refine (Cardinal.mk_le_of_injective (f := code) ?_).trans_lt hθ
  rintro ⟨e, g, hg⟩ ⟨e', g', hg'⟩ he
  have he' : e = e' := congrArg Arrow.right he
  subst e'
  have hg'': g = g' := Arrow.mk_injective _ _ he
  subst g'
  rfl

private lemma small_arity (hκθ : κ ≤ θ) (L : Type) [Finite L] : #L < θ := by
  have h := hasCardinalLT_of_finite L κ (Fact.out : κ.IsRegular).aleph0_le
  rw [hasCardinalLT_iff_cardinal_mk_lt] at h
  exact h.trans_le hκθ

private def newVar {Sig : MultiSignature.{0}} (Γ : SortedCtx Sig) {W : Type}
    (s : W → Sig.SortIdx) (w : W) : MultiTerm Sig (Γ.extend W s) (s w) :=
  @MultiTerm.var Sig (Γ.extend W s) (Sum.inr w)

private def oldVar {Sig : MultiSignature.{0}} {Γ : SortedCtx Sig} {W : Type}
    (s : W → Sig.SortIdx) (v : Γ.Var) : MultiTerm Sig (Γ.extend W s) (Γ.sortOf v) :=
  @MultiTerm.var Sig (Γ.extend W s) (Sum.inl v)

private def pairSort (a b : D) : Bool → D
  | true => a
  | false => b

set_option backward.isDefEq.respectTransparency false in
private def presentationSentence (hκθ : κ ≤ θ) (hθ : #(ConeCodes D κ) < θ)
    (hArrow : #(Arrow D) < θ) : PresheafAxiom D κ → InfSentence (presheafSignature D) θ
  | .identity d =>
      let Γ := SortedCtx.empty (presheafSignature D)
      let s : Unit → D := fun _ ↦ d
      let x := newVar Γ s ()
      allFormula (small_arity hκθ Unit) s (.eq (restrictionTerm (𝟙 d) x) x)
  | .composition a b c f g =>
      let Γ := SortedCtx.empty (presheafSignature D)
      let s : Unit → D := fun _ ↦ c
      let x := newVar Γ s ()
      allFormula (small_arity hκθ Unit) s
        (.eq (restrictionTerm (f ≫ g) x) (restrictionTerm f (restrictionTerm g x)))
  | .upper L d =>
      let Γ := SortedCtx.empty (presheafSignature D)
      allFormula (L.prop.trans_le hκθ) d <|
        .or (smallCoconeLegs (by rw [hasCardinalLT_iff_cardinal_mk_lt]; exact L.prop) hθ d)
          (fun z ↦
            let s : Unit → D := fun _ ↦ z.1
            .exists' (small_arity hκθ Unit) s <|
              andFormula (L.prop.trans_le hκθ) fun l ↦
                .eq (restrictionTerm (z.2 l) (newVar (Γ.extend L.val d) s ()))
                  (oldVar (Γ := Γ.extend L.val d) s (Sum.inr l)))
  | .coequal L a b f =>
      let Γ := SortedCtx.empty (presheafSignature D)
      let s := pairSort a b
      allFormula (small_arity hκθ Bool) s <|
        impFormula (small_arity hκθ Bool)
          (andFormula (L.prop.trans_le hκθ) fun l ↦
            .eq (restrictionTerm (f l) (newVar Γ s false)) (newVar Γ s true))
          (.or (smallCoequalChoices f hArrow) fun z ↦
            let t : Unit → D := fun _ ↦ z.1
            .exists' (small_arity hκθ Unit) t <|
              .eq (restrictionTerm z.2.val (newVar (Γ.extend Bool s) t ()))
                (oldVar (Γ := Γ.extend Bool s) t (Sum.inr false)))

private abbrev ModelsPresentation (hκθ : κ ≤ θ) (hθ : #(ConeCodes D κ) < θ)
    (hArrow : #(Arrow D) < θ) (M : MultiStruc (presheafSignature D)) : Prop :=
  ∀ a, (presentationSentence hκθ hθ hArrow a).Models M

private lemma expand_bool_assignment {M : MultiStruc (presheafSignature D)} {a b : D}
    (P : (∀ i : Bool, M.carrier (pairSort a b i)) → Prop) :
    (∀ x, P x) ↔ ∀ y : M.carrier a, ∀ z : M.carrier b,
      P (fun i ↦ match i with | true => y | false => z) := by
  constructor
  · intro h y z
    exact h _
  · intro h x
    have he : (fun i ↦ match i with | true => x true | false => x false) = x := by
      funext i
      cases i <;> rfl
    exact he ▸ h (x true) (x false)

private lemma models_identity (hκθ : κ ≤ θ) (hθ : #(ConeCodes D κ) < θ)
    (hArrow : #(Arrow D) < θ) (M : MultiStruc (presheafSignature D)) (d : D) :
    (presentationSentence hκθ hθ hArrow (.identity d)).Models M ↔
      ∀ x : M.carrier d, restrictValue M (𝟙 d) x = x := by
  simp only [presentationSentence, InfSentence.Models]
  refine (realize_all _ _ _ _).trans ?_
  simp only [InfFormula.Realize,
    newVar, MultiTerm.eval]
  exact ⟨fun h x ↦ h (fun _ ↦ x), fun h x ↦ h (x ())⟩

private lemma models_composition (hκθ : κ ≤ θ) (hθ : #(ConeCodes D κ) < θ)
    (hArrow : #(Arrow D) < θ) (M : MultiStruc (presheafSignature D)) {a b c : D}
    (f : a ⟶ b) (g : b ⟶ c) :
    (presentationSentence hκθ hθ hArrow (.composition a b c f g)).Models M ↔
      ∀ x : M.carrier c, restrictValue M (f ≫ g) x = restrictValue M f (restrictValue M g x) := by
  simp only [presentationSentence, InfSentence.Models]
  refine (realize_all _ _ _ _).trans ?_
  simp only [InfFormula.Realize,
    eval_restriction, newVar]
  exact ⟨fun h x ↦ h (fun _ ↦ x), fun h x ↦ h (x ())⟩

private lemma models_upper (hκθ : κ ≤ θ) (hθ : #(ConeCodes D κ) < θ)
    (hArrow : #(Arrow D) < θ) (M : MultiStruc (presheafSignature D))
    (L : ShortSets κ κ.out) (d : L.val → D) :
    (presentationSentence hκθ hθ hArrow (.upper L d)).Models M ↔
      ∀ x : ∀ l, M.carrier (d l), ∃ (z : Σ e : D, ∀ l, d l ⟶ e) (y : M.carrier z.1),
        ∀ l, restrictValue M (z.2 l) y = x l := by
  simp only [presentationSentence, InfSentence.Models]
  refine (realize_all _ _ _ _).trans ?_
  simp only [InfFormula.Realize,
    realize_and, newVar, oldVar, MultiTerm.eval]
  exact ⟨fun h x ↦ by
    obtain ⟨z, y, hy⟩ := h x
    exact ⟨z, y (), hy⟩,
    fun h x ↦ by
      obtain ⟨z, y, hy⟩ := h x
      exact ⟨z, fun _ ↦ y, hy⟩⟩

private lemma models_coequal (hκθ : κ ≤ θ) (hθ : #(ConeCodes D κ) < θ)
    (hArrow : #(Arrow D) < θ) (M : MultiStruc (presheafSignature D))
    (L : ShortSets κ κ.out) {a b : D} (f : L.val → (a ⟶ b)) :
    (presentationSentence hκθ hθ hArrow (.coequal L a b f)).Models M ↔
      ∀ (x : M.carrier a) (y : M.carrier b), (∀ l, restrictValue M (f l) y = x) →
        ∃ (z : CoequalChoices f) (w : M.carrier z.1), restrictValue M z.2.val w = y := by
  simp only [presentationSentence, InfSentence.Models]
  refine (realize_all _ _ _ _).trans ((expand_bool_assignment _).trans ?_)
  simp only [realize_imp, realize_and, InfFormula.Realize, newVar, oldVar, MultiTerm.eval]
  exact ⟨fun h x y hxy ↦ by
    obtain ⟨z, w, hw⟩ := h x y hxy
    exact ⟨z, w (), hw⟩,
    fun h x y hxy ↦ by
      obtain ⟨z, w, hw⟩ := h x y hxy
      exact ⟨z, fun _ ↦ w, hw⟩⟩

omit [Fact κ.IsRegular] in
private lemma smallShape {J : Type} (h : HasCardinalLT J κ) :
    ∃ L : ShortSets κ κ.out, Nonempty (J ≃ L.val) := by
  rw [hasCardinalLT_iff_cardinal_mk_lt] at h
  obtain ⟨inj⟩ := (Cardinal.le_def J κ.out).mp (by simpa using h.le)
  let e := Equiv.ofInjective inj inj.injective
  exact ⟨⟨Set.range inj, (Cardinal.mk_congr e).symm.trans_lt h⟩, ⟨e⟩⟩

private lemma presheaf_models (hκθ : κ ≤ θ) (hθ : #(ConeCodes D κ) < θ)
    (hArrow : #(Arrow D) < θ) (P : Dᵒᵖ ⥤ Type) [IsCardinalFiltered P.Elementsᵒᵖ κ] :
    ModelsPresentation hκθ hθ hArrow (presheafToStruc P) := by
  intro a
  cases a with
  | identity d =>
    apply (models_identity hκθ hθ hArrow _ d).mpr
    intro x
    change P.map (𝟙 (op d)) x = x
    have h := congrArg (fun (m : P.obj (op d) ⟶ P.obj (op d)) ↦ m x) (P.map_id (op d))
    exact h
  | composition a b c f g =>
    apply (models_composition hκθ hθ hArrow _ f g).mpr
    intro x
    change P.map (g.op ≫ f.op) x = P.map f.op (P.map g.op x)
    exact congrArg (fun (m : P.obj (op c) ⟶ P.obj (op a)) ↦ m x) (P.map_comp g.op f.op)
  | upper L d =>
    apply (models_upper hκθ hθ hArrow _ L d).mpr
    intro x
    let j (l : L.val) := op (Functor.elementsMk P (op (d l)) (x l))
    have hL : HasCardinalLT (↥L.val) κ := by
      rw [hasCardinalLT_iff_cardinal_mk_lt]
      exact L.prop
    let k := IsCardinalFiltered.max j hL
    let m := IsCardinalFiltered.toMax j hL
    exact ⟨⟨k.unop.obj.unop, fun l ↦ (m l).unop.hom.unop⟩, k.unop.val, fun l ↦ (m l).unop.map_val⟩
  | coequal L a b f =>
    apply (models_coequal hκθ hθ hArrow _ L f).mpr
    intro x y h
    let m (l : L.val) :
        op (Functor.elementsMk P (op a) x) ⟶ op (Functor.elementsMk P (op b) y) :=
      (Functor.Elements.homMk (f l).op (h l)).op
    have hL : HasCardinalLT (↥L.val) κ := by
      rw [hasCardinalLT_iff_cardinal_mk_lt]
      exact L.prop
    let k := IsCardinalFiltered.coeq m hL
    let q := IsCardinalFiltered.coeqHom m hL
    have he l l' : f l ≫ q.unop.hom.unop = f l' ≫ q.unop.hom.unop :=
      congrArg (fun z ↦ z.unop.hom.unop)
        ((IsCardinalFiltered.coeq_condition m hL l).trans
          (IsCardinalFiltered.coeq_condition m hL l').symm)
    exact ⟨⟨k.unop.obj.unop, q.unop.hom.unop, he⟩, k.unop.val, q.unop.map_val⟩

private def presentationPresheaf (hκθ : κ ≤ θ) (hθ : #(ConeCodes D κ) < θ)
    (hArrow : #(Arrow D) < θ) (M : MultiStruc (presheafSignature D))
    (hM : ModelsPresentation hκθ hθ hArrow M) : Dᵒᵖ ⥤ Type where
  obj d := M.carrier d.unop
  map f := ↾(restrictValue M f.unop)
  map_id d := by
    ext x
    exact (models_identity hκθ hθ hArrow M d.unop).mp (hM (.identity d.unop)) x
  map_comp f g := by
    ext x
    exact (models_composition hκθ hθ hArrow M g.unop f.unop).mp
      (hM (.composition _ _ _ g.unop f.unop)) x

set_option backward.isDefEq.respectTransparency false in
private lemma presentation_filtered (hκθ : κ ≤ θ) (hθ : #(ConeCodes D κ) < θ)
    (hArrow : #(Arrow D) < θ) (M : MultiStruc (presheafSignature D))
    (hM : ModelsPresentation hκθ hθ hArrow M) :
    IsCardinalFiltered (presentationPresheaf hκθ hθ hArrow M hM).Elementsᵒᵖ κ := by
  let P := presentationPresheaf hκθ hθ hArrow M hM
  rw [isCardinalFiltered_iff']
  constructor
  · intro J j hJ
    obtain ⟨L, ⟨e⟩⟩ := smallShape hJ
    let d (l : L.val) := (j (e.symm l)).unop.obj.unop
    let x (l : L.val) : M.carrier (d l) := (j (e.symm l)).unop.val
    obtain ⟨z, y, hy⟩ := (models_upper hκθ hθ hArrow M L d).mp (hM (.upper L d)) x
    refine ⟨op (Functor.elementsMk P (op z.1) y), fun i ↦ ?_⟩
    have hm (l : L.val) : j (e.symm l) ⟶ op (Functor.elementsMk P (op z.1) y) :=
       (Functor.Elements.homMk (F := P) (x := Functor.elementsMk P (op z.1) y)
        (y := (j (e.symm l)).unop) (z.2 l).op (hy l)).op
    simpa using Nonempty.intro (hm (e i))
  · intro J j k f hJ hj
    obtain ⟨L, ⟨e⟩⟩ := smallShape hJ
    let g (l : L.val) := (f (e.symm l)).unop.hom.unop
    obtain ⟨z, y, hy⟩ := (models_coequal hκθ hθ hArrow M L g).mp (hM (.coequal L _ _ g))
      j.unop.val k.unop.val fun l ↦ (f (e.symm l)).unop.map_val
    let q : k ⟶ op (Functor.elementsMk P (op z.1) y) :=
      (Functor.Elements.homMk (F := P) (x := Functor.elementsMk P (op z.1) y)
        (y := k.unop) z.2.val.op hy).op
    let i := hj.some
    refine ⟨_, q, f i ≫ q, fun n ↦ ?_⟩
    apply Quiver.Hom.unop_inj
    ext
    have h := z.2.prop (e n) (e i)
    simpa [g, q] using h

private lemma presentation_reconstruct (hκθ : κ ≤ θ) (hθ : #(ConeCodes D κ) < θ)
    (hArrow : #(Arrow D) < θ) (M : MultiStruc (presheafSignature D))
    (hM : ModelsPresentation hκθ hθ hArrow M) :
    presheafToStruc (presentationPresheaf hκθ hθ hArrow M hM) = M := by
  cases M with
  | mk carrier op rel =>
    unfold presheafToStruc
    dsimp [presentationPresheaf]
    congr 1
    funext r
    exact PEmpty.elim r

/-- The models of the presentation theory are exactly the filtered presheaves.
The empty family in the upper-bound axioms requires a nonempty category of elements. -/
private lemma models_presentation_iff (hκθ : κ ≤ θ) (hθ : #(ConeCodes D κ) < θ)
    (hArrow : #(Arrow D) < θ) (M : MultiStruc (presheafSignature D)) :
    (∀ φ ∈ Set.range (presentationSentence hκθ hθ hArrow), φ.Models M) ↔
      ∃ P : Dᵒᵖ ⥤ Type, IsCardinalFiltered P.Elementsᵒᵖ κ ∧ presheafToStruc P = M := by
  constructor
  · intro h
    have hM : ModelsPresentation hκθ hθ hArrow M := fun a ↦ h _ (Set.mem_range_self a)
    exact ⟨presentationPresheaf hκθ hθ hArrow M hM,
      presentation_filtered hκθ hθ hArrow M hM, presentation_reconstruct hκθ hθ hArrow M hM⟩
  · rintro ⟨P, hP, rfl⟩ _ ⟨a, rfl⟩
    exact presheaf_models hκθ hθ hArrow P a

section NamedPresheaves

variable (K : D → Type)

private def namedSignature : MultiSignature.{0} where
  SortIdx := D
  Op := (presheafSignature D).Op ⊕ (Σ d : D, K d)
  opArity := Sum.elim (fun _ ↦ PUnit) (fun _ ↦ PEmpty)
  opArgSort
    | .inl f, _ => f.2.1
    | .inr _, j => PEmpty.elim j
  opResSort := Sum.elim (fun f ↦ f.1) (fun x ↦ x.1)
  Rel := PEmpty
  relArity := PEmpty.elim
  relArgSort r := PEmpty.elim r

private abbrev forgetNames (M : MultiStruc (namedSignature K)) : MultiStruc (presheafSignature D) where
  carrier := M.carrier
  interpOp f := M.interpOp (.inl f)
  interpRel r := PEmpty.elim r

private def addNames (M : MultiStruc (presheafSignature D)) (value : ∀ d, K d → M.carrier d) :
    MultiStruc (namedSignature K) where
  carrier := M.carrier
  interpOp
    | .inl f, x => M.interpOp f x
    | .inr ⟨d, k⟩, _ => value d k
  interpRel r := PEmpty.elim r

private abbrev namedCtx (Γ : SortedCtx (presheafSignature D)) : SortedCtx (namedSignature K) :=
  ⟨Γ.Var, Γ.sortOf⟩

set_option backward.isDefEq.respectTransparency false in
private def nameTerm {Γ : SortedCtx (presheafSignature D)} {s : (presheafSignature D).SortIdx} :
    MultiTerm (presheafSignature D) Γ s → MultiTerm (namedSignature K) (namedCtx K Γ) s
  | .var v => @MultiTerm.var (namedSignature K) (namedCtx K Γ) v
  | .app f ts => @MultiTerm.app (namedSignature K) (namedCtx K Γ) (.inl f) (fun j ↦ nameTerm (ts j))

set_option backward.isDefEq.respectTransparency false in
private def nameFormula {Γ : SortedCtx (presheafSignature D)} :
    InfFormula (presheafSignature D) θ Γ → InfFormula (namedSignature K) θ (namedCtx K Γ)
  | .eq t₁ t₂ => .eq (nameTerm K t₁) (nameTerm K t₂)
  | .rel r _ => PEmpty.elim r
  | .not φ => .not (nameFormula φ)
  | .or h φ => .or h (fun i ↦ nameFormula (φ i))
  | .exists' h s φ => .exists' h s (nameFormula φ)

private lemma eval_nameTerm {Γ : SortedCtx (presheafSignature D)} {s : (presheafSignature D).SortIdx}
    (t : MultiTerm (presheafSignature D) Γ s) (M : MultiStruc (namedSignature K))
    (ρ : Assignment (namedCtx K Γ) M) :
    (nameTerm K t).eval ρ = t.eval (A := forgetNames K M) ρ := by
  induction t with
  | var v => rfl
  | app f ts ih =>
    change M.interpOp (.inl f) (fun j ↦ (nameTerm K (ts j)).eval ρ) =
      M.interpOp (.inl f) (fun j ↦ (ts j).eval (A := forgetNames K M) ρ)
    exact congrArg (M.interpOp (.inl f)) (funext ih)

private lemma realize_nameFormula {Γ : SortedCtx (presheafSignature D)}
    (φ : InfFormula (presheafSignature D) θ Γ) (M : MultiStruc (namedSignature K))
    (ρ : Assignment (namedCtx K Γ) M) :
    (nameFormula K φ).Realize ρ ↔ φ.Realize (A := forgetNames K M) ρ := by
  induction φ with
  | eq t₁ t₂ => simp [nameFormula, InfFormula.Realize, eval_nameTerm]
  | rel r _ => exact PEmpty.elim r
  | not φ ih => exact not_congr (ih ρ)
  | or h φ ih => exact exists_congr (fun j ↦ ih j ρ)
  | @exists' Γ W h s φ ih =>
    simp only [nameFormula, InfFormula.Realize]
    let extend (vals : ∀ w, M.carrier (s w)) : Assignment (namedCtx K (Γ.extend W s)) M :=
      fun x ↦ match x with | .inl v => ρ v | .inr w => vals w
    apply exists_congr
    intro vals
    calc
      _ ↔ (nameFormula K φ).Realize (extend vals) := by
        apply iff_of_eq
        congr 1
        funext v
        cases v <;> rfl
      _ ↔ φ.Realize (A := forgetNames K M) (extend vals) := ih (extend vals)
      _ ↔ _ := by
        apply iff_of_eq
        congr 1
        funext v
        cases v <;> rfl

private lemma models_nameFormula (φ : InfSentence (presheafSignature D) θ)
    (M : MultiStruc (namedSignature K)) :
    InfSentence.Models M (nameFormula K φ) ↔ φ.Models (forgetNames K M) :=
  realize_nameFormula K φ M (fun v ↦ PEmpty.elim v)

private def constantTerm {Γ : SortedCtx (namedSignature K)} {d : D} (k : K d) :
    MultiTerm (namedSignature K) Γ d :=
  @MultiTerm.app (namedSignature K) Γ (.inr ⟨d, k⟩) (fun j ↦ PEmpty.elim j)

private def namedRestriction {Γ : SortedCtx (namedSignature K)} {d e : D}
    (f : d ⟶ e) (t : MultiTerm (namedSignature K) Γ e) :
    MultiTerm (namedSignature K) Γ d :=
  @MultiTerm.app (namedSignature K) Γ (.inl ⟨d, e, f⟩) (fun _ ↦ t)

private def constantValue (M : MultiStruc (namedSignature K)) {d : D} (k : K d) : M.carrier d :=
  M.interpOp (.inr ⟨d, k⟩) (fun j ↦ PEmpty.elim j)

@[simp] private lemma eval_constantTerm {Γ : SortedCtx (namedSignature K)}
    {M : MultiStruc (namedSignature K)} (ρ : Assignment Γ M) {d : D} (k : K d) :
    (constantTerm K k).eval ρ = constantValue K M k := by
  change M.interpOp (.inr ⟨d, k⟩) _ = M.interpOp (.inr ⟨d, k⟩) _
  congr 1
  funext j
  exact PEmpty.elim j

@[simp] private lemma eval_namedRestriction {Γ : SortedCtx (namedSignature K)}
    {M : MultiStruc (namedSignature K)} (ρ : Assignment Γ M) {d e : D} (f : d ⟶ e)
    (t : MultiTerm (namedSignature K) Γ e) :
    (namedRestriction K f t).eval ρ = restrictValue (forgetNames K M) f (t.eval ρ) := rfl

private lemma small_namedArity (hκθ : κ ≤ θ) (f : (namedSignature K).Op) :
    #((namedSignature K).opArity f) < θ := by
  cases f with
  | inl _ => exact small_arity hκθ PUnit
  | inr _ => exact small_arity hκθ PEmpty

end NamedPresheaves

end PresheafTheory

section SmallSyntax

attribute [local instance] Classical.propDecidable

private abbrev ContextCode (Sig : MultiSignature.{0}) (θ : Cardinal.{0}) :=
  List (Σ L : ShortSets θ θ.out, L.val → Sig.SortIdx)

private def decodeContext {Sig : MultiSignature.{0}} {θ : Cardinal.{0}} :
    ContextCode Sig θ → SortedCtx Sig
  | [] => SortedCtx.empty Sig
  | ⟨L, s⟩ :: tail => (decodeContext tail).extend L.val s

private inductive TermCode (Sig : MultiSignature.{0}) (Γ : SortedCtx Sig) :
    Sig.SortIdx → Type
  | var (v : Γ.Var) : TermCode Sig Γ (Γ.sortOf v)
  | app (f : Sig.Op) (xs : ∀ j, TermCode Sig Γ (Sig.opArgSort f j)) :
      TermCode Sig Γ (Sig.opResSort f)

private def TermCode.decode {Sig : MultiSignature.{0}} {Γ : SortedCtx Sig} {s : Sig.SortIdx} :
    TermCode Sig Γ s → MultiTerm Sig Γ s
  | .var v => .var v
  | .app f xs => .app f (fun j ↦ (xs j).decode)

private inductive FormulaCode (Sig : MultiSignature.{0}) (θ : Cardinal.{0}) :
    ContextCode Sig θ → Type
  | eq {Γ : ContextCode Sig θ} {s : Sig.SortIdx} (x y : TermCode Sig (decodeContext Γ) s) :
      FormulaCode Sig θ Γ
  | rel {Γ : ContextCode Sig θ} (r : Sig.Rel)
      (xs : ∀ j, TermCode Sig (decodeContext Γ) (Sig.relArgSort r j)) : FormulaCode Sig θ Γ
  | not {Γ : ContextCode Sig θ} (φ : FormulaCode Sig θ Γ) : FormulaCode Sig θ Γ
  | or {Γ : ContextCode Sig θ} (L : ShortSets θ θ.out) (φ : L.val → FormulaCode Sig θ Γ) :
      FormulaCode Sig θ Γ
  | exists' {Γ : ContextCode Sig θ} (L : ShortSets θ θ.out) (s : L.val → Sig.SortIdx)
      (φ : FormulaCode Sig θ (⟨L, s⟩ :: Γ)) : FormulaCode Sig θ Γ

private def FormulaCode.decode {Sig : MultiSignature.{0}} {θ : Cardinal.{0}}
    {Γ : ContextCode Sig θ} : FormulaCode Sig θ Γ → InfFormula Sig θ (decodeContext Γ)
  | .eq x y => .eq x.decode y.decode
  | .rel r xs => .rel r (fun j ↦ (xs j).decode)
  | .not φ => .not φ.decode
  | .or L φ => .or L.prop (fun l ↦ (φ l).decode)
  | .exists' L s φ => .exists' L.prop s φ.decode

private structure ContextMap {Sig : MultiSignature.{0}} (Γ Δ : SortedCtx Sig) where
  var : Γ.Var → Δ.Var
  sort_eq : ∀ v, Δ.sortOf (var v) = Γ.sortOf v

private def ContextMap.pull {Sig : MultiSignature.{0}} {Γ Δ : SortedCtx Sig}
    (m : ContextMap Γ Δ) {M : MultiStruc Sig} (ρ : Assignment Δ M) : Assignment Γ M :=
  fun v ↦ cast (congrArg M.carrier (m.sort_eq v)) (ρ (m.var v))

private lemma eval_cast_code {Sig : MultiSignature.{0}} {Γ : SortedCtx Sig}
    {a b : Sig.SortIdx} (h : a = b) (c : TermCode Sig Γ a)
    {M : MultiStruc Sig} (ρ : Assignment Γ M) :
    (h ▸ c).decode.eval ρ = cast (congrArg M.carrier h) (c.decode.eval ρ) := by
  cases h
  rfl

private lemma code_term {Sig : MultiSignature.{0}} {Γ Δ : SortedCtx Sig} {s : Sig.SortIdx}
    (t : MultiTerm Sig Γ s) (m : ContextMap Γ Δ) :
    ∃ c : TermCode Sig Δ s, ∀ (M : MultiStruc Sig) (ρ : Assignment Δ M),
      c.decode.eval ρ = t.eval (m.pull ρ) := by
  induction t with
  | var v =>
    refine ⟨m.sort_eq v ▸ TermCode.var (m.var v), ?_⟩
    intro M ρ
    change (m.sort_eq v ▸ TermCode.var (m.var v)).decode.eval ρ =
      cast (congrArg M.carrier (m.sort_eq v)) (ρ (m.var v))
    exact eval_cast_code (m.sort_eq v) (.var (m.var v)) ρ
  | app f ts ih =>
    choose c hc using ih
    exact ⟨.app f c, fun M ρ ↦ congrArg (M.interpOp f) (funext fun j ↦ hc j M ρ)⟩

private def liftAssignment {Sig : MultiSignature.{0}} {Γ : SortedCtx Sig}
    {M : MultiStruc Sig} {W : Type} {s : W → Sig.SortIdx}
    (ρ : Assignment Γ M) (x : ∀ w, M.carrier (s w)) : Assignment (Γ.extend W s) M :=
  fun v ↦ match v with | .inl u => ρ u | .inr w => x w

private def ContextMap.extend {Sig : MultiSignature.{0}} {Γ Δ : SortedCtx Sig}
    (m : ContextMap Γ Δ) {W L : Type} (e : W ≃ L) (s : W → Sig.SortIdx) :
    ContextMap (Γ.extend W s) (Δ.extend L (s ∘ e.symm)) where
  var := Sum.map m.var e
  sort_eq v := by
    cases v with
    | inl v => exact m.sort_eq v
    | inr w => exact congrArg s (e.symm_apply_apply w)

private lemma cast_apply {α : Type} {F : α → Type} (x : ∀ a, F a) {a b : α} (h : a = b) :
    cast (congrArg F h) (x a) = x b := by
  cases h
  rfl

private lemma pull_extended {Sig : MultiSignature.{0}} {Γ Δ : SortedCtx Sig} {M : MultiStruc Sig}
    (m : ContextMap Γ Δ) {W L : Type} (e : W ≃ L) (s : W → Sig.SortIdx)
    (ρ : Assignment Δ M) (x : ∀ w, M.carrier (s w)) :
    (m.extend e s).pull (liftAssignment (s := s ∘ e.symm) ρ (fun l ↦ x (e.symm l))) =
      liftAssignment (m.pull ρ) x := by
  funext v
  cases v with
  | inl v => rfl
  | inr w =>
    change cast (congrArg (M.carrier ∘ s) (e.symm_apply_apply w)) (x (e.symm (e w))) = x w
    exact cast_apply x (e.symm_apply_apply w)

set_option backward.isDefEq.respectTransparency false in
private lemma code_formula {Sig : MultiSignature.{0}} {θ : Cardinal.{0}}
    {Γ : SortedCtx Sig} (φ : InfFormula Sig θ Γ) {Δ : ContextCode Sig θ}
    (m : ContextMap Γ (decodeContext Δ)) :
    ∃ c : FormulaCode Sig θ Δ, ∀ (M : MultiStruc Sig) (ρ : Assignment (decodeContext Δ) M),
      c.decode.Realize ρ ↔ φ.Realize (m.pull ρ) := by
  induction φ generalizing Δ with
  | eq t₁ t₂ =>
    obtain ⟨c₁, h₁⟩ := code_term t₁ m
    obtain ⟨c₂, h₂⟩ := code_term t₂ m
    exact ⟨.eq c₁ c₂, fun M ρ ↦ by
      change c₁.decode.eval ρ = c₂.decode.eval ρ ↔ t₁.eval (m.pull ρ) = t₂.eval (m.pull ρ)
      rw [h₁, h₂]⟩
  | rel r ts =>
    choose c h using fun j ↦ code_term (ts j) m
    exact ⟨.rel r c, fun M ρ ↦ by
      change M.interpRel r (fun j ↦ (c j).decode.eval ρ) ↔
        M.interpRel r (fun j ↦ (ts j).eval (m.pull ρ))
      exact iff_of_eq (congrArg (M.interpRel r) (funext fun j ↦ h j M ρ))⟩
  | not φ ih =>
    obtain ⟨c, hc⟩ := ih m
    exact ⟨.not c, fun M ρ ↦ not_congr (hc M ρ)⟩
  | @or Γ J hJ φ ih =>
    have ht : HasCardinalLT J θ := by rw [hasCardinalLT_iff_cardinal_mk_lt]; exact hJ
    obtain ⟨L, ⟨e⟩⟩ := smallShape ht
    choose c hc using fun l : L.val ↦ ih (e.symm l) m
    refine ⟨.or L c, fun M ρ ↦ ?_⟩
    change (∃ l : L.val, (c l).decode.Realize ρ) ↔ ∃ j, (φ j).Realize (m.pull ρ)
    exact (exists_congr (fun l ↦ hc l M ρ)).trans     (e.symm.exists_congr_right (q := fun j ↦ (φ j).Realize (m.pull ρ)))
  | @exists' Γ W hW s φ ih =>
    have ht : HasCardinalLT W θ := by rw [hasCardinalLT_iff_cardinal_mk_lt]; exact hW
    obtain ⟨L, ⟨e⟩⟩ := smallShape ht
    let n := m.extend e s
    obtain ⟨c, hc⟩ := ih (Δ := ⟨L, s ∘ e.symm⟩ :: Δ) n
    refine ⟨.exists' L (s ∘ e.symm) c, fun M ρ ↦ ?_⟩
    let E := Equiv.piCongrLeft' (fun w ↦ M.carrier (s w)) e
    change (∃ y : ∀ l : L.val, M.carrier (s (e.symm l)),
      c.decode.Realize (liftAssignment (s := s ∘ e.symm) ρ y)) ↔
      ∃ x : ∀ w, M.carrier (s w), φ.Realize (liftAssignment (m.pull ρ) x)
    refine E.exists_congr_right.symm.trans (exists_congr fun x ↦ ?_)
    have h := hc M (liftAssignment (s := s ∘ e.symm) ρ (E x))
    have h' := pull_extended m e s ρ x
    exact h.trans (by
      change φ.Realize ((m.extend e s).pull (liftAssignment (s := s ∘ e.symm) ρ
        (fun l ↦ x (e.symm l)))) ↔ _
      rw [h'])

private lemma sentence_code {Sig : MultiSignature.{0}} {θ : Cardinal.{0}} (φ : InfSentence Sig θ) :
    ∃ c : FormulaCode Sig θ [], ∀ M : MultiStruc Sig, InfSentence.Models M c.decode ↔ φ.Models M := by
  let m : ContextMap (SortedCtx.empty Sig) (decodeContext ([] : ContextCode Sig θ)) :=
    ⟨fun v ↦ v, fun _ ↦ rfl⟩
  obtain ⟨c, hc⟩ := code_formula φ m
  refine ⟨c, fun M ↦ (hc M (fun v ↦ PEmpty.elim v)).trans ?_⟩
  have he : m.pull (M := M) (fun v ↦ PEmpty.elim v) = fun v ↦ PEmpty.elim v := by
    funext v
    exact PEmpty.elim v
  exact iff_of_eq (congrArg (fun ρ ↦ φ.Realize ρ) he)

/-- Compactness for arbitrary sets of raw sentences. Normalizing bound indices gives a small
index type even though the raw Lean syntax takes types as constructor arguments. -/
private lemma compact_theory {Sig : MultiSignature.{0}} {θ τ : Cardinal.{0}} (hτ : τ.IsRegular)
    (extend : ∀ (I : Type) (F : Filter I), F.NeBot → IsCompleteFilter τ F →
      ∃ U : Ultrafilter I, (U : Filter I) ≤ F ∧ IsCardinalComplete θ U)
    (hop : ∀ op, #(Sig.opArity op) < θ) (hrel : ∀ r, #(Sig.relArity r) < θ)
    (Γ : Set (InfSentence Sig θ))
    (h : ∀ H ⊆ Γ, HasCardinalLT H τ → ∃ M : MultiStruc Sig, ∀ φ ∈ H, φ.Models M) :
    ∃ M : MultiStruc Sig, ∀ φ ∈ Γ, φ.Models M := by
  choose c hc using fun φ : Γ ↦ sentence_code φ.val
  let J := Set.range c
  let φ (j : J) : InfSentence Sig θ := j.val.decode
  have hlocal (H : ShortSets τ (↥J)) :
      ∃ M : MultiStruc Sig, ∀ j ∈ H.val, (φ j).Models M := by
    let original (j : H.val) : Γ := j.val.prop.choose
    have horiginal (j : H.val) : c (original j) = j.val.val := j.val.prop.choose_spec
    let S := Set.range (fun j : H.val ↦ (original j).val)
    have hH : HasCardinalLT (↥H.val) τ := by
      rw [hasCardinalLT_iff_cardinal_mk_lt]
      exact H.prop
    have hS : HasCardinalLT (↥S) τ := hH.of_surjective _ Set.rangeFactorization_surjective
    obtain ⟨M, hM⟩ := h S (by rintro _ ⟨j, rfl⟩; exact (original j).prop) hS
    refine ⟨M, fun j hj ↦ ?_⟩
    have hm := (hc (original ⟨j, hj⟩) M).mpr (hM _ ⟨⟨j, hj⟩, rfl⟩)
    rw [horiginal] at hm
    exact hm
  obtain ⟨M, hM⟩ := compact_indexed hτ extend hop hrel φ hlocal
  exact ⟨M, fun ψ hψ ↦ (hc ⟨ψ, hψ⟩ M).mp (hM ⟨c ⟨ψ, hψ⟩, ⟨⟨ψ, hψ⟩, rfl⟩⟩)⟩

end SmallSyntax

section LiftDiagrams

variable {C : Type uC} [Category.{0} C] {ν : Cardinal.{0}} [Fact ν.IsRegular]
  {J : Type} [SmallCategory J] [IsCardinalFiltered J ν]
  {F : J ⥤ C} {c : Cocone F}

private lemma lift_family (hc : IsColimit c) {L : Type} (hL : HasCardinalLT L ν)
    (X : L → C) [∀ l, IsCardinalPresentable (X l) ν] (x : ∀ l, X l ⟶ c.pt) :
    ∃ (j : J) (y : ∀ l, X l ⟶ F.obj j), ∀ l, y l ≫ c.ι.app j = x l := by
  choose j y hy using fun l ↦ IsCardinalPresentable.exists_hom_of_isColimit ν hc (x l)
  exact ⟨IsCardinalFiltered.max j hL, fun l ↦ y l ≫ F.map (IsCardinalFiltered.toMax j hL l),
    fun l ↦ by rw [Category.assoc, c.w, hy]⟩

private lemma lift_equalities (hc : IsColimit c) {L : Type} (hL : HasCardinalLT L ν)
    (X : L → C) [∀ l, IsCardinalPresentable (X l) ν] {j : J}
    (x y : ∀ l, X l ⟶ F.obj j) (he : ∀ l, x l ≫ c.ι.app j = y l ≫ c.ι.app j) :
    ∃ (k : J) (v : j ⟶ k), ∀ l, x l ≫ F.map v = y l ≫ F.map v := by
  choose k v hv using fun l ↦ IsCardinalPresentable.exists_eq_of_isColimit' ν hc (x l) (y l) (he l)
  obtain ⟨k', w, v', hw⟩ := IsCardinalFiltered.wideSpan v hL
  refine ⟨k', v', ?_⟩
  intro l
  have hh := congrArg (fun a ↦ a ≫ F.map (w l)) (hv l)
  simpa only [← hw l, F.map_comp, ← Category.assoc] using hh

variable {D : Type} [SmallCategory D] (G : D ⥤ C)
  [∀ d, IsCardinalPresentable (G.obj d) ν]

private abbrev Point (B : C) := Σ d : D, G.obj d ⟶ B

private abbrev Restriction (B : C) := Σ a b : D, (a ⟶ b) × (G.obj b ⟶ B)

private abbrev Atom (A B : C) := Point G A ⊕ Restriction G B

private def pointMap {A B : C} (f : A ⟶ B) (x : Point G A) : Point G B :=
  ⟨x.1, x.2 ≫ f⟩

private def atomLeft {A B : C} (f : A ⟶ B) : Atom G A B → Point G B
  | .inl a => pointMap G f a
  | .inr ⟨_, d, _, x⟩ => ⟨d, x⟩

private def atomRight {A B : C} (f : A ⟶ B) : Atom G A B → Point G B
  | .inl a => pointMap G f a
  | .inr ⟨d, _, m, x⟩ => ⟨d, G.map m ≫ x⟩

private def Satisfies {A B Z : C} (f : A ⟶ B) (h : A ⟶ Z)
    (r : ∀ d, (G.obj d ⟶ B) → (G.obj d ⟶ Z)) : Atom G A B → Prop
  | .inl ⟨d, a⟩ => r d (a ≫ f) = a ≫ h
  | .inr ⟨d, e, m, x⟩ => r d (G.map m ≫ x) = G.map m ≫ r e x

set_option backward.isDefEq.respectTransparency false in
/-- Purity realizes a small part of the diagram in the image of the given map. -/
private lemma short_sat [IsCardinalAccessibleCategory.{0} C ν]
    {A B : C} (f : A ⟶ B) [IsCardinalPure ν f] (b : Point G B)
    (H : ShortSets ν (Atom G A B)) :
    ∃ r : ∀ d, (G.obj d ⟶ B) → (G.obj d ⟶ B),
      (∀ a ∈ H.val, Satisfies G f f r a) ∧ ∃ a : G.obj b.1 ⟶ A, r b.1 b.2 = a ≫ f := by
  classical
  let P := {a : Point G A // Sum.inl a ∈ H.val}
  have hH : HasCardinalLT (↥H.val) ν := by
    rw [hasCardinalLT_iff_cardinal_mk_lt]
    exact H.prop
  have hP : HasCardinalLT P ν :=
    hH.of_injective (fun a : P ↦ (⟨Sum.inl a.val, a.prop⟩ : H.val))
      (fun _ _ h ↦ Subtype.ext (Sum.inl.inj (congrArg Subtype.val h)))
  obtain ⟨_, _, _, ⟨p⟩⟩ :=
    (isCardinalFilteredGenerator_isCardinalPresentable C ν).exists_colimitsOfShape A
  obtain ⟨i, a', ha⟩ := lift_family p.isColimit hP (fun a : P ↦ G.obj a.val.1) (fun a ↦ a.val.2)
  let F : Set (Point G B) := {b} ∪
    (Set.range (fun h : H.val ↦ atomLeft G f h.val) ∪
      Set.range (fun h : H.val ↦ atomRight G f h.val))
  have hω := (Fact.out : ν.IsRegular).aleph0_le
  have hF : HasCardinalLT (↥F) ν :=
    hasCardinalLT_union hω (hasCardinalLT_of_finite _ _ hω)
      (hasCardinalLT_union hω (hH.of_surjective _ Set.rangeFactorization_surjective)
        (hH.of_surjective _ Set.rangeFactorization_surjective))
  have hb : b ∈ F := Or.inl rfl
  let left (a : H.val) : F := ⟨atomLeft G f a.val, Or.inr (Or.inl ⟨a, rfl⟩)⟩
  let right (a : H.val) : F := ⟨atomRight G f a.val, Or.inr (Or.inr ⟨a, rfl⟩)⟩
  obtain ⟨_, _, _, ⟨q⟩⟩ :=
    (isCardinalFilteredGenerator_isCardinalPresentable C ν).exists_colimitsOfShape B
  let s := p.ι.app i
  let X : Unit ⊕ ↥F → C := Sum.elim (fun _ ↦ p.diag.obj i) (fun x ↦ G.obj x.val.1)
  let x : ∀ l, X l ⟶ B
    | .inl _ => s ≫ f
    | .inr x => x.val.2
  have : ∀ l, IsCardinalPresentable (X l) ν := by
    rintro (_ | x)
    · exact p.prop_diag_obj i
    · exact inferInstanceAs (IsCardinalPresentable (G.obj x.val.1) ν)
  have hSize : HasCardinalLT (Unit ⊕ ↥F) ν := by
    rw [hasCardinalLT_iff_cardinal_mk_lt, mk_sum, lift_id, lift_id]
    rw [hasCardinalLT_iff_cardinal_mk_lt] at hF
    exact add_lt_of_lt hω (by simpa using one_lt_aleph0.trans_le hω) hF
  obtain ⟨j, y, hy⟩ := lift_family q.isColimit hSize X x
  let Y (a : H.val) := G.obj (right a).val.1
  have : ∀ a, IsCardinalPresentable (Y a) ν := fun a ↦ inferInstanceAs
    (IsCardinalPresentable (G.obj (right a).val.1) ν)
  let lhs (a : H.val) : Y a ⟶ q.diag.obj j := y (.inr (right a))
  let rhs (a : H.val) : Y a ⟶ q.diag.obj j := by
    rcases a with ⟨a | ⟨d, e, m, z⟩, hm⟩
    · exact a' ⟨a, hm⟩ ≫ y (.inl ())
    · exact G.map m ≫ y (.inr (left ⟨.inr ⟨d, e, m, z⟩, hm⟩))
  have he (a : H.val) : lhs a ≫ q.ι.app j = rhs a ≫ q.ι.app j := by
    rcases a with ⟨a | ⟨d, e, m, z⟩, hm⟩
    · change y (.inr (right ⟨.inl a, hm⟩)) ≫ q.ι.app j =
        (a' ⟨a, hm⟩ ≫ y (.inl ())) ≫ q.ι.app j
      rw [Category.assoc, hy, hy]
      change a.2 ≫ f = a' ⟨a, hm⟩ ≫ p.ι.app i ≫ f
      rw [← Category.assoc, ha]
    · change y (.inr (right ⟨.inr ⟨d, e, m, z⟩, hm⟩)) ≫ q.ι.app j =
        (G.map m ≫ y (.inr (left ⟨.inr ⟨d, e, m, z⟩, hm⟩))) ≫ q.ι.app j
      rw [Category.assoc, hy, hy]
      rfl
  obtain ⟨k, w, hw⟩ := lift_equalities q.isColimit hH Y lhs rhs he
  let m := y (.inl ()) ≫ q.diag.map w
  have hs : m ≫ q.ι.app k = s ≫ f := by
    dsimp [m]
    rw [Category.assoc, q.w]
    exact hy (.inl ())
  have := p.prop_diag_obj i
  have := q.prop_diag_obj k
  obtain ⟨v, hv⟩ := IsCardinalPure.exists_of_commSq ν (CommSq.mk hs)
  let val (z : F) : G.obj z.val.1 ⟶ A := y (.inr z) ≫ q.diag.map w ≫ v
  let r (d : D) (z : G.obj d ⟶ B) : G.obj d ⟶ B :=
    if hz : (⟨d, z⟩ : Point G B) ∈ F then val ⟨⟨d, z⟩, hz⟩ ≫ f else z
  have hr (z : F) : r z.val.1 z.val.2 = val z ≫ f := by
    rcases z with ⟨⟨d, z⟩, hz⟩
    simp [r, hz]
  refine ⟨r, ?_, val ⟨b, hb⟩, hr ⟨b, hb⟩⟩
  intro a hm
  have he' := congrArg (fun t ↦ t ≫ v ≫ f) (hw ⟨a, hm⟩)
  rcases a with a | ⟨d, e, g, z⟩
  · change r a.1 (a.2 ≫ f) = a.2 ≫ f
    rw [show r a.1 (a.2 ≫ f) = val (right ⟨.inl a, hm⟩) ≫ f from hr (right ⟨.inl a, hm⟩)]
    change (y (.inr (right ⟨.inl a, hm⟩)) ≫ q.diag.map w ≫ v) ≫ f = a.2 ≫ f
    change (y (.inr (right ⟨.inl a, hm⟩)) ≫ q.diag.map w) ≫ v ≫ f =
      ((a' ⟨a, hm⟩ ≫ y (.inl ())) ≫ q.diag.map w) ≫ v ≫ f at he'
    simp only [Category.assoc] at he' ⊢
    have hvs : y (.inl ()) ≫ q.diag.map w ≫ v ≫ f = s ≫ f := by
      simpa only [m, Category.assoc] using congrArg (fun t ↦ t ≫ f) hv
    rw [he', hvs]
    simpa only [s, Category.assoc] using congrArg (fun t ↦ t ≫ f) (ha ⟨a, hm⟩)
  · change r d (G.map g ≫ z) = G.map g ≫ r e z
    rw [show r d (G.map g ≫ z) = val (right ⟨.inr ⟨d, e, g, z⟩, hm⟩) ≫ f from hr (right ⟨.inr ⟨d, e, g, z⟩, hm⟩),
      show r e z = val (left ⟨.inr ⟨d, e, g, z⟩, hm⟩) ≫ f from hr (left ⟨.inr ⟨d, e, g, z⟩, hm⟩)]
    change (y (.inr (right ⟨.inr ⟨d, e, g, z⟩, hm⟩)) ≫ q.diag.map w) ≫ v ≫ f =
      ((G.map g ≫ y (.inr (left ⟨.inr ⟨d, e, g, z⟩, hm⟩))) ≫ q.diag.map w) ≫ v ≫ f at he'
    simpa only [val, Category.assoc] using he'

end LiftDiagrams

section ImplicitDescription

set_option allowUnsafeReducibility true in
attribute [local reducible] presheafSignature namedSignature SortedCtx.extend SortedCtx.empty Assignment

variable {C : Type uC} [Category.{0} C] (κ : Cardinal.{0}) [Fact κ.IsRegular]
  [IsCardinalAccessibleCategory.{0} C κ]

private abbrev Names {D : Type} [SmallCategory D] (G : D ⥤ C) (B : C) (d : D) :=
  Bool × (G.obj d ⟶ B)

private abbrev DiagramIndex {D : Type} [SmallCategory D] (G : D ⥤ C) (A B : C) :=
  PresheafAxiom D κ ⊕ (Unit ⊕ Atom G A B)

set_option backward.isDefEq.respectTransparency false in
private def diagramSentence {D : Type} [SmallCategory D] (G : D ⥤ C) {A B : C}
    (f : A ⟶ B) (b : Point G B) {θ : Cardinal.{0}}
    (hκθ : κ ≤ θ) (hθ : #(ConeCodes D κ) < θ) (hArrow : #(Arrow D) < θ) :
    DiagramIndex κ G A B → InfSentence (namedSignature (Names G B)) θ
  | .inl a => nameFormula (Names G B) (presentationSentence hκθ hθ hArrow a)
  | .inr (.inl _) => .not (.eq (constantTerm (Names G B) (d := b.1) (false, b.2))
      (constantTerm (Names G B) (d := b.1) (true, b.2)))
  | .inr (.inr (.inl ⟨d, x⟩)) => .eq (constantTerm (Names G B) (d := d) (false, x ≫ f))
      (constantTerm (Names G B) (d := d) (true, x ≫ f))
  | .inr (.inr (.inr ⟨d, e, g, x⟩)) => andFormula (small_arity hκθ Bool) fun i ↦
      .eq (constantTerm (Names G B) (d := d) (i, G.map g ≫ x))
        (namedRestriction (Names G B) g (constantTerm (Names G B) (d := e) (i, x)))


set_option backward.isDefEq.respectTransparency false in
/-- A small fragment of the positive diagram determines the distinguished point.
Interpretations are tested in the target, where each named sort has canonical values. -/
private lemma diagram_unique {θ τ : Cardinal.{0}} (hκθ : κ ≤ θ)
    (hθ : #(ConeCodes (Generators (C := C) κ) κ) < θ)
    (hArrow : #(Arrow (Generators (C := C) κ)) < θ) (hτ : τ.IsRegular)
    (extend : ∀ (I : Type) (F : Filter I), F.NeBot → IsCompleteFilter τ F →
      ∃ U : Ultrafilter I, (U : Filter I) ≤ F ∧ IsCardinalComplete θ U)
    {A B : C} (f : A ⟶ B) [Epi f] (b : Point (generator κ) B) :
    ∃ H : ShortSets τ (Atom (generator κ) A B),
      ∀ (r₀ r₁ : ∀ d, ((generator κ).obj d ⟶ B) → ((generator κ).obj d ⟶ B)),
        (∀ a ∈ H.val, Satisfies (generator κ) f f r₀ a) →
        (∀ a ∈ H.val, Satisfies (generator κ) f f r₁ a) →
        r₀ b.1 b.2 = r₁ b.1 b.2 := by
  classical
  by_contra! h
  choose r₀ r₁ h₀ h₁ hne using h
  let G := generator (C := C) κ
  let N := restrictedYoneda G
  let K := Names G B
  let φ := diagramSentence κ G f b hκθ hθ hArrow
  have hlocal (H : ShortSets τ (DiagramIndex κ G A B)) :
      ∃ M : MultiStruc (namedSignature K), ∀ j ∈ H.val, (φ j).Models M := by
    let S : Set (Atom G A B) := {a | Sum.inr (Sum.inr a) ∈ H.val}
    let includeAtom (x : S) : H.val := ⟨Sum.inr (Sum.inr x.val), x.prop⟩
    have hS : #S < τ := (Cardinal.mk_le_of_injective (f := includeAtom) (by
      intro x y he
      exact Subtype.ext (Sum.inr.inj (Sum.inr.inj (congrArg Subtype.val he))))).trans_lt H.prop
    let H' : ShortSets τ (Atom G A B) := ⟨S, hS⟩
    let r (i : Bool) (d : Generators (C := C) κ) (x : G.obj d ⟶ B) :=
      if i then r₁ H' d x else r₀ H' d x
    have hr (i : Bool) (a : Atom G A B) (ha : a ∈ S) : Satisfies G f f (r i) a := by
      cases i
      · exact h₀ H' a ha
      · exact h₁ H' a ha
    let M := addNames K (presheafToStruc (N.obj B)) (fun d k ↦ r k.1 d k.2)
    refine ⟨M, ?_⟩
    rintro (j | (_ | j)) hj
    · exact (models_nameFormula K _ M).mpr
        (presheaf_models hκθ hθ hArrow (N.obj B) j)
    · have hne' := hne H'
      change ¬r false b.1 b.2 = r true b.1 b.2
      exact hne'
    · rcases j with ⟨d, x⟩ | ⟨d, e, g, x⟩
      · change r false d (x ≫ f) = r true d (x ≫ f)
        have hl : r false d (x ≫ f) = x ≫ f := hr false (.inl ⟨d, x⟩) hj
        have hh : r true d (x ≫ f) = x ≫ f := hr true (.inl ⟨d, x⟩) hj
        exact hl.trans hh.symm
      · change InfSentence.Models M (andFormula (small_arity hκθ Bool) (fun i ↦ .eq
            (constantTerm K (d := d) (i, G.map g ≫ x))
            (namedRestriction K g (constantTerm K (d := e) (i, x)))))
        simp only [InfSentence.Models]
        rw [realize_and]
        simp only [InfFormula.Realize, eval_constantTerm, eval_namedRestriction]
        intro i
        exact hr i (.inr ⟨d, e, g, x⟩) hj
  let Γ := Set.range φ
  have hfragments (S : Set (InfSentence (namedSignature K) θ))
      (hsub : S ⊆ Γ) (hS : HasCardinalLT (↥S) τ) :
      ∃ M : MultiStruc (namedSignature K), ∀ ψ ∈ S, ψ.Models M := by
    choose j hj using fun x : S ↦ hsub x.prop
    let H := Set.range j
    have hH : HasCardinalLT (↥H) τ := hS.of_surjective _ Set.rangeFactorization_surjective
    rw [hasCardinalLT_iff_cardinal_mk_lt] at hH
    obtain ⟨M, hM⟩ := hlocal ⟨H, hH⟩
    refine ⟨M, fun ψ hψ ↦ ?_⟩
    have hm := hM (j ⟨ψ, hψ⟩) (Set.mem_range_self _)
    rwa [hj ⟨ψ, hψ⟩] at hm
  obtain ⟨M, hmodel⟩ := compact_theory hτ extend (small_namedArity K hκθ)
    (fun r ↦ PEmpty.elim r) Γ hfragments
  have hM (j : DiagramIndex κ G A B) : (φ j).Models M := hmodel _ (Set.mem_range_self j)
  let M₀ := forgetNames K M
  have hM₀ : ModelsPresentation hκθ hθ hArrow M₀ := fun a ↦
    (models_nameFormula K _ M).mp (hM (.inl a))
  let Q := presentationPresheaf hκθ hθ hArrow M₀ hM₀
  have : IsCardinalFiltered Q.Elementsᵒᵖ κ := presentation_filtered hκθ hθ hArrow M₀ hM₀
  let g (i : Bool) : N.obj B ⟶ Q :=
    { app d := ↾(fun x ↦ constantValue K M (d := d.unop) (i, x))
      naturality d e m := by
        ext x
        have hmap := hM (.inr (.inr (.inr ⟨e.unop, d.unop, m.unop, x⟩)))
        change InfSentence.Models M (andFormula (small_arity hκθ Bool) (fun j ↦ .eq
          (constantTerm K (d := e.unop) (j, G.map m.unop ≫ x))
          (namedRestriction K m.unop (constantTerm K (d := d.unop) (j, x))))) at hmap
        simp only [InfSentence.Models] at hmap
        rw [realize_and] at hmap
        simp only [InfFormula.Realize, eval_constantTerm, eval_namedRestriction] at hmap
        exact hmap i }
  have hcomp : N.map f ≫ g false = N.map f ≫ g true := by
    ext d x
    have h := hM (.inr (.inr (.inl ⟨d.unop, x⟩)))
    change InfSentence.Models M (.eq
      (constantTerm K (d := d.unop) (false, x ≫ f))
      (constantTerm K (d := d.unop) (true, x ≫ f))) at h
    simp only [InfSentence.Models, InfFormula.Realize, eval_constantTerm] at h
    exact h
  obtain ⟨Z, ⟨e⟩⟩ := (restricted_image_iff κ Q).mp inferInstance
  let ff := Functor.FullyFaithful.ofFullyFaithful N
  let l (i : Bool) := ff.preimage (g i ≫ e.inv)
  have hl : f ≫ l false = f ≫ l true := by
    apply ff.map_injective
    simpa [l, Category.assoc] using congrArg (fun z ↦ z ≫ e.inv) hcomp
  have hg : g false = g true := by
    have he := congrArg (fun v ↦ N.map v ≫ e.hom) ((cancel_epi f).mp hl)
    simpa [l] using he
  have hd := hM (.inr (.inl ()))
  change InfSentence.Models M (.not (.eq (constantTerm K (d := b.1) (false, b.2))
    (constantTerm K (d := b.1) (true, b.2)))) at hd
  simp only [InfSentence.Models, InfFormula.Realize, eval_constantTerm] at hd
  exact hd (congrArg (fun z : N.obj B ⟶ Q ↦ z.app (op b.1) b.2) hg)

private lemma exists_diagram_compactness (hASC : ASC_infty) (D : Type) [SmallCategory D] :
    ∃ (θ τ : Cardinal.{0}), κ ≤ θ ∧ #(ConeCodes D κ) < θ ∧ #(Arrow D) < θ ∧
      θ ≤ τ ∧ τ.IsRegular ∧
      ∀ (I : Type) (F : Filter I), F.NeBot → IsCompleteFilter τ F →
        ∃ U : Ultrafilter I, (U : Filter I) ≤ F ∧ IsCardinalComplete θ U := by
  let bound := max κ (max (#(ConeCodes D κ)) (#(Arrow D)))
  let θ := Order.succ bound
  have hbase : ℵ₀ ≤ bound := (Fact.out : κ.IsRegular).aleph0_le.trans (le_max_left _ _)
  obtain ⟨τ, hθτ, hτ, extend⟩ := hASC θ (hbase.trans_lt (Order.lt_succ _))
    (Cardinal.isRegular_succ hbase)
  exact ⟨θ, τ, (le_max_left _ _).trans (Order.le_succ _),
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (Order.lt_succ bound),
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt (Order.lt_succ bound), hθτ, hτ, extend⟩

end ImplicitDescription

section QuotientCodes

variable {C : Type uC} [Category.{0} C] {D : Type} [SmallCategory D] (G : D ⥤ C)

private structure PointPattern (A : C) (τ : Cardinal.{0}) where
  vars : Set τ.out
  sort : vars → D
  output : vars
  parameters : Set (vars × Point G A)
  equations : Set (vars × vars × Arrow D)

private def Restricts {B : C} (a : Arrow D) (x y : Point G B) : Prop :=
  ∃ z : G.obj a.right ⟶ B, y = ⟨a.right, z⟩ ∧ x = ⟨a.left, G.map a.hom ≫ z⟩

private def RealizesPattern {A B : C} {τ : Cardinal.{0}}
    (p : PointPattern G A τ) (f : A ⟶ B) (v : ∀ i, G.obj (p.sort i) ⟶ B) : Prop :=
  (∀ a ∈ p.parameters, (⟨p.sort a.1, v a.1⟩ : Point G B) = pointMap G f a.2) ∧
  ∀ a ∈ p.equations, Restricts G a.2.2 ⟨p.sort a.1, v a.1⟩ ⟨p.sort a.2.1, v a.2.1⟩

set_option backward.isDefEq.respectTransparency false in
private lemma encode_point {A B : C} {τ : Cardinal.{0}} [Fact τ.IsRegular]
    (f : A ⟶ B) (b : Point G B) (H : ShortSets τ (Atom G A B))
    (hH : ∀ r₀ r₁ : ∀ d, (G.obj d ⟶ B) → (G.obj d ⟶ B),
      (∀ a ∈ H.val, Satisfies G f f r₀ a) →
      (∀ a ∈ H.val, Satisfies G f f r₁ a) →
      r₀ b.1 b.2 = r₁ b.1 b.2) :
    ∃ p : PointPattern G A τ,
      (∃ v, RealizesPattern G p f v) ∧
      ∀ v, RealizesPattern G p f v → (⟨p.sort p.output, v p.output⟩ : Point G B) = b := by
  classical
  let F : Set (Point G B) := {b} ∪
    (Set.range (fun h : H.val ↦ atomLeft G f h.val) ∪
      Set.range (fun h : H.val ↦ atomRight G f h.val))
  have hSize : HasCardinalLT (↥H.val) τ := by
    rw [hasCardinalLT_iff_cardinal_mk_lt]
    exact H.prop
  have hω := (Fact.out : τ.IsRegular).aleph0_le
  have hF : HasCardinalLT (↥F) τ :=
    hasCardinalLT_union hω (hasCardinalLT_of_finite _ _ hω)
      (hasCardinalLT_union hω (hSize.of_surjective _ Set.rangeFactorization_surjective)
        (hSize.of_surjective _ Set.rangeFactorization_surjective))
  obtain ⟨L, ⟨e⟩⟩ := smallShape hF
  let x (i : L.val) : Point G B := (e.symm i).val
  let b' : F := ⟨b, Or.inl rfl⟩
  let p : PointPattern G A τ :=
    { vars := L.val
      sort i := (x i).1
      output := e b'
      parameters := {a | .inl a.2 ∈ H.val ∧ x a.1 = pointMap G f a.2}
      equations := {a | ∃ z : G.obj a.2.2.right ⟶ B,
        .inr ⟨a.2.2.left, a.2.2.right, a.2.2.hom, z⟩ ∈ H.val ∧
        x a.2.1 = ⟨a.2.2.right, z⟩ ∧ x a.1 = ⟨a.2.2.left, G.map a.2.2.hom ≫ z⟩} }
  refine ⟨p, ⟨fun i ↦ (x i).2, ?_⟩, ?_⟩
  · exact ⟨fun _ h ↦ h.2, fun _ ⟨z, _, hz, hx⟩ ↦ ⟨z, hz, hx⟩⟩
  intro v hv
  let E := Equiv.piCongrLeft' (fun j : F ↦ G.obj j.val.1 ⟶ B) e
  let resp := E.symm v
  let r (d : D) (z : G.obj d ⟶ B) : G.obj d ⟶ B :=
    if h : (⟨d, z⟩ : Point G B) ∈ F then resp ⟨⟨d, z⟩, h⟩ else z
  have hr (j : F) : r j.val.1 j.val.2 = resp j := by
    rcases j with ⟨⟨d, z⟩, hz⟩
    simp [r, hz]
  have hv' (i : L.val) : r (x i).1 (x i).2 = v i :=
    (hr (e.symm i)).trans
      (Equiv.piCongrLeft'_symm_apply_apply (fun j : F ↦ G.obj j.val.1 ⟶ B) e v i)
  let left (a : H.val) : F := ⟨atomLeft G f a.val, Or.inr (Or.inl ⟨a, rfl⟩)⟩
  let right (a : H.val) : F := ⟨atomRight G f a.val, Or.inr (Or.inr ⟨a, rfl⟩)⟩
  have hx (j : F) : x (e j) = j.val := congrArg Subtype.val (e.symm_apply_apply j)
  have hvx (j : F) : (⟨p.sort (e j), v (e j)⟩ : Point G B) =
      ⟨j.val.1, r j.val.1 j.val.2⟩ := by
    calc
      _ = ⟨(x (e j)).1, r (x (e j)).1 (x (e j)).2⟩ := by rw [hv']
      _ = _ := congrArg (fun a : Point G B ↦ (⟨a.1, r a.1 a.2⟩ : Point G B)) (hx j)
  have hsat (a : Atom G A B) (ha : a ∈ H.val) : Satisfies G f f r a := by
    rcases a with a | ⟨d, d', g, z⟩
    · let j := left ⟨.inl a, ha⟩
      have hp : (e j, a) ∈ p.parameters := ⟨ha, hx j⟩
      have he := (hvx j).symm.trans (hv.1 _ hp)
      exact eq_of_heq (Sigma.mk.inj_iff.mp he).2
    · let j := right ⟨.inr ⟨d, d', g, z⟩, ha⟩
      let j' := left ⟨.inr ⟨d, d', g, z⟩, ha⟩
      have hp : (e j, e j', Arrow.mk g) ∈ p.equations := ⟨z, ha, hx j', hx j⟩
      obtain ⟨z', hz', hz⟩ := hv.2 _ hp
      have hh' := (hvx j').symm.trans hz'
      have hh := (hvx j).symm.trans hz
      have h₁ : r d' z = z' := eq_of_heq (Sigma.mk.inj_iff.mp hh').2
      have h₂ : r d (G.map g ≫ z) = G.map g ≫ z' := eq_of_heq (Sigma.mk.inj_iff.mp hh).2
      exact h₂.trans (congrArg (fun u ↦ G.map g ≫ u) h₁.symm)
  have hid (a : Atom G A B) : Satisfies G f f (fun _ z ↦ z) a := by
    rcases a with ⟨d, z⟩ | ⟨d, d', g, z⟩ <;> rfl
  exact (hvx b').trans (congrArg (fun t ↦ Sigma.mk b.1 t)
    (hH r (fun _ z ↦ z) hsat fun a _ ↦ hid a))

set_option backward.isDefEq.respectTransparency false in
private lemma point_bound {A B : C} (f : A ⟶ B) (τ : Cardinal.{0}) [Fact τ.IsRegular]
    (desc : ∀ b : Point G B, ∃ H : ShortSets τ (Atom G A B),
      ∀ r₀ r₁ : ∀ d, (G.obj d ⟶ B) → (G.obj d ⟶ B),
        (∀ a ∈ H.val, Satisfies G f f r₀ a) →
        (∀ a ∈ H.val, Satisfies G f f r₁ a) →
        r₀ b.1 b.2 = r₁ b.1 b.2) :
    Nonempty (Point G B ↪ PointPattern G A τ) := by
  choose p hp using fun b ↦ (desc b).elim fun H hH ↦ encode_point G f b H hH
  refine ⟨⟨p, ?_⟩⟩
  intro b b' h
  obtain ⟨v, hv⟩ := (hp b).1
  have hb := (hp b).2 v hv
  have hb' := (hp b').2
  rw [← h] at hb'
  exact hb.symm.trans (hb' v hv)

/-- Codes for presheaves whose fibers are subsets of a fixed type. -/
private structure BoundedPresheaf (D : Type) [SmallCategory D] (S : Type) where
  fibers : Dᵒᵖ → Set S
  restrict : ∀ {d e : Dᵒᵖ}, (d ⟶ e) → fibers d → fibers e
  identity : ∀ d (x : fibers d), restrict (𝟙 d) x = x
  composition : ∀ {d e j : Dᵒᵖ} (f : d ⟶ e) (g : e ⟶ j) (x : fibers d),
    restrict (f ≫ g) x = restrict g (restrict f x)

private def BoundedPresheaf.functor {S : Type} (P : BoundedPresheaf D S) : Dᵒᵖ ⥤ Type where
  obj d := P.fibers d
  map f := ↾(P.restrict f)
  map_id d := by ext x; exact congrArg Subtype.val (P.identity d x)
  map_comp f g := by ext x; exact congrArg Subtype.val (P.composition f g x)

set_option backward.isDefEq.respectTransparency false in
private lemma boundedPresheaf_rep {S : Type} (P : Dᵒᵖ ⥤ Type)
    (incl : (Σ d : D, P.obj (op d)) ↪ S) :
    ∃ Q : BoundedPresheaf D S, Nonempty (P ≅ Q.functor) := by
  let emb (d : Dᵒᵖ) (x : P.obj d) := incl ⟨d.unop, x⟩
  have hinj (d : Dᵒᵖ) : Function.Injective (emb d) := fun _ _ h ↦
    eq_of_heq (Sigma.mk.inj_iff.mp (incl.injective h)).2
  let e (d : Dᵒᵖ) := Equiv.ofInjective (emb d) (hinj d)
  let Q : BoundedPresheaf D S :=
    { fibers d := Set.range (emb d)
      restrict {d e'} f x := e e' (P.map f ((e d).symm x))
      identity d x := by simp
      composition f g x := by simp }
  exact ⟨Q, ⟨NatIso.ofComponents (fun d ↦ (e d).toIso) (by
    intro d e' f
    ext x
    change e e' (P.map f x) = e e' (P.map f ((e d).symm (e d x)))
    rw [Equiv.symm_apply_apply])⟩⟩

end QuotientCodes

theorem problem11b_asc.{u}
    (hASC : LPAC.Defs.ASC_infty)
    (C : Type u) [Category.{0} C] [IsAccessibleCategory.{0} C] (A : C) :
    ∃ (ι : Type 0) (B : ι → C) (q : ∀ i, A ⟶ B i),
      (∀ i, Epi (q i)) ∧
      ∀ {Y : C} (e : A ⟶ Y), Epi e →
        ∃ (i : ι) (iso : B i ≅ Y), q i ≫ iso.hom = e := by
  classical
  obtain ⟨κ, _, _⟩ := IsAccessibleCategory.exists_cardinal.{0} C
  let D := Generators (C := C) κ
  let G := generator (C := C) κ
  let N := restrictedYoneda G
  obtain ⟨θ, τ, hκθ, hCodes, hArrows, _, hτ, extend⟩ := exists_diagram_compactness κ hASC D
  have := Fact.mk hτ
  let S := PointPattern G A τ
  let Code := Σ Q : BoundedPresheaf D S, N.obj A ⟶ Q.functor
  let Hit (c : Code) := ∃ (Y : C) (f : A ⟶ Y) (i : N.obj Y ≅ c.1.functor),
    Epi f ∧ N.map f ≫ i.hom = c.2
  let I := {c : Code // Hit c}
  choose B q iso hq hmap using fun i : I ↦ i.prop
  refine ⟨I, B, q, hq, ?_⟩
  intro Y f he
  obtain ⟨incl⟩ := point_bound G f τ (fun b ↦ diagram_unique κ hκθ hCodes hArrows hτ extend f b)
  obtain ⟨Q, ⟨j⟩⟩ := boundedPresheaf_rep (N.obj Y) incl
  let i : I := ⟨⟨Q, N.map f ≫ j.hom⟩, Y, f, j, he, rfl⟩
  let ff := Functor.FullyFaithful.ofFullyFaithful N
  let eqv := iso i ≪≫ j.symm
  refine ⟨i, ff.preimageIso eqv, ff.map_injective ?_⟩
  change N.map (q i ≫ ff.preimage eqv.hom) = N.map f
  rw [N.map_comp, ff.map_preimage]
  change N.map (q i) ≫ (iso i).hom ≫ j.inv = N.map f
  rw [← Category.assoc, hmap i]
  change (N.map f ≫ j.hom) ≫ j.inv = N.map f
  simp

theorem problem11b_high_rank_pure_epi.{u}
    (hASC : LPAC.Defs.ASC_infty)
    (C : Type u) [Category.{0} C] (κ : Cardinal.{0}) [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory.{0} C κ] :
    ∃ (ν : Cardinal.{0}) (_ : Fact ν.IsRegular),
      κ ≤ ν ∧
      ∀ {A B : C} (f : A ⟶ B), IsCardinalPure ν f → Epi f → IsIso f := by
  classical
  let G := generator (C := C) κ
  let N := restrictedYoneda G
  obtain ⟨θ, τ, hκθ, hCodes, hArrows, _, hτ, extend⟩ :=
    exists_diagram_compactness κ hASC (Generators (C := C) κ)
  have := Fact.mk hτ
  obtain ⟨ν, hν, hSharp, hτν⟩ := Cardinal.SharplyLT.exists_of_pair κ τ
  have := hSharp.isCardinalAccessibleCategory C
  have (d : Generators (C := C) κ) : IsCardinalPresentable (G.obj d) ν :=
    isCardinalPresentable_of_le _ hSharp.le
  refine ⟨ν, hν, hSharp.le, ?_⟩
  intro A B f hp he
  have hm : Mono f := IsCardinalPure.mono ν f
  have hs (d : Generators (C := C) κ) (b : G.obj d ⟶ B) :
      ∃ a : G.obj d ⟶ A, a ≫ f = b := by
    obtain ⟨H, hH⟩ := diagram_unique κ hκθ hCodes hArrows hτ extend f ⟨d, b⟩
    let H' : ShortSets ν (Atom G A B) := ⟨H.val, H.prop.trans_le hτν.le⟩
    obtain ⟨r, hr, a, ha⟩ := short_sat G f ⟨d, b⟩ H'
    have hid (x : Atom G A B) : Satisfies G f f (fun _ y ↦ y) x := by
      rcases x with ⟨d, a⟩ | ⟨d, e, g, b⟩ <;> rfl
    exact ⟨a, ha.symm.trans (hH r (fun _ y ↦ y) hr fun x _ ↦ hid x)⟩
  have (d : (Generators (C := C) κ)ᵒᵖ) : IsIso ((N.map f).app d) := by
    rw [CategoryTheory.isIso_iff_bijective]
    exact ⟨fun _ _ h ↦ (cancel_mono f).mp h, hs d.unop⟩
  have := NatIso.isIso_of_isIso_app (N.map f)
  exact isIso_of_reflects_iso f N

end LPAC.Problem11b
