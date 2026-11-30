import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Presentable.CardinalPure
import Mathlib.CategoryTheory.Presentable.Uniformization
import Mathlib.CategoryTheory.Presentable.Directed
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.Limits.Shapes.StrongEpi

open CategoryTheory CategoryTheory.Limits Cardinal

namespace LPAC.Problem11a

/-!
# Problem XI(a): Co-wellpoweredness of accessible categories for extremal/strong epimorphisms

Follows Adámek–Rosický Proposition 2.33 and `Theorem XI.1.1` (`latex/chapters/11.tex`):
Given a `λ`-accessible category `C` and an object `A : C`, choose a regular cardinal `γ`
with `λ.SharplyLT γ`, `IsCardinalPresentable A γ`, and `γ` strictly above the cardinalities
of a representative small set of `λ`-presentable objects and all Hom-sets between them.
Then every morphism `e : A ⟶ B` factors as `e = u ≫ m` through a `γ`-presentable object `C₀`
with `m : C₀ ⟶ B` `λ`-pure (hence a monomorphism by `IsCardinalPure.mono`).
If `e` is an extremal epimorphism, then `m` is an isomorphism, so `B` is `γ`-presentable.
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

/-- Blueprint Step 1 (AR Proposition 2.33): Pure-monomorphism factorization in any accessible
category: for fixed `A : C`, there exists a regular cardinal `γ` (and `λ`) such that every
morphism `e : A ⟶ B` factors as `e = u ≫ m` where `M` is `γ`-presentable and `m : M ⟶ B`
is `λ`-pure (hence monic). -/
private lemma exists_pure_factorization.{w, v, u}
    (C : Type u) [Category.{v} C] [IsAccessibleCategory.{w} C] (A : C) :
    ∃ (lam γ : Cardinal.{w}) (_ : Fact lam.IsRegular) (_ : Fact γ.IsRegular),
      IsCardinalAccessibleCategory C lam ∧ IsCardinalAccessibleCategory C γ ∧
      ∀ {B : C} (e : A ⟶ B),
        ∃ (M : C) (_ : IsCardinalPresentable M γ) (u : A ⟶ M) (m : M ⟶ B),
          IsCardinalPure lam m ∧ u ≫ m = e := by
  classical
  obtain ⟨lam, hLam, hC⟩ := IsAccessibleCategory.exists_cardinal.{w} C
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
  refine ⟨lam, γ, hLam, hγ, hC, hSharp.isCardinalAccessibleCategory C, ?_⟩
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

/-- Main theorem matching `LPAC.Challenges.Problem11a.problem11a_main` (`Theorem XI.1.1`). -/
theorem problem11a_main.{w, v, u}
    (C : Type u) [Category.{v} C] [IsAccessibleCategory.{w} C] (A : C) :
    ∃ (γ : Cardinal.{w}) (_ : Fact γ.IsRegular),
      (∀ {B : C} (e : A ⟶ B), ExtremalEpi e → IsCardinalPresentable B γ) ∧
      ∃ (ι : Type w) (B : ι → C) (q : ∀ i, A ⟶ B i),
        (∀ i, ExtremalEpi (q i)) ∧
        ∀ {Y : C} (e : A ⟶ Y), ExtremalEpi e →
          ∃ (i : ι) (iso : B i ≅ Y), q i ≫ iso.hom = e := by
  obtain ⟨lam, γ, _, hγ, _, _, hFactor⟩ := exists_pure_factorization C A
  have target {B : C} (e : A ⟶ B) (he : ExtremalEpi e) : IsCardinalPresentable B γ := by
    obtain ⟨M, _, u, m, _, fac⟩ := hFactor e
    have := IsCardinalPure.mono lam m
    have := ExtremalEpi.isIso e u m fac
    exact isCardinalPresentable_of_iso (asIso m) γ
  obtain ⟨ιR, R, hR⟩ := ObjectProperty.EssentiallySmall.exists_eq_isoClosure_ofObj.{w}
    (isCardinalPresentable C γ)
  let ι := {p : Σ j : ιR, Shrink.{w} (A ⟶ R j) // ExtremalEpi ((equivShrink.{w} _).symm p.2)}
  refine ⟨γ, hγ, target, ι, fun i ↦ R i.val.1, fun i ↦ (equivShrink.{w} _).symm i.val.2,
    fun i ↦ i.prop, ?_⟩
  intro Y e he
  obtain ⟨_, ⟨j⟩, ⟨iso⟩⟩ := hR.le Y (target e he)
  have hq : ExtremalEpi (e ≫ iso.hom) := by
    constructor
    intro Z p m fac hm
    have : IsIso (m ≫ iso.inv) :=
      ExtremalEpi.isIso e p (m ≫ iso.inv) (by rw [← Category.assoc, fac]; simp)
    exact IsIso.of_isIso_comp_right m iso.inv
  refine ⟨⟨⟨j, equivShrink.{w} _ (e ≫ iso.hom)⟩, by simpa using hq⟩, iso.symm, ?_⟩
  simp

end LPAC.Problem11a
