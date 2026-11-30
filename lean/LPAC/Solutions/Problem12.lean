import Mathlib.CategoryTheory.Presentable.CardinalPure
import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
import Mathlib.CategoryTheory.Limits.Final

open CategoryTheory CategoryTheory.Limits Cardinal

namespace LPAC.Problem12

attribute [local instance] fact_isRegular_aleph0

/-!
# Problem XII: A small finitely accessible category with an ℵ₀-pure epimorphism that is not a regular monomorphism

Following Adámek–Hu–Tholen (and `latex/chapters/12.tex`), we construct the two-chain category
`TwoChainObj` with objects `A i`, `B i` for `i : WithTop ℕ`.
-/

inductive TwoChainObj : Type 0
  | A (i : WithTop ℕ)
  | B (i : WithTop ℕ)
  deriving DecidableEq

@[simp] abbrev TwoChainObj.idx : TwoChainObj → WithTop ℕ
  | .A i => i
  | .B i => i

inductive TwoChainHom : TwoChainObj → TwoChainObj → Type 0
  | aToA {i j : WithTop ℕ} (h : i ≤ j) : TwoChainHom (.A i) (.A j)
  | aToB {i j : WithTop ℕ} (h : i ≤ j) : TwoChainHom (.A i) (.B j)
  | bToA {i j : WithTop ℕ} (k : ℕ) (hi : i ≤ k) (hj : (k : WithTop ℕ) < j) :
      TwoChainHom (.B i) (.A j)
  | bToBNum {i j : WithTop ℕ} (k : ℕ) (hi : i ≤ k) (hj : (k : WithTop ℕ) < j) :
      TwoChainHom (.B i) (.B j)
  | bToBStar {i j : WithTop ℕ} (h : i ≤ j) : TwoChainHom (.B i) (.B j)

def TwoChainHom.id : (X : TwoChainObj) → TwoChainHom X X
  | .A _ => .aToA le_rfl
  | .B _ => .bToBStar le_rfl

def TwoChainHom.comp : {X Y Z : TwoChainObj} →
    TwoChainHom X Y → TwoChainHom Y Z → TwoChainHom X Z
  | _, _, _, .aToA h₁, .aToA h₂ => .aToA (h₁.trans h₂)
  | _, _, _, .aToA h₁, .aToB h₂ => .aToB (h₁.trans h₂)
  | _, _, _, .aToB h₁, .bToA _ hi hj => .aToA (h₁.trans (hi.trans hj.le))
  | _, _, _, .aToB h₁, .bToBNum _ hi hj => .aToB (h₁.trans (hi.trans hj.le))
  | _, _, _, .aToB h₁, .bToBStar h₂ => .aToB (h₁.trans h₂)
  | _, _, _, .bToA k hi hj, .aToA h₂ => .bToA k hi (lt_of_lt_of_le hj h₂)
  | _, _, _, .bToA k hi hj, .aToB h₂ => .bToBNum k hi (lt_of_lt_of_le hj h₂)
  | _, _, _, .bToBNum k hi hj, .bToA _ hi₂ hj₂ => .bToA k hi (lt_of_lt_of_le hj (hi₂.trans hj₂.le))
  | _, _, _, .bToBNum k hi hj, .bToBNum _ hi₂ hj₂ =>
      .bToBNum k hi (lt_of_lt_of_le hj (hi₂.trans hj₂.le))
  | _, _, _, .bToBNum k hi hj, .bToBStar h₂ => .bToBNum k hi (lt_of_lt_of_le hj h₂)
  | _, _, _, .bToBStar h₁, .bToA k hi hj => .bToA k (h₁.trans hi) hj
  | _, _, _, .bToBStar h₁, .bToBNum k hi hj => .bToBNum k (h₁.trans hi) hj
  | _, _, _, .bToBStar h₁, .bToBStar h₂ => .bToBStar (h₁.trans h₂)

instance : SmallCategory TwoChainObj where
  Hom := TwoChainHom
  id := TwoChainHom.id
  comp := TwoChainHom.comp
  id_comp := by
    intro X Y f
    cases f <;> rfl
  comp_id := by
    intro X Y f
    cases f <;> rfl
  assoc := by
    intro W X Y Z f g h
    cases f <;> cases g <;> cases h <;> rfl

private abbrev TwoChainObj.isB : TwoChainObj → Prop
  | .A _ => False
  | .B _ => True

/-- The numerical label of an arrow, when it has one. -/
@[simp] private def TwoChainHom.label {X Y : TwoChainObj} : (X ⟶ Y) → Option ℕ
  | .bToA k _ _ | .bToBNum k _ _ => some k
  | _ => none

private lemma hom_idx_le {X Y : TwoChainObj} (f : X ⟶ Y) : X.idx ≤ Y.idx := by
  cases f with
  | aToA h | aToB h | bToBStar h => exact h
  | bToA _ hi hj | bToBNum _ hi hj => exact hi.trans hj.le

private lemma label_injective {X Y : TwoChainObj} :
    Function.Injective (TwoChainHom.label (X := X) (Y := Y)) := by
  intro f g h
  cases f <;> cases g <;> simp_all

private lemma label_of_not_isB {X Y : TwoChainObj} (hX : ¬ X.isB) (f : X ⟶ Y) :
    f.label = none := by
  cases f <;> first | rfl | exact (hX trivial).elim

private lemma label_bounds {X Y : TwoChainObj} {f : X ⟶ Y} {k : ℕ}
    (h : f.label = some k) : X.idx ≤ k ∧ (k : WithTop ℕ) < Y.idx := by
  cases f <;> simp_all <;> subst k <;> simp_all

private lemma star_target {X Y : TwoChainObj} (f : X ⟶ Y)
    (hX : X.isB) (hf : f.label = none) : Y.isB := by
  cases f <;> simp_all

private lemma label_comp {X Y Z : TwoChainObj} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hX : X.isB) : (f ≫ g).label = f.label.or g.label := by
  cases f <;> cases g <;> simp_all <;> rfl

private def fromNonB {X Y : TwoChainObj} (hX : ¬ X.isB) (h : X.idx ≤ Y.idx) : X ⟶ Y :=
  match X, Y with
  | .A _, .A _ => .aToA h
  | .A _, .B _ => .aToB h
  | .B _, _ => False.elim (hX trivial)

private def numerical {X Y : TwoChainObj} (hX : X.isB) (k : ℕ)
    (hi : X.idx ≤ k) (hj : (k : WithTop ℕ) < Y.idx) : X ⟶ Y :=
  match X, Y with
  | .A _, _ => False.elim hX
  | .B _, .A _ => .bToA k hi hj
  | .B _, .B _ => .bToBNum k hi hj

@[simp] private lemma label_numerical {X Y : TwoChainObj} (hX : X.isB) (k : ℕ)
    (hi : X.idx ≤ k) (hj : (k : WithTop ℕ) < Y.idx) :
    (numerical hX k hi hj).label = some k := by
  cases X with
  | A _ => exact False.elim hX
  | B _ => cases Y <;> rfl

private def star {X Y : TwoChainObj} (hX : X.isB) (hY : Y.isB)
    (h : X.idx ≤ Y.idx) : X ⟶ Y :=
  match X, Y with
  | .A _, _ => False.elim hX
  | .B _, .A _ => False.elim hY
  | .B _, .B _ => .bToBStar h

@[simp] private lemma label_star {X Y : TwoChainObj} (hX : X.isB) (hY : Y.isB)
    (h : X.idx ≤ Y.idx) : (star hX hY h).label = none := by
  cases X with
  | A _ => exact False.elim hX
  | B _ =>
    cases Y with
    | A _ => exact False.elim hY
    | B _ => rfl

private lemma label_none_of_idx_eq {X Y : TwoChainObj} (f : X ⟶ Y)
    (h : X.idx = Y.idx) : f.label = none := by
  cases hl : f.label with
  | none => rfl
  | some k =>
    have ⟨hi, hj⟩ := label_bounds hl
    exact (not_lt_of_ge (h ▸ hi) hj).elim

private lemma hom_eq_of_idx_eq {X Y : TwoChainObj} (h : X.idx = Y.idx)
    (f g : X ⟶ Y) : f = g :=
  label_injective ((label_none_of_idx_eq f h).trans (label_none_of_idx_eq g h).symm)

private lemma idx_eq_top_of_unbounded {n : WithTop ℕ}
    (h : ∀ k : ℕ, (k : WithTop ℕ) < n) : n = ⊤ := by
  cases n with
  | top => rfl
  | coe n => exact (lt_irrefl n (WithTop.coe_lt_coe.mp (h n))).elim

/-- The target morphism `f : A_ω ⟶ B_ω`. -/
def fOmega : TwoChainObj.A ⊤ ⟶ TwoChainObj.B ⊤ :=
  TwoChainHom.aToB le_rfl

lemma epi_fOmega : Epi fOmega := by
  constructor
  intro Z g h _
  have hi : Z.idx = ⊤ := top_le_iff.mp (hom_idx_le g)
  exact hom_eq_of_idx_eq (X := .B ⊤) hi.symm g h

lemma not_isIso_fOmega : ¬ IsIso fOmega := by
  intro h
  have g : TwoChainObj.B ⊤ ⟶ TwoChainObj.A ⊤ := inv fOmega
  cases g with
  | bToA k hk _ => simp at hk

lemma not_isRegularMono_fOmega : ¬ IsRegularMono fOmega := by
  intro h
  let _ := epi_fOmega
  exact not_isIso_fOmega (isIso_of_regularMono_of_epi _ (IsRegularMono.getStruct _))

section FilteredDiagrams

variable {J : Type} [SmallCategory J] (D : J ⥤ TwoChainObj)

private def UnboundedIndices : Prop :=
  ∀ k : ℕ, ∃ j, (k : WithTop ℕ) < (D.obj j).idx

private lemma cocone_idx_eq_top (hD : UnboundedIndices D) (c : Cocone D) :
    c.pt.idx = ⊤ := by
  apply idx_eq_top_of_unbounded
  intro k
  obtain ⟨j, hj⟩ := hD k
  exact hj.trans_le (hom_idx_le (c.ι.app j))

private lemma exists_high_successor [IsFilteredOrEmpty J] (hD : UnboundedIndices D)
    (j : J) (k : ℕ) : ∃ (l : J) (_ : j ⟶ l), (k : WithTop ℕ) < (D.obj l).idx := by
  obtain ⟨i, hi⟩ := hD k
  exact ⟨IsFiltered.max j i, IsFiltered.leftToMax j i,
    hi.trans_le (hom_idx_le (D.map (IsFiltered.rightToMax j i)))⟩

private lemma unbounded_under [IsFilteredOrEmpty J] (hD : UnboundedIndices D) (d : J) :
    UnboundedIndices (Under.forget d ⋙ D) := by
  intro k
  obtain ⟨j, f, hj⟩ := exists_high_successor D hD d k
  exact ⟨Under.mk f, hj⟩

/-- A cocone on an unbounded, all-star diagram has only star legs. -/
private lemma allStar_cocone_leg [IsFilteredOrEmpty J] (hD : UnboundedIndices D)
    (hB : ∀ j, (D.obj j).isB) (hstar : ∀ {i j} (f : i ⟶ j), (D.map f).label = none)
    (c : Cocone D) (j : J) : (c.ι.app j).label = none := by
  cases h : (c.ι.app j).label with
  | none => rfl
  | some k =>
    obtain ⟨l, f, hl⟩ := exists_high_successor D hD j k
    have he := congrArg TwoChainHom.label (c.w f)
    rw [label_comp _ _ (hB j), hstar f] at he
    have hk : (c.ι.app l).label = some k := he.trans h
    exact (not_le_of_gt hl (label_bounds hk).1).elim

private def allStarCocone (hB : ∀ j, (D.obj j).isB)
    (hstar : ∀ {i j} (f : i ⟶ j), (D.map f).label = none) : Cocone D where
  pt := .B ⊤
  ι :=
    { app := fun j => star (hB j) trivial le_top
      naturality := by
        intro i j f
        apply label_injective
        change (D.map f ≫ star (Y := .B ⊤) (hB j) trivial le_top).label =
          (star (Y := .B ⊤) (hB i) trivial le_top ≫ 𝟙 _).label
        rw [Category.comp_id, label_comp _ _ (hB i), hstar f, label_star, label_star]
        rfl }

private def allStarIsColimit [IsFiltered J] (hD : UnboundedIndices D)
    (hB : ∀ j, (D.obj j).isB) (hstar : ∀ {i j} (f : i ⟶ j), (D.map f).label = none) :
    IsColimit (allStarCocone D hB hstar) where
  desc c := star (X := .B ⊤) trivial
    (let ⟨j⟩ := IsFiltered.nonempty (C := J)
     star_target (c.ι.app j) (hB j) (allStar_cocone_leg D hD hB hstar c j))
    (cocone_idx_eq_top D hD c).ge
  fac c j := by
    apply label_injective
    change (star (X := D.obj j) (Y := .B ⊤) (hB j) trivial le_top ≫
      star (X := .B ⊤) trivial _ _).label = _
    rw [label_comp _ _ (hB j), label_star, label_star]
    exact (allStar_cocone_leg D hD hB hstar c j).symm
  uniq c m _ := hom_eq_of_idx_eq (X := .B ⊤) (cocone_idx_eq_top D hD c).symm _ _

private abbrev HasNumericalTransition (j : J) : Prop :=
  ∃ (l : J) (f : j ⟶ l) (k : ℕ), (D.map f).label = some k

private lemma numerical_transition_unique [IsFilteredOrEmpty J]
    {i j l : J} {f : i ⟶ j} {g : i ⟶ l} {k k' : ℕ}
    (hB : (D.obj i).isB) (hf : (D.map f).label = some k)
    (hg : (D.map g).label = some k') : k = k' := by
  obtain ⟨t, u, v, huv⟩ := IsFiltered.span f g
  have he := congrArg (fun a : i ⟶ t => (D.map a).label) huv
  simp only [D.map_comp, label_comp _ _ hB, hf, hg, Option.or, Option.some.injEq] at he
  exact he

private noncomputable def numericalLeg
    (hD : ∀ j, (D.obj j).isB → HasNumericalTransition D j) (j : J) :
    D.obj j ⟶ TwoChainObj.A ⊤ := by
  classical
  exact if hB : (D.obj j).isB then
    let h := (hD j hB).choose_spec.choose_spec
    numerical hB h.choose (label_bounds h.choose_spec).1 (WithTop.coe_lt_top _)
  else fromNonB hB le_top

private lemma numericalLeg_label [IsFilteredOrEmpty J]
    (hD : ∀ j, (D.obj j).isB → HasNumericalTransition D j)
    {i j : J} {f : i ⟶ j} {k : ℕ} (hB : (D.obj i).isB)
    (hf : (D.map f).label = some k) : (numericalLeg D hD i).label = some k := by
  have hu := numerical_transition_unique D hB (hD i hB).choose_spec.choose_spec.choose_spec hf
  unfold numericalLeg
  rw [dite_eq_left hB, label_numerical, hu]

private noncomputable def numericalCocone [IsFilteredOrEmpty J]
    (hD : ∀ j, (D.obj j).isB → HasNumericalTransition D j) : Cocone D where
  pt := .A ⊤
  ι :=
    { app := numericalLeg D hD
      naturality := by
        intro i j f
        apply label_injective
        change (D.map f ≫ numericalLeg D hD j).label =
          (numericalLeg D hD i ≫ 𝟙 _).label
        rw [Category.comp_id]
        by_cases hi : (D.obj i).isB
        · rw [label_comp _ _ hi]
          cases hf : (D.map f).label with
          | some k => exact (numericalLeg_label D hD hi hf).symm
          | none =>
            have hj := star_target (D.map f) hi hf
            obtain ⟨l, g, k, hg⟩ := hD j hj
            rw [show none.or (numericalLeg D hD j).label = (numericalLeg D hD j).label by rfl,
              numericalLeg_label D hD hj hg]
            exact (numericalLeg_label D hD hi (f := f ≫ g) (by
              rw [D.map_comp, label_comp _ _ hi, hf, hg]
              rfl)).symm
        · rw [label_of_not_isB hi, label_of_not_isB hi] }

private noncomputable def numericalIsColimit [IsFilteredOrEmpty J] (hu : UnboundedIndices D)
    (hD : ∀ j, (D.obj j).isB → HasNumericalTransition D j) :
    IsColimit (numericalCocone D hD) where
  desc c := fromNonB (X := .A ⊤) (by simp) (cocone_idx_eq_top D hu c).ge
  fac c i := by
    apply label_injective
    change (numericalLeg D hD i ≫ _).label = (c.ι.app i).label
    by_cases hi : (D.obj i).isB
    · obtain ⟨j, f, k, hf⟩ := hD i hi
      have he := congrArg TwoChainHom.label (c.w f)
      rw [label_comp _ _ hi, hf] at he
      rw [label_comp _ _ hi, numericalLeg_label D hD hi hf]
      exact he
    · rw [label_of_not_isB hi, label_of_not_isB hi]
  uniq c m _ := hom_eq_of_idx_eq (X := .A ⊤) (cocone_idx_eq_top D hu c).symm _ _

private lemma exists_coe_of_ne_top {x : WithTop ℕ} (hx : x ≠ ⊤) :
    ∃ n : ℕ, x = n := by
  cases x with
  | top => exact (hx rfl).elim
  | coe n => exact ⟨n, rfl⟩

private lemma label_of_comp_none {X Y Z : TwoChainObj} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hX : X.isB) (h : (f ≫ g).label = none) : f.label = none := by
  rw [label_comp _ _ hX] at h
  cases hf : f.label with
  | none => rfl
  | some k => simp only [hf, Option.or, Option.some_ne_none] at h

private lemma label_of_comp_at_high {X Y Z : TwoChainObj} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hX : X.isB) {k : ℕ} (hk : (k : WithTop ℕ) < Y.idx)
    (h : (f ≫ g).label = some k) : f.label = some k := by
  rw [label_comp _ _ hX] at h
  cases hf : f.label with
  | none =>
    rw [hf] at h
    exact (not_le_of_gt hk (label_bounds (f := g) h).1).elim
  | some l => simpa only [hf, Option.or] using h

/-- For a finite source, numerical labels factor at sufficiently high stages and become
equal there if their images agree. A star into the colimit uses a star leg in the diagram. -/
private lemma preserves_unbounded [IsFiltered J] (hD : UnboundedIndices D)
    {c : Cocone D} (hc : IsColimit c)
    (hstar : c.pt.isB → ∃ j, (D.obj j).isB ∧ (c.ι.app j).label = none)
    (X : TwoChainObj) (hX : X.idx ≠ ⊤) : PreservesColimit D (coyoneda.obj (Opposite.op X)) := by
  apply preservesColimit_of_preserves_colimit_cocone hc
  refine Types.FilteredColimit.isColimitOf' _ ((coyoneda.obj (Opposite.op X)).mapCocone c) ?_ ?_
  · intro a
    change X ⟶ c.pt at a
    obtain ⟨n, hn⟩ := exists_coe_of_ne_top hX
    by_cases hB : X.isB
    · cases ha : a.label with
      | some k =>
        obtain ⟨j, hj⟩ := hD k
        let f := numerical hB k (label_bounds ha).1 hj
        refine ⟨j, f, label_injective ?_⟩
        change a.label = (f ≫ c.ι.app j).label
        rw [ha, label_comp _ _ hB]
        simp only [f, label_numerical, Option.or]
      | none =>
        obtain ⟨i, hi, hleg⟩ := hstar (star_target a hB ha)
        obtain ⟨j, u, hj⟩ := exists_high_successor D hD i n
        have he := congrArg TwoChainHom.label (c.w u)
        rw [label_comp _ _ hi, hleg] at he
        have hu := label_of_comp_none (D.map u) (c.ι.app j) hi
          ((congrArg TwoChainHom.label (c.w u)).trans hleg)
        have hjB := star_target (D.map u) hi hu
        have hjleg : (c.ι.app j).label = none := by
          rw [hu] at he
          exact he
        let f := star hB hjB (hn ▸ hj.le)
        refine ⟨j, f, label_injective ?_⟩
        change a.label = (f ≫ c.ι.app j).label
        rw [ha, label_comp _ _ hB]
        simp only [f, label_star, hjleg, Option.or]
    · obtain ⟨j, hj⟩ := hD n
      let f := fromNonB hB (hn ▸ hj.le)
      refine ⟨j, f, label_injective ?_⟩
      change a.label = (f ≫ c.ι.app j).label
      rw [label_of_not_isB hB, label_of_not_isB hB]
  · intro i a b e
    change X ⟶ D.obj i at a b
    change a ≫ c.ι.app i = b ≫ c.ι.app i at e
    have he := congrArg TwoChainHom.label e
    by_cases hB : X.isB
    · cases h : (a ≫ c.ι.app i).label with
      | none =>
        have hab := label_injective ((label_of_comp_none a _ hB h).trans
          (label_of_comp_none b _ hB (he.symm.trans h)).symm)
        exact ⟨i, 𝟙 i, congrArg _ hab⟩
      | some k =>
        obtain ⟨j, f, hj⟩ := exists_high_successor D hD i k
        refine ⟨j, f, label_injective ?_⟩
        change (a ≫ D.map f).label = (b ≫ D.map f).label
        have ha : ((a ≫ D.map f) ≫ c.ι.app j).label = some k := by
          rwa [Category.assoc, c.w]
        have hb : ((b ≫ D.map f) ≫ c.ι.app j).label = some k := by
          rw [Category.assoc, c.w, ← e]
          exact h
        exact (label_of_comp_at_high _ _ hB hj ha).trans
          (label_of_comp_at_high _ _ hB hj hb).symm
    · have hab := label_injective ((label_of_not_isB hB a).trans (label_of_not_isB hB b).symm)
      exact ⟨i, 𝟙 i, congrArg _ hab⟩

private lemma exists_max_idx_of_bound [IsFiltered J] (n : ℕ)
    (hn : ∀ j, (D.obj j).idx ≤ (n : WithTop ℕ)) : ∃ d, ∀ j, (D.obj j).idx ≤ (D.obj d).idx := by
  induction n with
  | zero =>
    obtain ⟨d⟩ := IsFiltered.nonempty (C := J)
    exact ⟨d, fun j => (hn j).trans (show (0 : WithTop ℕ) ≤ (D.obj d).idx from bot_le)⟩
  | succ n ih =>
    by_cases h : ∃ d, (D.obj d).idx = (n.succ : WithTop ℕ)
    · obtain ⟨d, hd⟩ := h
      exact ⟨d, fun j => hd ▸ hn j⟩
    · apply ih
      intro j
      have hj := lt_of_le_of_ne (hn j) (fun hj => h ⟨j, hj⟩)
      obtain ⟨k, hk⟩ := exists_coe_of_ne_top (ne_top_of_lt hj)
      rw [hk] at hj ⊢
      exact WithTop.coe_le_coe.mpr (Nat.le_of_lt_succ (WithTop.coe_lt_coe.mp hj))

private lemma obj_eq_of_idx_eq {X Y : TwoChainObj} (hi : X.idx = Y.idx)
    (hB : X.isB ↔ Y.isB) : X = Y := by
  cases X <;> cases Y <;> simp_all [TwoChainObj.isB]

/-- At an attained maximum, choose a B-stage if one exists at that index. -/
private lemma exists_stable_stage [IsFiltered J] {d : J}
    (hd : ∀ j, (D.obj j).idx ≤ (D.obj d).idx) :
    ∃ i, ∀ {j} (_ : i ⟶ j), D.obj j = D.obj i := by
  by_cases h : ∃ i, (D.obj i).idx = (D.obj d).idx ∧ (D.obj i).isB
  · obtain ⟨i, hi, hB⟩ := h
    refine ⟨i, ?_⟩
    intro j f
    have he := le_antisymm ((hd j).trans hi.ge) (hom_idx_le (D.map f))
    have hjB := star_target (D.map f) hB (label_none_of_idx_eq _ he.symm)
    exact obj_eq_of_idx_eq he (iff_of_true hjB hB)
  · refine ⟨d, ?_⟩
    intro j f
    have he := le_antisymm (hd j) (hom_idx_le (D.map f))
    exact obj_eq_of_idx_eq he (iff_of_false (fun hjB => h ⟨j, he, hjB⟩)
      (fun hdB => h ⟨d, rfl, hdB⟩))

/-- A cocone of isomorphisms over a filtered category is colimiting. -/
private noncomputable def isColimitOfIsoLegs {C : Type*} [Category* C] [IsFiltered J]
    {F : J ⥤ C} (c : Cocone F) (h : ∀ j, IsIso (c.ι.app j)) : IsColimit c := by
  let d : J := Classical.choice (IsFiltered.nonempty (C := J))
  refine
    { desc := fun s => inv (c.ι.app d) ≫ s.ι.app d
      fac := ?_
      uniq := ?_ }
  · intro s j
    have compat {i k : J} (a : i ⟶ k) :
        inv (c.ι.app i) ≫ s.ι.app i = inv (c.ι.app k) ≫ s.ι.app k := by
      apply (cancel_epi (c.ι.app i)).mp
      rw [IsIso.hom_inv_id_assoc, ← c.w a, Category.assoc, IsIso.hom_inv_id_assoc, s.w]
    rw [compat (IsFiltered.leftToMax d j), ← compat (IsFiltered.rightToMax d j),
      IsIso.hom_inv_id_assoc]
  · intro s m hm
    apply (cancel_epi (c.ι.app d)).mp
    rw [IsIso.hom_inv_id_assoc]
    exact hm d

private lemma colimits_of_stable_stage [IsFiltered J] {d : J}
    (hd : ∀ {j} (_ : d ⟶ j), D.obj j = D.obj d) :
    HasColimit D ∧ ∀ X : TwoChainObj, PreservesColimit D (coyoneda.obj (Opposite.op X)) := by
  let E := Under.forget d ⋙ D
  let c : Cocone E :=
    { pt := D.obj d
      ι :=
        { app := fun j => eqToHom (hd j.hom)
          naturality := by
            intro i j f
            change E.map f ≫ eqToHom (hd j.hom) = _
            apply hom_eq_of_idx_eq
            exact congrArg TwoChainObj.idx (hd i.hom) } }
  have h (j : Under d) : IsIso (c.ι.app j) :=
    inferInstanceAs (IsIso (eqToHom (hd j.hom)))
  have hc := isColimitOfIsoLegs c h
  let _ : HasColimit E := ⟨_, hc⟩
  refine ⟨Functor.Final.hasColimit_of_comp (Under.forget d), fun X => ?_⟩
  let F := coyoneda.obj (Opposite.op X)
  let _ : PreservesColimit E F := preservesColimit_of_preserves_colimit_cocone hc
    (isColimitOfIsoLegs (F.mapCocone c) (fun j => F.map_isIso (c.ι.app j)))
  exact Functor.Final.preservesColimit_of_comp (Under.forget d)

private lemma filtered_colimits_and_preservation [IsFiltered J] :
    HasColimit D ∧ ∀ X : TwoChainObj, X.idx ≠ ⊤ →
      PreservesColimit D (coyoneda.obj (Opposite.op X)) := by
  classical
  by_cases hm : ∃ d, ∀ j, (D.obj j).idx ≤ (D.obj d).idx
  · obtain ⟨d, hd⟩ := hm
    obtain ⟨i, hi⟩ := exists_stable_stage D hd
    obtain ⟨hc, hpres⟩ := colimits_of_stable_stage D (d := i) hi
    exact ⟨hc, fun X _ => hpres X⟩
  have hu : UnboundedIndices D := by
    intro k
    by_contra! h
    exact hm (exists_max_idx_of_bound D k h)
  by_cases hn : ∀ j, (D.obj j).isB → HasNumericalTransition D j
  · let hc := numericalIsColimit D hu hn
    exact ⟨⟨_, hc⟩, preserves_unbounded D hu hc (fun h => False.elim h)⟩
  · push Not at hn
    obtain ⟨d, hd, hs⟩ := hn
    have hs' {j : J} (f : d ⟶ j) : (D.map f).label = none := by
      cases h : (D.map f).label with
      | none => rfl
      | some k => exact (hs j f k h).elim
    let E := Under.forget d ⋙ D
    have hB (j : Under d) : (E.obj j).isB := star_target (D.map j.hom) hd (hs' j.hom)
    have hstar {i j : Under d} (f : i ⟶ j) : (E.map f).label = none := by
      have e : D.map i.hom ≫ E.map f = D.map j.hom := by
        change D.map i.hom ≫ D.map f.right = _
        rw [← D.map_comp, Under.w f]
      have he := congrArg TwoChainHom.label e
      rw [label_comp _ _ hd, hs' i.hom, hs' j.hom] at he
      exact he
    have hu' : UnboundedIndices E := unbounded_under D hu d
    let hc := allStarIsColimit E hu' hB hstar
    let _ : HasColimit E := ⟨_, hc⟩
    refine ⟨Functor.Final.hasColimit_of_comp (Under.forget d), fun X hX => ?_⟩
    let _ : PreservesColimit E (coyoneda.obj (Opposite.op X)) :=
      preserves_unbounded E hu' hc (fun _ => ⟨Under.mk (𝟙 d), hB _, label_star _ _ _⟩) X hX
    exact Functor.Final.preservesColimit_of_comp (Under.forget d)

end FilteredDiagrams

instance hasFilteredColimits_twoChainObj : HasFilteredColimitsOfSize.{0, 0} TwoChainObj where
  HasColimitsOfShape _ _ _ := ⟨fun D => (filtered_colimits_and_preservation D).1⟩

private lemma isFinitelyPresentable_of_idx_ne_top (X : TwoChainObj) (hX : X.idx ≠ ⊤) :
    IsFinitelyPresentable.{0} X :=
  isFinitelyPresentable_iff_preservesFilteredColimitsOfSize.mpr
    ⟨fun _ _ _ => ⟨fun {D} => (filtered_colimits_and_preservation D).2 X hX⟩⟩

lemma isFinitelyPresentable_A (n : ℕ) : IsFinitelyPresentable.{0} (TwoChainObj.A n) :=
  isFinitelyPresentable_of_idx_ne_top _ WithTop.coe_ne_top

lemma isFinitelyPresentable_B (n : ℕ) : IsFinitelyPresentable.{0} (TwoChainObj.B n) :=
  isFinitelyPresentable_of_idx_ne_top _ WithTop.coe_ne_top

private def chainA : ℕ ⥤ TwoChainObj where
  obj n := .A n
  map f := .aToA (WithTop.coe_le_coe.mpr (leOfHom f))
  map_id _ := rfl
  map_comp _ _ := rfl

private def chainB : ℕ ⥤ TwoChainObj where
  obj n := .B n
  map f := .bToBStar (WithTop.coe_le_coe.mpr (leOfHom f))
  map_id _ := rfl
  map_comp _ _ := rfl

private noncomputable def presentationA : ColimitPresentation ℕ (TwoChainObj.A ⊤) where
  diag := chainA
  ι := (numericalCocone chainA (fun _ h => False.elim h)).ι
  isColimit := numericalIsColimit chainA
    (fun k => ⟨k + 1, WithTop.coe_lt_coe.mpr (Nat.lt_succ_self k)⟩)
    (fun _ h => False.elim h)

private def presentationB : ColimitPresentation ℕ (TwoChainObj.B ⊤) where
  diag := chainB
  ι := (allStarCocone chainB (fun _ => trivial) (fun _ => rfl)).ι
  isColimit := allStarIsColimit chainB
    (fun k => ⟨k + 1, WithTop.coe_lt_coe.mpr (Nat.lt_succ_self k)⟩)
    (fun _ => trivial) (fun _ => rfl)

private lemma not_finitelyPresentable_of_presentation {X : TwoChainObj}
    (hX : X.idx = ⊤) (p : ColimitPresentation ℕ X) (hp : ∀ n, (p.diag.obj n).idx ≠ ⊤) :
    ¬ IsFinitelyPresentable.{0} X := by
  intro h
  obtain ⟨n, f, _⟩ := IsFinitelyPresentable.exists_hom_of_isColimit p.isColimit (𝟙 X)
  exact hp n (top_le_iff.mp (hX ▸ hom_idx_le f))

lemma not_isFinitelyPresentable_A_top : ¬ IsFinitelyPresentable.{0} (TwoChainObj.A ⊤) :=
  not_finitelyPresentable_of_presentation rfl presentationA (fun _ => WithTop.coe_ne_top)

lemma not_isFinitelyPresentable_B_top : ¬ IsFinitelyPresentable.{0} (TwoChainObj.B ⊤) :=
  not_finitelyPresentable_of_presentation rfl presentationB (fun _ => WithTop.coe_ne_top)

private lemma idx_ne_top_of_isFinitelyPresentable {X : TwoChainObj}
    (hX : IsFinitelyPresentable.{0} X) : X.idx ≠ ⊤ := by
  intro h
  cases X with
  | A i =>
    change i = ⊤ at h
    subst i
    exact not_isFinitelyPresentable_A_top hX
  | B i =>
    change i = ⊤ at h
    subst i
    exact not_isFinitelyPresentable_B_top hX

instance isFinitelyAccessible_twoChainObj : IsFinitelyAccessibleCategory.{0} TwoChainObj where
  toHasCardinalFilteredColimits :=
    HasCardinalFilteredColimits_iff_hasFilteredColimitsOfSize.mpr inferInstance
  toHasCardinalFilteredGenerator := by
    let P := ObjectProperty.isFinitelyPresentable.{0} TwoChainObj
    apply ObjectProperty.IsCardinalFilteredGenerator.hasCardinalFilteredGenerator (P := P)
    refine ⟨fun _ h => h, fun X => ?_⟩
    by_cases h : X.idx = ⊤
    · refine ⟨ℕ, inferInstance, (isCardinalFiltered_aleph0_iff ℕ).mpr inferInstance, ?_⟩
      cases X with
      | A i =>
        change i = ⊤ at h
        subst i
        exact ⟨⟨presentationA, isFinitelyPresentable_A⟩⟩
      | B i =>
        change i = ⊤ at h
        subst i
        exact ⟨⟨presentationB, isFinitelyPresentable_B⟩⟩
    · exact ⟨PUnit, inferInstance, (isCardinalFiltered_aleph0_iff PUnit).mpr inferInstance,
        ⟨⟨ColimitPresentation.self X, fun _ => isFinitelyPresentable_of_idx_ne_top X h⟩⟩⟩

private def finiteToATop {X : TwoChainObj} (hX : X.idx ≠ ⊤) : X ⟶ TwoChainObj.A ⊤ :=
  match X with
  | .A _ => .aToA le_top
  | .B (.some n) => .bToA n le_rfl (WithTop.coe_lt_top n)
  | .B ⊤ => False.elim (hX rfl)

/-- The numerical label in a lifting square is already available at finite stages. -/
lemma isCardinalPure_fOmega : IsCardinalPure (ℵ₀ : Cardinal.{0}) fOmega := by
  constructor
  intro P Q g u v _ hQ sq
  let t := finiteToATop (idx_ne_top_of_isFinitelyPresentable hQ)
  by_cases hP : P.isB
  · have h := congrArg TwoChainHom.label sq.w
    rw [label_comp _ _ hP, label_comp _ _ hP, show fOmega.label = none from rfl,
      Option.or_none] at h
    cases hg : g.label with
    | some k =>
      refine ⟨t, label_injective ?_⟩
      rw [label_comp _ _ hP, hg]
      simpa only [hg, Option.or] using h
    | none =>
      have hQB := star_target g hP hg
      have hv : v.label = u.label := by simpa only [hg, Option.or] using h
      cases hu : u.label with
      | none => exact False.elim (star_target u hP hu)
      | some k =>
        let t' : Q ⟶ TwoChainObj.A ⊤ :=
          numerical hQB k (label_bounds (hv.trans hu)).1 (WithTop.coe_lt_top k)
        refine ⟨t', label_injective ?_⟩
        rw [label_comp _ _ hP, hg, hu]
        simp only [t', label_numerical, Option.or]
  · exact ⟨t, label_injective ((label_of_not_isB hP _).trans (label_of_not_isB hP u).symm)⟩

/-- Main theorem matching `LPAC.Challenges.Problem12.problem12_main`. -/
theorem problem12_main :
    ∃ (K : Type 0) (_ : SmallCategory K) (_ : IsFinitelyAccessibleCategory.{0} K)
      (X Y : K) (f : X ⟶ Y),
      IsCardinalPure (ℵ₀ : Cardinal.{0}) f ∧
      Epi f ∧
      ¬ IsIso f ∧
      ¬ IsRegularMono f := by
  exact ⟨TwoChainObj, inferInstance, inferInstance, .A ⊤, .B ⊤, fOmega,
    isCardinalPure_fOmega, epi_fOmega, not_isIso_fOmega, not_isRegularMono_fOmega⟩

end LPAC.Problem12
