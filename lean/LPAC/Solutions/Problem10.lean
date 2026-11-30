import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.Dense
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda
import Mathlib.CategoryTheory.Functor.KanExtension.DenseIff
import Mathlib.CategoryTheory.Functor.KanExtension.DenseAtYoneda
import Mathlib.CategoryTheory.Monad.Limits
import Mathlib.CategoryTheory.Adjunction.Comma
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.Shapes.WideEqualizers
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape
import Mathlib.CategoryTheory.ObjectProperty.Local
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Yoneda
import LPAC.Defs.Injectivity

open CategoryTheory CategoryTheory.Limits CategoryTheory.Presheaf Opposite LPAC.Defs

namespace LPAC.Problem10

/-!
# Problem X: Equalizer-closed injectivity classes vs right orthogonality classes (`Theorem X.1.1`)

1. Forward (`WVP_Cat → P10`):
   Every injectivity class `C = Inj(W)` is replete and closed under all small products
   (`Discrete J`); combined with equalizer closure (`WalkingParallelPair`), `C` is closed under
   all small limits (`J : Type 0`), hence reflective by hypothesis (`C.ι.IsRightAdjoint`).
   By `Lemma III.4.1(1)` (reflections and right orthogonality), `C = {η_Y}⊥ = W_units.isLocal`.

2. Converse (`P10 → every right orthogonality class in every locally presentable category is
   reflective`):
   Suppose `K₀` is locally presentable and `A = W₀.isLocal` is NOT reflective (`¬ A.ι.IsRightAdjoint`),
   so some `X₀ : K₀` has no `A`-reflection.
   - Present `K₀` as a full reflective subcategory `L₀ ⊣ N₀` of a presheaf category
     `P₀ = D₀ᵒᵖ ⥤ Type 0` (just like `Problem01Upper.lean`!).
     By `Lemma III.4.1(2)`, the replete essential image `A' ⊆ P₀` of `A` is a right orthogonality
     class `S'⊥` in `P₀`, and `N₀.obj X₀` has no `A'`-reflection!
   - Embed `Under (N₀.obj X₀)` into a presheaf category `P = D₁ᵒᵖ ⥤ Type 0` using the 5-line
     augmented small category `D₁ := Option D₀` (`none = ⋆`, `some d = d`), with:
     `Hom(some a, some b) = Hom_{D₀}(a, b)`, `Hom(none, none) = PUnit`,
     `Hom(some d, none) = (N₀.obj X₀).obj (op d)` (composition via `(N₀.obj X₀).map`),
     `Hom(none, some d) = PEmpty`!
     Then `{F : D₁ᵒᵖ ⥤ Type 0 | Nonempty (Unique (F.obj (op none)))} ≃ Under (N₀.obj X₀)` is
     the right orthogonality class of `{∅ ⟶ y(none), y(none) ⨿ y(none) ⟶ y(none)}`!
     Adding `{ι_! s | s ∈ S'}` (where `ι_! : P₀ ⥤ P` extends a `D₀`-presheaf by `∅` at `none`)
     defines a right orthogonality class `E = S_E⊥ ⊆ P = D₁ᵒᵖ ⥤ Type 0` equivalent to
     `(N₀.obj X₀ ↓ A')`!
   - Since `N₀.obj X₀` has no `A'`-reflection, `E` has no initial object, hence NO weakly
     initial object (Freyd's initial-object lemma: if `R ∈ E` were weakly initial, the equalizer
     of all endomorphisms `R ⟶ R` would be initial in `E`!). Thus `∀ R ∈ E, ∃ Q ∈ E, IsEmpty (R ⟶ Q)`.
   - Now build the presheaf category `K := D₂ᵒᵖ ⥤ Type 0` of indexed families
     `Y = (I_Y, (P_i^Y)_{i ∈ I_Y}, (q_{ij}^Y : Q_{ij}^Y ⟶ P_i^Y))` (where `D₂` is a small
     category with sort `Idx`, sorts `P d`, `Q d` for `d : D₁`, and morphisms representing
     `P_d → Idx`, `Q_d → P_d`, `Q_d → Idx`, and `D₁`-restrictions — so `K = D₂ᵒᵖ ⥤ Type 0` is
     automatically `IsLocallyPresentable.{0}` by Mathlib's `Presentable.Presheaf`!!),
     define `O` and `C = {Y ∈ O | Nonempty I_Y}` exactly as in `latex/chapters/10.tex`
     Section X.3, and prove `Lemma X.3.1` (`O` is a right orthogonality class, `C` is an
     injectivity class), `Lemma X.3.2` (distinguished index `j_Y` preserved by all morphisms,
     so `C` is closed under equalizers), and `Lemma X.3.3` (`∀ B, Nonempty I_B → ∃ Z ∈ C,
     ¬ Nonempty (Unique (B ⟶ Z))`), showing `0 ∉ C` passes every common orthogonality test of `C`!
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem bijective_iff_existsUnique {A B : Type*} (f : A → B) :
    Function.Bijective f ↔ ∀ b, ∃! a, f a = b := by
  constructor
  · intro h b
    obtain ⟨a, ha⟩ := h.2 b
    exact ⟨a, ha, fun a' ha' ↦ h.1 (ha'.trans ha.symm)⟩
  · intro h
    exact ⟨fun {a a'} e ↦ (h (f a')).unique e rfl, fun b ↦ (h b).exists⟩

private def unitTests {K A : Type*} [Category* K] [Category* A]
    {L : K ⥤ A} {N : A ⥤ K} (adj : L ⊣ N) : MorphismProperty K :=
  MorphismProperty.ofHoms adj.unit.app

private lemma local_to_unit {K A : Type*} [Category* K] [Category* A]
    {L : K ⥤ A} {N : A ⥤ K} (adj : L ⊣ N) (hN : N.FullyFaithful)
    (T : A) : (unitTests adj).isLocal (N.obj T) := by
  rintro U V f ⟨X⟩
  let e := hN.homEquiv (X := L.obj X) (Y := T)
  have hw : (fun g : N.obj (L.obj X) ⟶ N.obj T ↦ adj.unit.app X ≫ g) =
      (adj.homEquiv X T) ∘ e.symm := by
    funext g
    change _ = adj.homEquiv X T (e.symm g)
    rw [Adjunction.homEquiv_unit]
    exact congrArg (adj.unit.app X ≫ ·) (e.apply_symm_apply g).symm
  exact hw.symm ▸ (adj.homEquiv X T).bijective.comp e.symm.bijective

private lemma unit_isIso_of_local {K A : Type*} [Category* K] [Category* A]
    {L : K ⥤ A} {N : A ⥤ K} (adj : L ⊣ N) (hN : N.FullyFaithful)
    {X : K} (hX : (unitTests adj).isLocal X) : IsIso (adj.unit.app X) := by
  let η := adj.unit.app X
  have hη : unitTests adj η := ⟨X⟩
  obtain ⟨r, (hr : η ≫ r = 𝟙 X)⟩ := (hX η hη).2 (𝟙 X)
  have h' : r ≫ η = 𝟙 _ := (local_to_unit adj hN (L.obj X) η hη).1 (by
    change η ≫ r ≫ η = η ≫ 𝟙 _
    simp [← Category.assoc, hr])
  exact ⟨⟨r, hr, h'⟩⟩

private lemma inj_iso {K : Type*} [Category* K] (W : MorphismProperty K) :
    (isInjectiveClass W).IsClosedUnderIsomorphisms where
  of_iso e h _ _ f hf a := by
    obtain ⟨b, (hb : f ≫ b = a ≫ e.inv)⟩ := h f hf (a ≫ e.inv)
    refine ⟨b ≫ e.hom, ?_⟩
    change f ≫ b ≫ e.hom = a
    rw [← Category.assoc, hb, Category.assoc]
    simp

private lemma inj_products {K : Type*} [Category* K] (W : MorphismProperty K)
    (J : Type*) : (isInjectiveClass W).IsClosedUnderLimitsOfShape (Discrete J) where
  limitsOfShape_le := by
    rintro Z ⟨p⟩ A B f hf a
    classical
    choose b hb using fun j ↦ p.prop_diag_obj j f hf (a ≫ p.π.app j)
    let c : Cone p.diag :=
      ⟨B, { app := b, naturality := fun ⟨j⟩ ⟨k⟩ u ↦ by
              obtain rfl := Discrete.eq_of_hom u
              simp [Subsingleton.elim u (𝟙 _)] }⟩
    exact ⟨p.isLimit.lift c, p.isLimit.hom_ext (fun j ↦ by
      simpa only [Category.assoc, p.isLimit.fac] using hb j)⟩

private lemma closed_equalizer {K : Type*} [Category* K] [HasEqualizers K]
    (C : ObjectProperty K) [C.IsClosedUnderLimitsOfShape WalkingParallelPair]
    {X Y : K} (hX : C X) (hY : C Y) (f g : X ⟶ Y) : C (equalizer f g) :=
  C.prop_limit (parallelPair f g) (fun j ↦ by cases j <;> assumption)

private lemma inj_limits {K : Type 1} [Category.{0} K] [HasLimitsOfSize.{0, 0} K]
    (W : MorphismProperty K)
    [(isInjectiveClass W).IsClosedUnderLimitsOfShape WalkingParallelPair]
    (J : Type) [SmallCategory J] : (isInjectiveClass W).IsClosedUnderLimitsOfShape J := by
  let C := isInjectiveClass W
  let := inj_iso W
  let (I : Type) := inj_products W I
  refine ObjectProperty.IsClosedUnderLimitsOfShape.mk' ?_
  rintro _ ⟨F, hF⟩
  let c := limitConeOfEqualizerAndProduct F
  apply C.prop_of_iso (c.isLimit.conePointUniqueUpToIso (limit.isLimit F))
  change C (equalizer _ _)
  apply closed_equalizer
  · exact C.prop_pi F.obj hF
  · exact C.prop_pi (fun (f : Σ p : J × J, p.1 ⟶ p.2) ↦ F.obj f.1.2)
      (fun f ↦ hF f.1.2)

private lemma reflective_isLocal {K : Type*} [Category* K] (C : ObjectProperty K)
    [C.IsClosedUnderIsomorphisms] [C.ι.IsRightAdjoint] :
    ∃ W : MorphismProperty K, C = W.isLocal := by
  let adj := Adjunction.ofIsRightAdjoint C.ι
  let ff := Functor.FullyFaithful.ofFullyFaithful C.ι
  refine ⟨unitTests adj, funext fun X ↦ propext ⟨fun h ↦ local_to_unit adj ff ⟨X, h⟩, ?_⟩⟩
  intro h
  let := unit_isIso_of_local adj ff h
  exact C.prop_of_iso (asIso (adj.unit.app X)).symm ((C.ι.leftAdjoint).obj X).2

private lemma exists_presheaf_presentation (K : Type 1) [Category.{0} K]
    [IsLocallyPresentable.{0} K] :
    ∃ (D : Type) (_ : SmallCategory D) (L : (Dᵒᵖ ⥤ Type) ⥤ K)
      (N : K ⥤ Dᵒᵖ ⥤ Type), Nonempty (L ⊣ N) ∧ Nonempty N.FullyFaithful := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{0} K
  let P := (isCardinalPresentable K κ).FullSubcategory
  let D := SmallModel.{0} P
  let A : D ⥤ K := (equivSmallModel P).inverse ⋙ (isCardinalPresentable K κ).ι
  have : A.IsDense :=
    (Functor.IsDense.comp_left_iff_of_isEquivalence _ _).2 inferInstance
  exact ⟨D, inferInstance, shrinkYoneda.{0}.leftKanExtension A,
    restrictedShrinkYoneda.{0} A,
    ⟨Presheaf.restrictedShrinkYonedaAdjunction (shrinkYoneda.{0}.leftKanExtensionUnit A)⟩,
    ⟨Functor.FullyFaithful.ofFullyFaithful _⟩⟩

private lemma local_map_iff {K P : Type*} [Category* K] [Category* P]
    (F : K ⥤ P) (ff : F.FullyFaithful) {A B Z : K} (f : A ⟶ B) :
    Function.Bijective (fun g : F.obj B ⟶ F.obj Z ↦ F.map f ≫ g) ↔
      Function.Bijective (fun g : B ⟶ Z ↦ f ≫ g) := by
  let eA := ff.homEquiv (X := A) (Y := Z)
  let eB := ff.homEquiv (X := B) (Y := Z)
  have e : (fun g : F.obj B ⟶ F.obj Z ↦ F.map f ≫ g) =
      eA ∘ ((fun g : B ⟶ Z ↦ f ≫ g) ∘ eB.symm) := by
    funext g
    change F.map f ≫ g = F.map (f ≫ eB.symm g)
    rw [F.map_comp]
    exact congrArg (F.map f ≫ ·) (eB.apply_symm_apply g).symm
  rw [e, Function.Bijective.of_comp_iff' eA.bijective _,
    Function.Bijective.of_comp_iff _ eB.symm.bijective]

private def mapTests {K P : Type*} [Category* K] [Category* P]
    (F : K ⥤ P) (W : MorphismProperty K) : MorphismProperty P :=
  fun {_ _} f ↦ ∃ (A B : K) (g : A ⟶ B), W g ∧ MorphismProperty.single (F.map g) f

private lemma local_image_iff {K P : Type*} [Category* K] [Category* P]
    {L : P ⥤ K} {N : K ⥤ P} (adj : L ⊣ N) (ff : N.FullyFaithful)
    (W : MorphismProperty K) (Y : P) :
    (unitTests adj ⊔ mapTests N W).isLocal Y ↔
      ∃ A : K, W.isLocal A ∧ Nonempty (N.obj A ≅ Y) := by
  constructor
  · intro h
    let := unit_isIso_of_local adj ff (fun _ _ f hf ↦ h f (Or.inl hf))
    let e := asIso (adj.unit.app Y)
    have h' := (unitTests adj ⊔ mapTests N W).isLocal.prop_of_iso e h
    exact ⟨L.obj Y, fun A B f hf ↦
      (local_map_iff N ff f).1 (h' (N.map f) (Or.inr ⟨A, B, f, hf, ⟨⟨⟩⟩⟩)),
      ⟨e.symm⟩⟩
  · rintro ⟨A, hA, ⟨e⟩⟩
    apply (unitTests adj ⊔ mapTests N W).isLocal.prop_of_iso e
    rintro U V f (hf | ⟨X, Z, g, hg, ⟨_⟩⟩)
    · exact local_to_unit adj ff A f hf
    · exact (local_map_iff N ff g).2 (hA g hg)

private lemma initial_from_weakly_initial {K : Type 1} [Category.{0} K]
    [HasLimitsOfSize.{0, 0} K] (S : MorphismProperty K)
    (R : K) (hR : S.isLocal R) (weak : ∀ Q, S.isLocal Q → Nonempty (R ⟶ Q)) :
    ∃ Q : S.isLocal.FullSubcategory, Nonempty (IsInitial Q) := by
  let f : (R ⟶ R) → (R ⟶ R) := id
  let : Nonempty (R ⟶ R) := ⟨𝟙 R⟩
  let E := wideEqualizer f
  let e : E ⟶ R := wideEqualizer.ι f
  have hE : S.isLocal E := S.isLocal.prop_limit (parallelFamily f)
    (fun j ↦ by cases j <;> exact hR)
  refine ⟨⟨E, hE⟩, ⟨IsInitial.ofUniqueHom
    (fun Q ↦ ObjectProperty.homMk (e ≫ (weak Q.obj Q.property).some)) ?_⟩⟩
  intro Q m
  apply S.isLocal.ι.map_injective
  generalize S.isLocal.ι.map m = u
  let v : E ⟶ Q.obj := e ≫ (weak Q.obj Q.property).some
  change u = v
  have hK := closed_equalizer S.isLocal hE Q.property u v
  obtain ⟨r⟩ := weak (equalizer u v) hK
  have he : (e ≫ r ≫ equalizer.ι u v) = 𝟙 E := (cancel_mono e).1 (by
    simpa [e, f] using wideEqualizer.condition f (r ≫ equalizer.ι u v ≫ e) (𝟙 R))
  calc
    u = (e ≫ r ≫ equalizer.ι u v) ≫ u := by rw [he, Category.id_comp]
    _ = (e ≫ r ≫ equalizer.ι u v) ≫ v := by simp only [Category.assoc, ← equalizer.condition u v]
    _ = v := by rw [he, Category.id_comp]

section Augmentation

variable {D : Type} [SmallCategory D]

private abbrev Presheaves (D : Type) [SmallCategory D] := Dᵒᵖ ⥤ Type

/-- Adjoin an object with incoming arrows given by the presheaf `X`. -/
private def Aug (_X : Presheaves D) := Option D

private abbrev augHom (X : Presheaves D) : Option D → Option D → Type
  | some a, some b => a ⟶ b
  | some a, none => X.obj (op a)
  | none, some _ => PEmpty
  | none, none => PUnit

private def augId (X : Presheaves D) : (a : Option D) → augHom X a a
  | none => PUnit.unit
  | some a => 𝟙 a

private def augComp (X : Presheaves D) :
    {a b c : Option D} → augHom X a b → augHom X b c → augHom X a c
  | some _, some _, some _, f, g => f ≫ g
  | some _, some _, none, f, x => X.map f.op x
  | some _, none, none, x, _ => x
  | none, none, none, _, _ => PUnit.unit
  | none, some _, _, f, _ => PEmpty.elim f
  | _, none, some _, _, g => PEmpty.elim g

private instance augCategory (X : Presheaves D) : SmallCategory (Aug X) where
  Hom := augHom X
  id := augId X
  comp := augComp X
  id_comp := by
    intro a b f
    cases a <;> cases b
    · cases f; rfl
    · exact PEmpty.elim f
    · change X.map (𝟙 _).op f = f
      rw [op_id, X.map_id]
      rfl
    · exact Category.id_comp f
  comp_id := by
    intro a b f
    cases a <;> cases b
    · cases f; rfl
    · exact PEmpty.elim f
    · rfl
    · exact Category.comp_id f
  assoc := by
    intro a b c d f g h
    change augHom X a b at f
    change augHom X b c at g
    change augHom X c d at h
    cases a <;> cases b <;> cases c <;> cases d <;>
      first
      | exact PEmpty.elim f
      | exact PEmpty.elim g
      | exact PEmpty.elim h
      | rfl
      | exact Category.assoc f g h
      | exact ConcreteCategory.congr_hom (X.map_comp g.op f.op) h

variable (X : Presheaves D)

private def augInclusion : D ⥤ Aug X where
  obj := some
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

private def augRestrict : Presheaves (Aug X) ⥤ Presheaves D :=
  (Functor.whiskeringLeft _ _ _).obj (augInclusion X).op

private def augStar : Aug X := none

private def augArrow {d : D} (x : X.obj (op d)) :
    (augInclusion X).obj d ⟶ augStar X := x

private def augExtendObj (F : Presheaves D) (T : Type)
    (a : T → (X ⟶ F)) : Presheaves (Aug X) where
  obj m := match unop m with
    | none => T
    | some d => F.obj (op d)
  map {m n} f := match m, n, f.unop with
    | ⟨none⟩, ⟨none⟩, _ => 𝟙 T
    | ⟨some d⟩, ⟨some e⟩, u => F.map (show op d ⟶ op e from u.op)
    | ⟨none⟩, ⟨some e⟩, x => ↾fun t ↦ (a t).app (op e) x
    | ⟨some _⟩, ⟨none⟩, u => ↾fun _ ↦ PEmpty.elim u
  map_id m := by
    rcases m with ⟨m⟩
    cases m
    · rfl
    · exact F.map_id _
  map_comp f g := by
    rename_i m n k
    rcases m with ⟨m⟩
    rcases n with ⟨n⟩
    rcases k with ⟨k⟩
    cases m <;> cases n <;> cases k <;>
      first
      | exact PEmpty.elim f.unop
      | exact PEmpty.elim g.unop
      | rfl
      | exact F.map_comp _ _
      | exact ConcreteCategory.hom_ext _ _ (fun t ↦
          (ConcreteCategory.congr_hom ((a t).naturality g.unop.op) f.unop))

private def augExtendMap {F G : Presheaves D} {T U : Type}
    {a : T → (X ⟶ F)} {b : U → (X ⟶ G)} (h : T → U) (f : F ⟶ G)
    (w : ∀ t, a t ≫ f = b (h t)) : augExtendObj X F T a ⟶ augExtendObj X G U b where
  app m := match m with
    | ⟨none⟩ => ↾h
    | ⟨some d⟩ => f.app (op d)
  naturality m n u := by
    rcases m with ⟨m⟩
    rcases n with ⟨n⟩
    cases m <;> cases n
    · rfl
    · rename_i d
      exact ConcreteCategory.hom_ext _ _ (fun t ↦
        ConcreteCategory.congr_hom (NatTrans.congr_app (w t) (op d)) u.unop)
    · exact PEmpty.elim u.unop
    · exact f.naturality _

private def augExtend : Presheaves D ⥤ Presheaves (Aug X) where
  obj F := augExtendObj X F PEmpty PEmpty.elim
  map f := augExtendMap X id f (fun t ↦ PEmpty.elim t)
  map_id F := by
    ext m x
    rcases m with ⟨m⟩
    cases m <;> rfl
  map_comp f g := by
    ext m x
    rcases m with ⟨m⟩
    cases m <;> rfl

private def augHomEquiv (F : Presheaves D) (Y : Presheaves (Aug X)) :
    ((augExtend X).obj F ⟶ Y) ≃ (F ⟶ (augRestrict X).obj Y) where
  toFun f := (augRestrict X).map f
  invFun g :=
    { app := fun m ↦ match m with
        | ⟨none⟩ => ↾PEmpty.elim
        | ⟨some d⟩ => g.app (op d)
      naturality := by
        intro m n u
        rcases m with ⟨m⟩
        rcases n with ⟨n⟩
        cases m <;> cases n
        · exact ConcreteCategory.hom_ext _ _ (fun t ↦ PEmpty.elim t)
        · exact ConcreteCategory.hom_ext _ _ (fun t ↦ PEmpty.elim t)
        · exact PEmpty.elim u.unop
        · exact g.naturality _ }
  left_inv f := by
    ext m x
    rcases m with ⟨m⟩
    cases m
    · exact PEmpty.elim x
    · rfl
  right_inv g := rfl

private def augAdj : augExtend X ⊣ augRestrict X :=
  Adjunction.mkOfHomEquiv
    { homEquiv := augHomEquiv X
      homEquiv_naturality_left_symm := by
        intro F G Y f g
        ext m x
        rcases m with ⟨m⟩
        cases m
        · exact PEmpty.elim x
        · rfl
      homEquiv_naturality_right := by
        intro F Y Z f g
        exact (augRestrict X).map_comp f g }

private def augSection (Y : Presheaves (Aug X)) (t : Y.obj (op none)) :
    X ⟶ (augRestrict X).obj Y where
  app d := ↾fun x ↦ Y.map (augArrow X x).op t
  naturality d e f := by
    rcases d with ⟨d⟩
    rcases e with ⟨e⟩
    apply ConcreteCategory.hom_ext
    intro x
    exact ConcreteCategory.congr_hom
      (Y.map_comp (augArrow X x).op ((augInclusion X).map f.unop).op) t

private theorem augSection_naturality {Y Z : Presheaves (Aug X)} (f : Y ⟶ Z)
    (t : Y.obj (op none)) :
    augSection X Y t ≫ (augRestrict X).map f = augSection X Z (f.app (op none) t) := by
  ext d x
  exact ConcreteCategory.congr_hom (f.naturality (augArrow X x).op) t

private def augPointTest : (⊥_ Presheaves (Aug X)) ⟶ yoneda.obj (augStar X) :=
  initial.to _

private lemma unique_iff_orthogonal_initial {K : Type*} [Category* K] [HasInitial K] (B Z : K) :
    Nonempty (Unique (B ⟶ Z)) ↔
      Function.Bijective (fun g : B ⟶ Z ↦ initial.to B ≫ g) := by
  rw [bijective_iff_existsUnique]
  constructor
  · rintro ⟨u⟩ f
    exact ⟨u.default, initial.hom_ext _ _, fun g _ ↦ u.uniq g⟩
  · intro h
    obtain ⟨g, _, hg⟩ := h (initial.to Z)
    exact ⟨⟨⟨g⟩, fun g' ↦ hg g' (initial.hom_ext _ _)⟩⟩

private lemma unique_congr {A B : Type*} (e : A ≃ B) :
    Nonempty (Unique A) ↔ Nonempty (Unique B) := by
  constructor
  · rintro ⟨u⟩
    exact ⟨⟨⟨e u.default⟩, fun b ↦ (e.apply_symm_apply b).symm.trans (congrArg e (u.uniq (e.symm b)))⟩⟩
  · rintro ⟨u⟩
    exact ⟨⟨⟨e.symm u.default⟩, fun a ↦
      (e.symm_apply_apply a).symm.trans (congrArg e.symm (u.uniq (e a)))⟩⟩

private def augFoldTest :
    yoneda.obj (augStar X) ⨿ yoneda.obj (augStar X) ⟶ yoneda.obj (augStar X) :=
  coprod.desc (𝟙 _) (𝟙 _)

private def augTests (S : MorphismProperty (Presheaves D)) :
    MorphismProperty (Presheaves (Aug X)) :=
  (MorphismProperty.single (augPointTest X) ⊔ MorphismProperty.single (augFoldTest X)) ⊔
    mapTests (augExtend X) S

private lemma augLocal_iff (S : MorphismProperty (Presheaves D)) (Y : Presheaves (Aug X)) :
    (augTests X S).isLocal Y ↔
      Nonempty (Unique (Y.obj (op none))) ∧ S.isLocal ((augRestrict X).obj Y) := by
  have hp := (unique_congr (yonedaEquiv (X := (augStar X)) (F := Y))).symm.trans
    (unique_iff_orthogonal_initial (yoneda.obj (augStar X)) Y)
  have hw {A B : Presheaves D} (w : A ⟶ B) :
      Function.Bijective (fun g : (augExtend X).obj B ⟶ Y ↦ (augExtend X).map w ≫ g) ↔
        Function.Bijective (fun g : B ⟶ (augRestrict X).obj Y ↦ w ≫ g) :=
    (augAdj X).map_comp_bijective_iff w Y
  constructor
  · intro h
    exact ⟨hp.2 (h (augPointTest X) (Or.inl (Or.inl ⟨⟨⟩⟩))), fun A B w hw' ↦
      (hw w).1 (h _ (Or.inr ⟨A, B, w, hw', ⟨⟨⟩⟩⟩))⟩
  · rintro ⟨h₁, h₂⟩
    have hu := (unique_congr (yonedaEquiv (X := augStar X) (F := Y))).2 h₁
    rintro A B w ((⟨⟨⟩⟩ | ⟨⟨⟩⟩) | ⟨U, V, v, hv, ⟨⟨⟩⟩⟩)
    · exact hp.1 h₁
    · obtain ⟨u⟩ := hu
      refine ⟨fun g h _ ↦ (u.uniq g).trans (u.uniq h).symm, fun k ↦ ⟨u.default, ?_⟩⟩
      apply coprod.hom_ext
      · simpa [augFoldTest] using (u.uniq (coprod.inl ≫ k)).symm
      · simpa [augFoldTest] using (u.uniq (coprod.inr ≫ k)).symm
    · exact (hw v).2 (h₂ v hv)

private def augMapOfRestrict {Y Z : Presheaves (Aug X)}
    (u : Unique (Y.obj (op (augStar X)))) (z : Z.obj (op (augStar X)))
    (f : (augRestrict X).obj Y ⟶ (augRestrict X).obj Z)
    (w : augSection X Y u.default ≫ f = augSection X Z z) : Y ⟶ Z where
  app m := match m with
    | ⟨none⟩ => ↾fun _ ↦ z
    | ⟨some d⟩ => f.app (op d)
  naturality m n g := by
    rcases m with ⟨m⟩
    rcases n with ⟨n⟩
    cases m <;> cases n
    · have hg : g = 𝟙 _ := by
        apply Quiver.Hom.unop_inj
        change g.unop = (PUnit.unit : augHom X none none)
        cases g.unop
        rfl
      subst g
      rw [Y.map_id, Z.map_id, Category.id_comp, Category.comp_id]
    · rename_i d
      apply ConcreteCategory.hom_ext
      intro t
      rw [u.uniq t]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app w (op d)) g.unop
    · exact PEmpty.elim g.unop
    · exact f.naturality _

private abbrev AugLocals (S : MorphismProperty (Presheaves D)) :=
    (augTests X S).isLocal.FullSubcategory

private abbrev augUnique {S : MorphismProperty (Presheaves D)} (Y : AugLocals X S) :
    Unique (Y.obj.obj (op (augStar X))) :=
  ((augLocal_iff X S Y.obj).1 Y.property).1.some

private def augToUnder (S : MorphismProperty (Presheaves D)) :
    AugLocals X S ⥤ StructuredArrow X S.isLocal.ι where
  obj Y :=
    ⟨⟨⟨⟩⟩, ⟨_, ((augLocal_iff X S Y.obj).1 Y.property).2⟩,
      augSection X Y.obj (augUnique X Y).default⟩
  map {Y Z} f := StructuredArrow.homMk ⟨(augRestrict X).map f.hom⟩ (by
    exact (augSection_naturality X f.hom (augUnique X Y).default).trans
      (congrArg (augSection X Z.obj) ((augUnique X Z).uniq _)))
  map_id _ := by
    apply StructuredArrow.hom_ext
    apply S.isLocal.ι.map_injective
    exact (augRestrict X).map_id _
  map_comp f g := by
    apply StructuredArrow.hom_ext
    apply S.isLocal.ι.map_injective
    exact (augRestrict X).map_comp f.hom g.hom

private def augToUnderFF (S : MorphismProperty (Presheaves D)) :
    (augToUnder X S).FullyFaithful where
  preimage {Y Z} f := ⟨augMapOfRestrict X (augUnique X Y) (augUnique X Z).default
    f.right.hom (StructuredArrow.w f)⟩
  map_preimage f := StructuredArrow.hom_ext _ _ rfl
  preimage_map {Y Z} f := by
    apply (augTests X S).isLocal.ι.map_injective
    ext d x
    rcases d with ⟨d⟩
    cases d
    · exact ((augUnique X Z).uniq _).symm
    · rfl

private def augFromUnderObj (S : MorphismProperty (Presheaves D))
    (A : StructuredArrow X S.isLocal.ι) : AugLocals X S :=
  ⟨augExtendObj X A.right.obj PUnit (fun _ ↦ A.hom),
    (augLocal_iff X S _).2 ⟨⟨inferInstanceAs (Unique PUnit)⟩, A.right.property⟩⟩

private lemma augToUnder_isEquivalence (S : MorphismProperty (Presheaves D)) :
    (augToUnder X S).IsEquivalence where
  faithful := (augToUnderFF X S).faithful
  full := (augToUnderFF X S).full
  essSurj := ⟨fun A ↦ by
    refine ⟨augFromUnderObj X S A, ⟨StructuredArrow.isoMk (Iso.refl _) ?_⟩⟩
    change A.hom ≫ 𝟙 _ = A.hom
    simp⟩

private lemma aug_no_initial (S : MorphismProperty (Presheaves D))
    (hn : ¬ HasInitial (StructuredArrow X S.isLocal.ι)) :
    ¬ ∃ Y : AugLocals X S, Nonempty (IsInitial Y) := by
  rintro ⟨Y, ⟨ini⟩⟩
  let := augToUnder_isEquivalence X S
  exact hn (ini.isInitialObj (augToUnder X S) Y).hasInitial

end Augmentation

private lemma no_reflection_in_image {K P : Type*} [Category* K] [Category* P]
    {L : P ⥤ K} {N : K ⥤ P} (adj : L ⊣ N) (ff : N.FullyFaithful)
    (W : MorphismProperty K) (X : K)
    (hX : ¬ HasInitial (StructuredArrow X W.isLocal.ι)) :
    ¬ HasInitial (StructuredArrow (N.obj X) (unitTests adj ⊔ mapTests N W).isLocal.ι) := by
  let S := unitTests adj ⊔ mapTests N W
  intro h
  let A := ⊥_ (StructuredArrow (N.obj X) S.isLocal.ι)
  obtain ⟨R, hR, ⟨e⟩⟩ := (local_image_iff adj ff W A.right.obj).1 A.right.property
  let a := ff.preimage (A.hom ≫ e.inv)
  have ha : N.map a = A.hom ≫ e.inv := ff.map_preimage _
  let B : StructuredArrow X W.isLocal.ι := ⟨⟨⟨⟩⟩, ⟨R, hR⟩, a⟩
  have hZ (Z : StructuredArrow X W.isLocal.ι) : S.isLocal (N.obj Z.right.obj) :=
    (local_image_iff adj ff W _).2 ⟨_, Z.right.property, ⟨Iso.refl _⟩⟩
  let T (Z : StructuredArrow X W.isLocal.ι) :
      StructuredArrow (N.obj X) S.isLocal.ι :=
    ⟨⟨⟨⟩⟩, ⟨_, hZ Z⟩, N.map Z.hom⟩
  let l (Z : StructuredArrow X W.isLocal.ι) :=
    S.isLocal.ι.map (initial.to (T Z)).right
  let m (Z : StructuredArrow X W.isLocal.ι) := ff.preimage (e.hom ≫ l Z)
  have hm (Z : StructuredArrow X W.isLocal.ι) : a ≫ m Z = Z.hom := by
    apply ff.map_injective
    rw [N.map_comp, ha, ff.map_preimage]
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using
      (StructuredArrow.w (initial.to (T Z)))
  apply hX
  refine (IsInitial.ofUniqueHom (X := B) (fun Z ↦
    StructuredArrow.homMk (ObjectProperty.homMk (m Z)) (hm Z)) ?_).hasInitial
  intro Z g
  let f := W.isLocal.ι.map g.right
  have hgf : A.hom ≫ (e.inv ≫ N.map f) = (T Z).hom := by
    rw [← Category.assoc, ← ha, ← N.map_comp]
    exact congrArg N.map (StructuredArrow.w g)
  let g' : A ⟶ T Z := StructuredArrow.homMk (ObjectProperty.homMk _) hgf
  have he := congrArg (fun k : A ⟶ T Z ↦ S.isLocal.ι.map k.right)
    (initial.hom_ext g' (initial.to (T Z)))
  change e.inv ≫ N.map f = l Z at he
  apply StructuredArrow.hom_ext
  apply W.isLocal.ι.map_injective
  apply ff.map_injective
  change N.map f = N.map (m Z)
  rw [ff.map_preimage, ← he]
  simp

/-- A failed reflection gives a presheaf orthogonality class without a weakly initial object. -/
private lemma presheaf_without_weak_initial {K : Type 1} [Category.{0} K]
    [IsLocallyPresentable.{0} K] (W : MorphismProperty K)
    (hn : ¬ W.isLocal.ι.IsRightAdjoint) :
    ∃ (D : Type) (_ : SmallCategory D) (S : MorphismProperty (Presheaves D)),
      ∀ R, S.isLocal R → ∃ Q, S.isLocal Q ∧ IsEmpty (R ⟶ Q) := by
  classical
  rw [isRightAdjoint_iff_hasInitial_structuredArrow] at hn
  push Not at hn
  obtain ⟨X, hX⟩ := hn
  obtain ⟨D, _, L, N, ⟨adj⟩, ⟨ff⟩⟩ := exists_presheaf_presentation K
  let S := unitTests adj ⊔ mapTests N W
  let E := augTests (N.obj X) S
  refine ⟨Aug (N.obj X), inferInstance, E, fun R hR ↦ ?_⟩
  by_contra h
  apply aug_no_initial (N.obj X) S (no_reflection_in_image adj ff W X hX)
  apply initial_from_weakly_initial E R hR
  intro Q hQ
  exact not_isEmpty_iff.mp (fun hRQ ↦ h ⟨Q, hQ, hRQ⟩)

section IndexedFamilies

variable {D : Type} [SmallCategory D]

/-- The indexing category for the presheaves of indexed families in Section X.3. -/
private inductive FamilySort (D : Type)
  | idx
  | p (d : D)
  | q (d : D)

private abbrev familyHom : FamilySort D → FamilySort D → Type
  | .idx, .idx => PUnit
  | .idx, .p _ => PUnit
  | .idx, .q _ => Bool
  | .p a, .p b | .p a, .q b | .q a, .q b => a ⟶ b
  | _, _ => PEmpty

private def familyId : (a : FamilySort D) → familyHom a a
  | .idx => PUnit.unit
  | .p a | .q a => 𝟙 a

private def familyComp :
    {a b c : FamilySort D} → familyHom a b → familyHom b c → familyHom a c
  | .idx, .idx, _, _, g => g
  | .idx, .p _, .p _, f, _ => f
  | .idx, .p _, .q _, _, _ => false
  | .idx, .q _, .q _, f, _ => f
  | .p _, .p _, .p _, f, g | .p _, .p _, .q _, f, g
  | .p _, .q _, .q _, f, g | .q _, .q _, .q _, f, g => f ≫ g
  | .p _, .idx, _, f, _ | .q _, .idx, _, f, _ | .q _, .p _, _, f, _ => PEmpty.elim f
  | _, .p _, .idx, _, g | _, .q _, .idx, _, g | _, .q _, .p _, _, g => PEmpty.elim g

private instance familyCategory : SmallCategory (FamilySort D) where
  Hom := familyHom
  id := familyId
  comp := familyComp
  id_comp := by
    intro a b f
    cases a <;> cases b <;> first | rfl | exact PEmpty.elim f | exact Category.id_comp f
  comp_id := by
    intro a b f
    cases a <;> cases b <;>
      first | rfl | exact PEmpty.elim f | exact Category.comp_id f
  assoc := by
    intro a b c d f g h
    cases a <;> cases b <;> cases c <;> cases d <;>
      first | exact PEmpty.elim f | exact PEmpty.elim g | exact PEmpty.elim h
            | rfl | exact Category.assoc f g h

private abbrev FamilyPsh (D : Type) [SmallCategory D] := Presheaves (FamilySort D)

private def idxP (d : D) : FamilySort.idx ⟶ FamilySort.p d := PUnit.unit
private def idxQ (d : D) (b : Bool) : FamilySort.idx ⟶ FamilySort.q d := b
private def pp {a b : D} (f : a ⟶ b) : FamilySort.p a ⟶ FamilySort.p b := f
private def pq {a b : D} (f : a ⟶ b) : FamilySort.p a ⟶ FamilySort.q b := f
private def qq {a b : D} (f : a ⟶ b) : FamilySort.q a ⟶ FamilySort.q b := f

private structure Family (D : Type) [SmallCategory D] where
  I : Type
  P : I → Presheaves D
  Q : I → I → Presheaves D
  q : ∀ i j, Q i j ⟶ P i

private structure FamilyMap (A B : Family D) where
  idx : A.I → B.I
  p : ∀ i, A.P i ⟶ B.P (idx i)
  q : ∀ i j, A.Q i j ⟶ B.Q (idx i) (idx j)
  comm : ∀ i j, q i j ≫ B.q (idx i) (idx j) = A.q i j ≫ p i

private lemma FamilyMap.ext {A B : Family D} {f g : FamilyMap A B}
    (hi : f.idx = g.idx) (hp : ∀ i, HEq (f.p i) (g.p i))
    (hq : ∀ i j, HEq (f.q i j) (g.q i j)) : f = g := by
  cases f
  cases g
  cases hi
  congr
  · exact funext fun i ↦ eq_of_heq (hp i)
  · exact funext fun i ↦ funext fun j ↦ eq_of_heq (hq i j)

private abbrev Family.packObj (A : Family D) : FamilySort D → Type
  | .idx => A.I
  | .p d => Σ i, (A.P i).obj (op d)
  | .q d => Σ i, Σ j, (A.Q i j).obj (op d)

private def Family.packMap (A : Family D) :
    {a b : FamilySort D} → familyHom a b → A.packObj b → A.packObj a
  | .idx, .idx, _, i => i
  | .idx, .p _, _, x => x.1
  | .idx, .q _, b, x => if (b : Bool) then x.2.1 else x.1
  | .p _, .p _, f, x => ⟨x.1, (A.P x.1).map f.op x.2⟩
  | .p a, .q _, f, x => ⟨x.1, (A.q x.1 x.2.1).app (op a) ((A.Q x.1 x.2.1).map f.op x.2.2)⟩
  | .q _, .q _, f, x => ⟨x.1, x.2.1, (A.Q x.1 x.2.1).map f.op x.2.2⟩
  | .p _, .idx, f, _ | .q _, .idx, f, _ | .q _, .p _, f, _ => PEmpty.elim f

private abbrev Family.pack (A : Family D) : FamilyPsh D where
  obj d := A.packObj (unop d)
  map f := ↾A.packMap f.unop
  map_id a := by
    rcases a with ⟨a⟩
    apply ConcreteCategory.hom_ext
    intro x
    cases a with
    | idx => rfl
    | p a =>
      change (⟨x.1, (A.P x.1).map (𝟙 a).op x.2⟩ : A.packObj (.p a)) = x
      rw [op_id, (A.P x.1).map_id]
      rfl
    | q a =>
      change (⟨x.1, x.2.1, (A.Q x.1 x.2.1).map (𝟙 a).op x.2.2⟩ : A.packObj (.q a)) = x
      rw [op_id, (A.Q x.1 x.2.1).map_id]
      rfl
  map_comp f g := by
    rename_i a b c
    rcases a with ⟨a⟩
    rcases b with ⟨b⟩
    rcases c with ⟨c⟩
    apply ConcreteCategory.hom_ext
    intro x
    cases a <;> cases b <;> cases c <;>
      first
      | exact PEmpty.elim f.unop
      | exact PEmpty.elim g.unop
      | rfl
      | (change A.packMap (familyComp g.unop f.unop) x =
            A.packMap g.unop (A.packMap f.unop x)
         simp only [familyComp, Family.packMap, op_comp, Functor.map_comp, types_comp_apply])
    congr 1
    exact ConcreteCategory.congr_hom ((A.q x.1 x.2.1).naturality g.unop.op)
        ((A.Q x.1 x.2.1).map f.unop.op x.2.2)

private abbrev indices (Y : FamilyPsh D) := Y.obj (op FamilySort.idx)

private abbrev pIndex (Y : FamilyPsh D) (d : D) := Y.map (idxP d).op
private abbrev qIndex (Y : FamilyPsh D) (d : D) (b : Bool) := Y.map (idxQ d b).op

private lemma restrict_pIndex (Y : FamilyPsh D) {a b : D} (f : a ⟶ b)
    (x : Y.obj (op (FamilySort.p b))) :
    pIndex Y a (Y.map (pp f).op x) = pIndex Y b x :=
  (ConcreteCategory.congr_hom (Y.map_comp (pp f).op (idxP a).op) x).symm

private lemma restrict_qIndex (Y : FamilyPsh D) {a b : D} (f : a ⟶ b) (k : Bool)
    (x : Y.obj (op (FamilySort.q b))) :
    qIndex Y a k (Y.map (qq f).op x) = qIndex Y b k x :=
  (ConcreteCategory.congr_hom (Y.map_comp (qq f).op (idxQ a k).op) x).symm

private lemma proj_pIndex (Y : FamilyPsh D) (d : D) (x : Y.obj (op (FamilySort.q d))) :
    pIndex Y d (Y.map (pq (𝟙 d)).op x) = qIndex Y d false x :=
  (ConcreteCategory.congr_hom (Y.map_comp (pq (𝟙 d)).op (idxP d).op) x).symm

private def fiberP (Y : FamilyPsh D) (i : indices Y) : Presheaves D where
  obj d := {x : Y.obj (op (FamilySort.p (unop d))) // pIndex Y (unop d) x = i}
  map f := ↾fun x ↦ ⟨Y.map (pp f.unop).op x.1, (restrict_pIndex Y f.unop x.1).trans x.2⟩
  map_id d := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    change Y.map (𝟙 _) x.1 = x.1
    rw [Y.map_id]
    rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (Y.map_comp (pp f.unop).op (pp g.unop).op) x.1

private def fiberQ (Y : FamilyPsh D) (i j : indices Y) : Presheaves D where
  obj d := {x : Y.obj (op (FamilySort.q (unop d))) //
    qIndex Y (unop d) false x = i ∧ qIndex Y (unop d) true x = j}
  map f := ↾fun x ↦ ⟨Y.map (qq f.unop).op x.1,
    (restrict_qIndex Y f.unop false x.1).trans x.2.1,
    (restrict_qIndex Y f.unop true x.1).trans x.2.2⟩
  map_id d := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    change Y.map (𝟙 _) x.1 = x.1
    rw [Y.map_id]
    rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (Y.map_comp (qq f.unop).op (qq g.unop).op) x.1

private def fiberProj (Y : FamilyPsh D) (i j : indices Y) : fiberQ Y i j ⟶ fiberP Y i where
  app d := ↾fun x ↦ ⟨Y.map (pq (𝟙 (unop d))).op x.1, (proj_pIndex Y _ x.1).trans x.2.1⟩
  naturality a b f := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    change Y.map (pq (𝟙 (unop b))).op (Y.map (qq f.unop).op x.1) =
      Y.map (pp f.unop).op (Y.map (pq (𝟙 (unop a))).op x.1)
    have h₁ : pq (𝟙 (unop b)) ≫ qq f.unop = pq f.unop := Category.id_comp _
    have h₂ : pp f.unop ≫ pq (𝟙 (unop a)) = pq f.unop := Category.comp_id _
    rw [← types_comp_apply, ← types_comp_apply, ← Y.map_comp, ← Y.map_comp]
    exact ConcreteCategory.congr_hom (congrArg Y.map (congrArg Quiver.Hom.op (h₁.trans h₂.symm))) x.1

private abbrev unpack (Y : FamilyPsh D) : Family D := ⟨indices Y, fiberP Y, fiberQ Y, fiberProj Y⟩

private def unpackMap {Y Z : FamilyPsh D} (f : Y ⟶ Z) : FamilyMap (unpack Y) (unpack Z) where
  idx := f.app (op FamilySort.idx)
  p i :=
    { app := fun d ↦ ↾fun x ↦ ⟨f.app (op (FamilySort.p (unop d))) x.1, by
        exact ((ConcreteCategory.congr_hom (f.naturality (idxP (unop d)).op) x.1).symm).trans
          (congrArg (f.app (op FamilySort.idx)) x.2)⟩
      naturality := by
        intro a b u
        apply ConcreteCategory.hom_ext
        intro x
        apply Subtype.ext
        exact ConcreteCategory.congr_hom (f.naturality (pp u.unop).op) x.1 }
  q i j :=
    { app := fun d ↦ ↾fun x ↦ ⟨f.app (op (FamilySort.q (unop d))) x.1, by
        exact ⟨((ConcreteCategory.congr_hom (f.naturality (idxQ (unop d) false).op) x.1).symm).trans
            (congrArg (f.app (op FamilySort.idx)) x.2.1),
          ((ConcreteCategory.congr_hom (f.naturality (idxQ (unop d) true).op) x.1).symm).trans
            (congrArg (f.app (op FamilySort.idx)) x.2.2)⟩⟩
      naturality := by
        intro a b u
        apply ConcreteCategory.hom_ext
        intro x
        apply Subtype.ext
        exact ConcreteCategory.congr_hom (f.naturality (qq u.unop).op) x.1 }
  comm i j := by
    ext d x
    apply Subtype.ext
    exact (ConcreteCategory.congr_hom (f.naturality (pq (𝟙 (unop d))).op) x.1).symm

private def packedP (A : Family D) (i : A.I) : A.P i ≅ fiberP A.pack i :=
  NatIso.ofComponents (fun d ↦
    (equivEquivIso) {
      toFun := fun x ↦ ⟨⟨i, x⟩, rfl⟩
      invFun := fun x ↦ x.2 ▸ x.1.2
      left_inv := fun _ ↦ rfl
      right_inv := by
        rintro ⟨⟨j, x⟩, h⟩
        change j = i at h
        subst j
        rfl }) (fun _ ↦ rfl)

private def packedQ (A : Family D) (i j : A.I) : A.Q i j ≅ fiberQ A.pack i j :=
  NatIso.ofComponents (fun d ↦
    (equivEquivIso) {
      toFun := fun x ↦ ⟨⟨i, j, x⟩, rfl, rfl⟩
      invFun := by
        rintro ⟨⟨i', j', x⟩, hi, hj⟩
        change i' = i at hi
        change j' = j at hj
        subst i' j'
        exact x
      left_inv := fun _ ↦ rfl
      right_inv := by
        rintro ⟨⟨i', j', x⟩, hi, hj⟩
        change i' = i at hi
        change j' = j at hj
        subst i' j'
        rfl }) (fun _ ↦ rfl)

private lemma packed_comm (A : Family D) (i j : A.I) :
    (packedQ A i j).hom ≫ fiberProj A.pack i j = A.q i j ≫ (packedP A i).hom := by
  ext d x
  apply Subtype.ext
  change (⟨i, (A.q i j).app d ((A.Q i j).map (𝟙 (unop d)).op x)⟩ :
    Σ i, (A.P i).obj d) = ⟨i, (A.q i j).app d x⟩
  rw [op_id_unop, (A.Q i j).map_id]
  rfl

private def packFrom {A : Family D} {Y : FamilyPsh D} (m : FamilyMap A (unpack Y)) :
    A.pack ⟶ Y where
  app d := match d with
    | ⟨.idx⟩ => ↾m.idx
    | ⟨.p d⟩ => ↾fun x ↦ ((m.p x.1).app (op d) x.2).1
    | ⟨.q d⟩ => ↾fun x ↦ ((m.q x.1 x.2.1).app (op d) x.2.2).1
  naturality a b u := by
    rcases a with ⟨a⟩
    rcases b with ⟨b⟩
    apply ConcreteCategory.hom_ext
    intro x
    cases a <;> cases b
    · change m.idx x = Y.map u (m.idx x)
      have hu : u = 𝟙 _ := by
        apply Quiver.Hom.unop_inj
        cases u.unop
        rfl
      subst u
      rw [Y.map_id]
      rfl
    · exact PEmpty.elim u.unop
    · exact PEmpty.elim u.unop
    · change m.idx x.1 = pIndex Y _ (((m.p x.1).app _ x.2).1)
      exact ((m.p x.1).app _ x.2).2.symm
    · exact congrArg Subtype.val (ConcreteCategory.congr_hom ((m.p x.1).naturality u.unop.op) x.2)
    · exact PEmpty.elim u.unop
    · change m.idx (if (u.unop : Bool) then x.2.1 else x.1) =
        qIndex Y _ u.unop (((m.q x.1 x.2.1).app _ x.2.2).1)
      cases u.unop
      · exact (((m.q x.1 x.2.1).app _ x.2.2).2.1).symm
      · exact (((m.q x.1 x.2.1).app _ x.2.2).2.2).symm
    · rename_i a b
      let y := ((m.q x.1 x.2.1).app (op a) x.2.2).1
      have hnat := congrArg Subtype.val (ConcreteCategory.congr_hom
        ((m.q x.1 x.2.1).naturality u.unop.op) x.2.2)
      have hcomm := congrArg Subtype.val (ConcreteCategory.congr_hom
        (NatTrans.congr_app (m.comm x.1 x.2.1) (op b)) ((A.Q x.1 x.2.1).map u.unop.op x.2.2))
      have hmap := ConcreteCategory.congr_hom
        (Y.map_comp (qq u.unop).op (pq (𝟙 b)).op) y
      change _ = Y.map u y
      have hfac : (qq (show b ⟶ a from u.unop)).op ≫ (pq (𝟙 b)).op = u := by
        apply Quiver.Hom.unop_inj
        exact Category.id_comp (show b ⟶ a from u.unop)
      change Y.map (pq (𝟙 b)).op (((m.q x.1 x.2.1).app (op b)
          ((A.Q x.1 x.2.1).map u.unop.op x.2.2)).1) = _ at hcomm
      change ((m.q x.1 x.2.1).app (op b) ((A.Q x.1 x.2.1).map u.unop.op x.2.2)).1 =
        Y.map (qq u.unop).op y at hnat
      exact hcomm.symm.trans
        ((congrArg (Y.map (pq (𝟙 b)).op : _ → _) hnat).trans
          (hmap.symm.trans (congrArg (fun k ↦ Y.map k y) hfac)))
    · exact congrArg Subtype.val
        (ConcreteCategory.congr_hom ((m.q x.1 x.2.1).naturality u.unop.op) x.2.2)

private def packTo {A : Family D} {Y : FamilyPsh D} (m : A.pack ⟶ Y) :
    FamilyMap A (unpack Y) where
  idx := (unpackMap m).idx
  p i := (packedP A i).hom ≫ (unpackMap m).p i
  q i j := (packedQ A i j).hom ≫ (unpackMap m).q i j
  comm i j := by
    rw [Category.assoc, (unpackMap m).comm, ← Category.assoc, packed_comm, Category.assoc]

private lemma packFrom_packTo {A : Family D} {Y : FamilyPsh D} (f : A.pack ⟶ Y) :
    packFrom (packTo f) = f := by
  ext d x
  rcases d with ⟨d⟩
  cases d <;> rfl

private lemma packTo_packFrom {A : Family D} {Y : FamilyPsh D}
    (f : FamilyMap A (unpack Y)) : packTo (packFrom f) = f := by
  refine FamilyMap.ext rfl (fun i ↦ heq_of_eq ?_) (fun i j ↦ heq_of_eq ?_)
  all_goals
    ext d x
    exact Subtype.ext rfl

private def packHomEquiv (A : Family D) (Y : FamilyPsh D) :
    (A.pack ⟶ Y) ≃ FamilyMap A (unpack Y) :=
  ⟨packTo, packFrom, packFrom_packTo, packTo_packFrom⟩

private def packMapTo {A B : Family D} (m : FamilyMap A B) : A.pack ⟶ B.pack :=
  packFrom {
    idx := m.idx
    p := fun i ↦ m.p i ≫ (packedP B (m.idx i)).hom
    q := fun i j ↦ m.q i j ≫ (packedQ B (m.idx i) (m.idx j)).hom
    comm := fun i j ↦ by
      rw [Category.assoc, packed_comm, ← Category.assoc, m.comm, Category.assoc] }

private def unpackId (Y : FamilyPsh D) : FamilyMap (unpack Y) (unpack Y) :=
  ⟨id, fun _ ↦ 𝟙 _, fun _ _ ↦ 𝟙 _, fun _ _ ↦ by simp⟩

private lemma unpackCounit_bijective (Y : FamilyPsh D) (d : (FamilySort D)ᵒᵖ) :
    Function.Bijective ((packFrom (unpackId Y)).app d) := by
  rcases d with ⟨d⟩
  cases d with
  | idx => exact Function.bijective_id
  | p d =>
    constructor
    · rintro ⟨i, x, hx⟩ ⟨j, y, hy⟩ h
      change x = y at h
      subst y
      obtain rfl : i = j := hx.symm.trans hy
      rfl
    · intro x
      exact ⟨⟨pIndex Y d x, x, rfl⟩, rfl⟩
  | q d =>
    constructor
    · rintro ⟨i, j, x, hi, hj⟩ ⟨i', j', y, hi', hj'⟩ h
      change x = y at h
      subst y
      obtain rfl : i = i' := hi.symm.trans hi'
      obtain rfl : j = j' := hj.symm.trans hj'
      rfl
    · intro x
      exact ⟨⟨qIndex Y d false x, qIndex Y d true x, x, rfl, rfl⟩, rfl⟩

private def unpackIso (Y : FamilyPsh D) : (unpack Y).pack ≅ Y := by
  let f := packFrom (unpackId Y)
  have (d : (FamilySort D)ᵒᵖ) : IsIso (f.app d) :=
    (isIso_iff_bijective _).2 (unpackCounit_bijective Y d)
  let : IsIso f := NatIso.isIso_of_isIso_app f
  exact asIso f

private def fromFamily {Y : FamilyPsh D} {B : Family D} (m : FamilyMap (unpack Y) B) :
    Y ⟶ B.pack := (unpackIso Y).inv ≫ packMapTo m

private def singleFamily (R : Presheaves D) : Family D where
  I := PUnit
  P _ := R
  Q _ _ := ⊥_ (Presheaves D)
  q _ _ := initial.to _

private def singleMap {U V : Presheaves D} (f : U ⟶ V) :
    (singleFamily U).pack ⟶ (singleFamily V).pack :=
  packMapTo ⟨id, fun _ ↦ f, fun _ _ ↦ initial.to _, fun _ _ ↦ initial.hom_ext _ _⟩

private def singleEquiv (U : Presheaves D) (Y : FamilyPsh D) :
    ((singleFamily U).pack ⟶ Y) ≃ (Σ i : indices Y, U ⟶ fiberP Y i) :=
  (packHomEquiv _ _).trans
  { toFun := fun m ↦ ⟨m.idx PUnit.unit, m.p PUnit.unit⟩
    invFun := fun p ↦
      ⟨fun _ ↦ p.1, fun _ ↦ p.2, fun _ _ ↦ initial.to _, fun _ _ ↦ initial.hom_ext _ _⟩
    left_inv := by
      intro m
      apply FamilyMap.ext
      · funext i
        cases i
        rfl
      · rintro ⟨⟩
        rfl
      · rintro ⟨⟩ ⟨⟩
        exact heq_of_eq (initial.hom_ext _ _)
    right_inv := fun _ ↦ rfl }

private lemma singleEquiv_comp {U V : Presheaves D} (w : U ⟶ V)
    {Y : FamilyPsh D} (f : (singleFamily V).pack ⟶ Y) :
    singleEquiv U Y (singleMap w ≫ f) =
      ⟨(singleEquiv V Y f).1, w ≫ (singleEquiv V Y f).2⟩ := by
  apply Sigma.ext rfl
  apply heq_of_eq
  ext d x
  exact Subtype.ext rfl

private structure Request (Y : Family D) (R : Presheaves D) where
  idx : Bool → Y.I
  input : ∀ b, R ⟶ Y.P (idx b)

private structure Lift {Y : Family D} {R : Presheaves D} (r : Request Y R) where
  idx : Y.I
  leg : ∀ b, R ⟶ Y.Q (r.idx b) idx
  fac : ∀ b, leg b ≫ Y.q (r.idx b) idx = r.input b

private lemma Lift.ext {Y : Family D} {R : Presheaves D} {r : Request Y R} {s t : Lift r}
    (hi : s.idx = t.idx) (h : ∀ b, HEq (s.leg b) (t.leg b)) : s = t := by
  cases s
  cases t
  cases hi
  congr
  exact funext fun b ↦ eq_of_heq (h b)

private def beforeLift (R : Presheaves D) : Family D :=
  ⟨Bool, fun _ ↦ R, fun _ _ ↦ ⊥_ (Presheaves D), fun _ _ ↦ initial.to _⟩

private def afterLiftP (R : Presheaves D) : Option Bool → Presheaves D
  | some _ => R
  | none => ⊥_ (Presheaves D)

private def afterLiftQ (R : Presheaves D) : Option Bool → Option Bool → Presheaves D
  | some _, none => R
  | _, _ => ⊥_ (Presheaves D)

private def afterLift (R : Presheaves D) : Family D where
  I := Option Bool
  P := afterLiftP R
  Q := afterLiftQ R
  q
    | some _, none => 𝟙 _
    | some _, some _ | none, some _ | none, none => initial.to _

private def liftTest (R : Presheaves D) : (beforeLift R).pack ⟶ (afterLift R).pack :=
  packMapTo ⟨some, fun _ ↦ 𝟙 _, fun _ _ ↦ initial.to _, fun _ _ ↦ initial.hom_ext _ _⟩

private def requestEquiv (R : Presheaves D) (Y : FamilyPsh D) :
    ((beforeLift R).pack ⟶ Y) ≃ Request (unpack Y) R :=
  (packHomEquiv _ _).trans
  { toFun := fun m ↦ ⟨m.idx, m.p⟩
    invFun := fun r ↦
      ⟨r.idx, r.input, fun _ _ ↦ initial.to _, fun _ _ ↦ initial.hom_ext _ _⟩
    left_inv := fun _ ↦ FamilyMap.ext rfl (fun _ ↦ HEq.rfl)
      (fun _ _ ↦ heq_of_eq (initial.hom_ext _ _))
    right_inv := fun _ ↦ rfl }

private def solutionTo {Y : Family D} {R : Presheaves D} (m : FamilyMap (afterLift R) Y) :
    Σ r : Request Y R, Lift r :=
  ⟨⟨fun b ↦ m.idx (some b), fun b ↦ m.p (some b)⟩,
    ⟨m.idx none, fun b ↦ m.q (some b) none, fun b ↦
      (m.comm (some b) none).trans (Category.id_comp _)⟩⟩

private def solutionFrom {Y : Family D} {R : Presheaves D} (r : Request Y R) (l : Lift r) :
    FamilyMap (afterLift R) Y where
  idx := fun i ↦ i.elim l.idx r.idx
  p
    | some b => r.input b
    | none => initial.to _
  q
    | some b, none => l.leg b
    | some _, some _ | none, some _ | none, none => initial.to _
  comm i j := by
    cases i <;> cases j
    · exact initial.hom_ext _ _
    · exact initial.hom_ext _ _
    · exact (l.fac _).trans (Category.id_comp _).symm
    · exact initial.hom_ext _ _

private def solutionEquiv (R : Presheaves D) (Y : FamilyPsh D) :
    ((afterLift R).pack ⟶ Y) ≃ (Σ r : Request (unpack Y) R, Lift r) :=
  (packHomEquiv _ _).trans
  { toFun := solutionTo
    invFun := fun l ↦ solutionFrom l.1 l.2
    left_inv := by
      intro m
      apply FamilyMap.ext
      · funext i
        cases i <;> rfl
      · rintro (_ | b)
        · exact heq_of_eq (initial.hom_ext _ _)
        · rfl
      · intro i j
        cases i <;> cases j
        all_goals first | rfl | exact heq_of_eq (initial.hom_ext _ _)
    right_inv := fun _ ↦ rfl }

private lemma solutionEquiv_comp {R : Presheaves D} {Y : FamilyPsh D}
    (f : (afterLift R).pack ⟶ Y) :
    requestEquiv R Y (liftTest R ≫ f) = (solutionEquiv R Y f).1 := by
  congr 1

private lemma bijective_congr {A B A' B' : Type*} (eA : A ≃ A') (eB : B ≃ B')
    (f : A → B) (g : A' → B') (h : ∀ a, eB (f a) = g (eA a)) :
    Function.Bijective f ↔ Function.Bijective g := by
  have he : (eB : B → B') ∘ f = g ∘ eA := funext h
  rw [← Function.Bijective.of_comp_iff' eB.bijective f, he,
    Function.Bijective.of_comp_iff g eA.bijective]

private lemma bijective_sigmaMap_iff {I : Type*} {A B : I → Type*} (f : ∀ i, A i → B i) :
    Function.Bijective (fun x : Σ i, A i ↦ (⟨x.1, f x.1 x.2⟩ : Σ i, B i)) ↔
      ∀ i, Function.Bijective (f i) := by
  constructor
  · intro h i
    refine ⟨fun a b hab ↦ ?_, fun b ↦ ?_⟩
    · have he := h.1 (a₁ := ⟨i, a⟩) (a₂ := ⟨i, b⟩) (congrArg (Sigma.mk i) hab)
      exact eq_of_heq (Sigma.ext_iff.mp he).2
    · obtain ⟨⟨j, a⟩, he⟩ := h.2 ⟨i, b⟩
      obtain rfl : j = i := congrArg Sigma.fst he
      exact ⟨a, eq_of_heq (Sigma.ext_iff.mp he).2⟩
  · intro h
    constructor
    · rintro ⟨i, a⟩ ⟨j, b⟩ he
      obtain rfl : i = j := congrArg Sigma.fst he
      exact congrArg (Sigma.mk i) ((h i).1 (eq_of_heq (Sigma.ext_iff.mp he).2))
    · rintro ⟨i, b⟩
      obtain ⟨a, ha⟩ := (h i).2 b
      exact ⟨⟨i, a⟩, congrArg (Sigma.mk i) ha⟩

private lemma bijective_sigma_fst_iff {A : Type*} {B : A → Type*} :
    Function.Bijective (Sigma.fst : (Σ a, B a) → A) ↔ ∀ a, Nonempty (Unique (B a)) := by
  rw [bijective_iff_existsUnique]
  constructor
  · intro h a
    obtain ⟨⟨a', x⟩, ha, hx⟩ := h a
    cases ha
    exact ⟨⟨⟨x⟩, fun y ↦ eq_of_heq (Sigma.ext_iff.mp (hx ⟨_, y⟩ rfl)).2⟩⟩
  · intro h a
    obtain ⟨u⟩ := h a
    refine ⟨⟨a, u.default⟩, rfl, ?_⟩
    rintro ⟨a', x⟩ e
    cases e
    exact congrArg (Sigma.mk _) (u.uniq x)

private def familyTests (S : MorphismProperty (Presheaves D)) :
    MorphismProperty (FamilyPsh D) :=
  (fun {_ _} f ↦ ∃ (U V : Presheaves D) (s : U ⟶ V), S s ∧
    MorphismProperty.single (singleMap s) f) ⊔
  MorphismProperty.ofHoms (fun R : S.isLocal.FullSubcategory ↦ liftTest R.obj)

private structure Good (S : MorphismProperty (Presheaves D)) (A : Family D) : Prop where
  fibers : ∀ i, S.isLocal (A.P i)
  lifts : ∀ R, S.isLocal R → ∀ r : Request A R, Nonempty (Unique (Lift r))

set_option maxHeartbeats 1000000 in
private lemma familyLocal_iff (S : MorphismProperty (Presheaves D)) (Y : FamilyPsh D) :
    (familyTests S).isLocal Y ↔ Good S (unpack Y) := by
  have hp {U V : Presheaves D} (s : U ⟶ V) :
      Function.Bijective (fun f : (singleFamily V).pack ⟶ Y ↦ singleMap s ≫ f) ↔
      ∀ i : indices Y, Function.Bijective (fun g : V ⟶ fiberP Y i ↦ s ≫ g) :=
    (bijective_congr (singleEquiv V Y) (singleEquiv U Y) _ _ (singleEquiv_comp s)).trans
      (bijective_sigmaMap_iff _)
  have hq (R : Presheaves D) :
      Function.Bijective (fun f : (afterLift R).pack ⟶ Y ↦ liftTest R ≫ f) ↔
      ∀ r : Request (unpack Y) R, Nonempty (Unique (Lift r)) :=
    (bijective_congr (solutionEquiv R Y) (requestEquiv R Y) _ _ solutionEquiv_comp).trans
      bijective_sigma_fst_iff
  constructor
  · intro h
    exact ⟨fun i U V s hs ↦ (hp s).1 (h _ (Or.inl ⟨U, V, s, hs, ⟨⟨⟩⟩⟩)) i,
      fun R hR ↦ (hq R).1 (h (liftTest R)
        (Or.inr (MorphismProperty.ofHoms.mk (⟨R, hR⟩ : S.isLocal.FullSubcategory))))⟩
  · intro h U V f hf
    rcases hf with (⟨A, B, s, hs, ⟨⟨⟩⟩⟩ | hf)
    · exact (hp s).2 (fun i ↦ h.fibers i s hs)
    · cases hf with
      | mk R => exact (hq R.obj).2 (h.lifts R.obj R.property)

private abbrev packedRequest (A : Family D) {R : Presheaves D} (r : Request (unpack A.pack) R) :
    Request A R :=
  ⟨r.idx, fun b ↦ r.input b ≫ (packedP A (r.idx b)).inv⟩

private def packedLiftEquiv (A : Family D) {R : Presheaves D} (r : Request (unpack A.pack) R) :
    Lift (packedRequest A r) ≃ Lift r where
  toFun l :=
    ⟨l.idx, fun b ↦ l.leg b ≫ (packedQ A (r.idx b) l.idx).hom, fun b ↦ by
      rw [Category.assoc, packed_comm, ← Category.assoc, l.fac b]
      simp⟩
  invFun l :=
    ⟨l.idx, fun b ↦ l.leg b ≫ (packedQ A (r.idx b) l.idx).inv, fun b ↦ by
      apply (cancel_mono (packedP A (r.idx b)).hom).1
      change (l.leg b ≫ (packedQ A (r.idx b) l.idx).inv ≫ A.q (r.idx b) l.idx) ≫
          (packedP A (r.idx b)).hom =
        (r.input b ≫ (packedP A (r.idx b)).inv) ≫ (packedP A (r.idx b)).hom
      simpa only [Category.assoc, ← packed_comm, Iso.inv_hom_id_assoc,
        Iso.inv_hom_id, Category.comp_id] using l.fac b⟩
  left_inv l := Lift.ext rfl (fun b ↦ heq_of_eq (by simp))
  right_inv l := Lift.ext rfl (fun b ↦ heq_of_eq (by simp))

private lemma good_pack {S : MorphismProperty (Presheaves D)} {A : Family D} (h : Good S A) :
    (familyTests S).isLocal A.pack :=
  (familyLocal_iff S _).2
    ⟨fun i ↦ S.isLocal.prop_of_iso (packedP A i) (h.fibers i),
      fun R hR r ↦ (unique_congr (packedLiftEquiv A r)).1 (h.lifts R hR _)⟩

private def goodNonempty (S : MorphismProperty (Presheaves D)) : ObjectProperty (FamilyPsh D) :=
  fun Y ↦ (familyTests S).isLocal Y ∧ Nonempty (indices Y)

private def codiagonal {K : Type*} [Category* K] [HasPushouts K] {A B : K} (f : A ⟶ B) :
    pushout f f ⟶ B := pushout.desc (𝟙 B) (𝟙 B) rfl

private lemma inj_codiagonal_iff {K : Type*} [Category* K] [HasPushouts K]
    {A B Z : K} (f : A ⟶ B) :
    IsInjectiveWrt (codiagonal f) Z ↔
      Function.Injective (fun g : B ⟶ Z ↦ f ≫ g) := by
  constructor
  · intro h g g' hh
    obtain ⟨k, hk⟩ := h (pushout.desc g g' hh)
    change codiagonal f ≫ k = pushout.desc g g' hh at hk
    have h₁ := congrArg (pushout.inl f f ≫ ·) hk
    have h₂ := congrArg (pushout.inr f f ≫ ·) hk
    simp only [← Category.assoc, codiagonal, pushout.inl_desc, pushout.inr_desc,
      Category.id_comp] at h₁ h₂
    exact h₁.symm.trans h₂
  · intro h k
    let g := pushout.inl f f ≫ k
    have hg : g = pushout.inr f f ≫ k := h (by simp only [g, ← Category.assoc, pushout.condition])
    refine ⟨g, ?_⟩
    apply pushout.hom_ext
    · simp [codiagonal, g]
    · simpa [codiagonal] using hg

private def codiagonalTests {K : Type*} [Category* K] [HasPushouts K]
    (S : MorphismProperty K) : MorphismProperty K :=
  fun {_ _} f ↦ ∃ (A B : K) (g : A ⟶ B), S g ∧ MorphismProperty.single (codiagonal g) f

private def indexTest (D : Type) [SmallCategory D] :
    (⊥_ FamilyPsh D) ⟶ (singleFamily (⊥_ Presheaves D)).pack := initial.to _

private lemma indexTest_iff (Y : FamilyPsh D) :
    IsInjectiveWrt (indexTest D) Y ↔ Nonempty (indices Y) := by
  constructor
  · intro h
    obtain ⟨f, _⟩ := h (initial.to Y)
    exact ⟨(singleEquiv _ Y f).1⟩
  · rintro ⟨i⟩ f
    exact ⟨(singleEquiv _ Y).symm ⟨i, initial.to _⟩, initial.hom_ext _ _⟩

/-- The tests defining the injectivity class in Lemma X.3.1. -/
private lemma goodNonempty_injectivity (S : MorphismProperty (Presheaves D)) :
    IsInjectivityClass (goodNonempty S) := by
  refine ⟨(familyTests S ⊔ codiagonalTests (familyTests S)) ⊔
    MorphismProperty.single (indexTest D), funext fun Y ↦ propext ?_⟩
  constructor
  · rintro ⟨h, hi⟩ A B f ((hf | ⟨U, V, g, hg, ⟨⟨⟩⟩⟩) | ⟨⟨⟩⟩)
    · exact (h f hf).2
    · exact (inj_codiagonal_iff g).2 (h g hg).1
    · exact (indexTest_iff _).2 hi
  · intro h
    exact ⟨fun A B f hf ↦ ⟨(inj_codiagonal_iff f).1
        (h (codiagonal f) (Or.inl (Or.inr ⟨A, B, f, hf, ⟨⟨⟩⟩⟩))),
      h f (Or.inl (Or.inl hf))⟩, (indexTest_iff Y).1
        (h (indexTest D) (Or.inr ⟨⟨⟩⟩))⟩

private abbrev SingleLift {A : Family D} {R : Presheaves D} {i : A.I} (a : R ⟶ A.P i) :=
  Σ j : A.I, {s : R ⟶ A.Q i j // s ≫ A.q i j = a}

private lemma singleLift_unique {S : MorphismProperty (Presheaves D)} {A : Family D}
    (h : Good S A) {R : Presheaves D} (hR : S.isLocal R) {i : A.I} (a : R ⟶ A.P i) :
    Nonempty (Unique (SingleLift a)) := by
  let r : Request A R := ⟨fun _ ↦ i, fun _ ↦ a⟩
  obtain ⟨u⟩ := h.lifts R hR r
  let p (l : Lift r) : SingleLift a := ⟨l.idx, ⟨l.leg false, l.fac false⟩⟩
  refine ⟨⟨⟨p u.default⟩, fun l ↦ ?_⟩⟩
  exact congrArg p (u.uniq ⟨l.1, fun _ ↦ l.2.1, fun _ ↦ l.2.2⟩)

private def sectionLift {S : MorphismProperty (Presheaves D)} {A : Family D}
    (h : Good S A) (i : A.I) : SingleLift (𝟙 (A.P i)) :=
  (singleLift_unique h (h.fibers i) (𝟙 _)).some.default

private lemma section_index {S : MorphismProperty (Presheaves D)} {A : Family D}
    (h : Good S A) {R : Presheaves D} (hR : S.isLocal R) {i : A.I}
    (a : R ⟶ A.P i) (l : SingleLift a) : l.1 = (sectionLift h i).1 := by
  obtain ⟨u⟩ := singleLift_unique h hR a
  let s := sectionLift h i
  let l' : SingleLift a := ⟨s.1, ⟨a ≫ s.2.1, by
    rw [Category.assoc, s.2.2, Category.comp_id]⟩⟩
  exact congrArg Sigma.fst ((u.uniq l).trans (u.uniq l').symm)

private lemma section_index_eq {S : MorphismProperty (Presheaves D)} {A : Family D}
    (h : Good S A) (i k : A.I) : (sectionLift h i).1 = (sectionLift h k).1 := by
  let R := A.P i ⨯ A.P k
  have hR : S.isLocal R := S.isLocal.prop_limit (pair (A.P i) (A.P k))
    (fun ⟨j⟩ ↦ by cases j; exacts [h.fibers i, h.fibers k])
  let idx : Bool → A.I := fun b ↦ if b then k else i
  let r : Request A R :=
    ⟨idx, fun b ↦ by cases b; exacts [prod.fst, prod.snd]⟩
  obtain ⟨u⟩ := h.lifts R hR r
  let l := u.default
  exact (section_index h hR (r.input false) ⟨l.idx, l.leg false, l.fac false⟩).symm.trans
    (section_index h hR (r.input true) ⟨l.idx, l.leg true, l.fac true⟩)

private lemma section_index_map {S : MorphismProperty (Presheaves D)} {A B : Family D}
    (hA : Good S A) (hB : Good S B) (m : FamilyMap A B) (i : A.I) :
    m.idx (sectionLift hA i).1 = (sectionLift hB (m.idx i)).1 := by
  let s := sectionLift hA i
  exact section_index hB (hA.fibers i) (m.p i)
    ⟨m.idx s.1, ⟨s.2.1 ≫ m.q i s.1, by
      rw [Category.assoc, m.comm, ← Category.assoc, s.2.2, Category.id_comp]⟩⟩

/-- The index specified by the lifting tests survives equalizers (Lemma X.3.2). -/
private lemma goodNonempty_equalizers (S : MorphismProperty (Presheaves D)) :
    (goodNonempty S).IsClosedUnderLimitsOfShape WalkingParallelPair := by
  refine ⟨?_⟩
  rintro Y ⟨p⟩
  have hY : (familyTests S).isLocal Y :=
    (familyTests S).isLocal.prop_of_isLimit p.isLimit (fun j ↦ (p.prop_diag_obj j).1)
  let A := p.diag.obj WalkingParallelPair.zero
  let B := p.diag.obj WalkingParallelPair.one
  let f : A ⟶ B := p.diag.map WalkingParallelPairHom.left
  let g : A ⟶ B := p.diag.map WalkingParallelPairHom.right
  have hA := (familyLocal_iff S A).1 (p.prop_diag_obj WalkingParallelPair.zero).1
  have hB := (familyLocal_iff S B).1 (p.prop_diag_obj WalkingParallelPair.one).1
  obtain ⟨i⟩ := (p.prop_diag_obj WalkingParallelPair.zero).2
  let j := (sectionLift hA i).1
  have he : f.app (op FamilySort.idx) j = g.app (op FamilySort.idx) j :=
    (section_index_map hA hB (unpackMap f) i).trans
      ((section_index_eq hB _ _).trans (section_index_map hA hB (unpackMap g) i).symm)
  let t : yoneda.obj (FamilySort.idx : FamilySort D) ⟶ A := yonedaEquiv.symm j
  have ht : t ≫ f = t ≫ g := by
    apply yonedaEquiv.injective
    simpa only [t, yonedaEquiv_comp, Equiv.apply_symm_apply] using he
  let c : Cone p.diag :=
    { pt := yoneda.obj (FamilySort.idx : FamilySort D)
      π :=
        { app := fun b ↦ WalkingParallelPair.casesOn b t (t ≫ f)
          naturality := by
            rintro (_ | _) (_ | _) u
            all_goals cases u <;> simp_all [f, g] } }
  exact ⟨hY, ⟨yonedaEquiv (p.isLimit.lift c)⟩⟩

private def diagonalFamily (P : Presheaves D) : Family D :=
  ⟨PUnit, fun _ ↦ P, fun _ _ ↦ P, fun _ _ ↦ 𝟙 P⟩

private lemma diagonal_good {S : MorphismProperty (Presheaves D)} {P : Presheaves D}
    (hP : S.isLocal P) : Good S (diagonalFamily P) where
  fibers _ := hP
  lifts R _ r := by
    refine ⟨⟨⟨⟨PUnit.unit, r.input, fun _ ↦ Category.comp_id _⟩⟩, ?_⟩⟩
    intro l
    exact Lift.ext (Subsingleton.elim (α := PUnit) _ _) (fun b ↦ heq_of_eq
      ((Category.comp_id (l.leg b)).symm.trans (l.fac b)))

private def splitFamily (B : FamilyPsh D) (i₀ : indices B) : Family D where
  I := Option (indices B)
  P _ := ⊤_ (Presheaves D)
  Q i j := j.elim (⊤_ (Presheaves D)) (fun _ ↦ fiberP B (i.getD i₀))
  q _ _ := terminal.from _

private lemma split_good {S : MorphismProperty (Presheaves D)} {B : FamilyPsh D}
    (i₀ : indices B) (noHom : ∀ i R, S.isLocal R → IsEmpty (R ⟶ fiberP B i)) :
    Good S (splitFamily B i₀) where
  fibers _ := fun _ _ _ _ ↦
    ⟨fun _ _ _ ↦ terminal.hom_ext _ _, fun _ ↦ ⟨terminal.from _, terminal.hom_ext _ _⟩⟩
  lifts R hR r := by
    refine ⟨⟨⟨⟨none, fun _ ↦ terminal.from _, fun _ ↦ terminal.hom_ext _ _⟩⟩, ?_⟩⟩
    rintro ⟨j, leg, fac⟩
    cases j with
    | none => exact Lift.ext rfl (fun _ ↦ heq_of_eq (terminal.hom_ext _ _))
    | some _ => exact ((noHom ((r.idx false).getD i₀) R hR).false (leg false)).elim

private def splitConstant (B : FamilyPsh D) (i₀ : indices B) :
    FamilyMap (unpack B) (splitFamily B i₀) :=
  ⟨fun _ ↦ none, fun _ ↦ terminal.from _, fun _ _ ↦ terminal.from _,
    fun _ _ ↦ terminal.hom_ext _ _⟩

private def splitInclusion (B : FamilyPsh D) (i₀ : indices B) :
    FamilyMap (unpack B) (splitFamily B i₀) :=
  ⟨some, fun _ ↦ terminal.from _, fun i j ↦ fiberProj B i j, fun _ _ ↦ terminal.hom_ext _ _⟩

private lemma fromFamily_index {Y : FamilyPsh D} {B : Family D}
    (m : FamilyMap (unpack Y) B) (i : indices Y) :
    (fromFamily m).app (op FamilySort.idx) i = m.idx i := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (unpackIso Y).inv_hom_id (op FamilySort.idx)) i
  change (unpackIso Y).inv.app (op FamilySort.idx) i = i at h
  exact congrArg m.idx h

/-- A family with an index cannot have a unique map into every member of the class (Lemma X.3.3). -/
private lemma goodNonempty_no_test (S : MorphismProperty (Presheaves D))
    (weak : ∀ R, S.isLocal R → ∃ P, S.isLocal P ∧ IsEmpty (R ⟶ P))
    (B : FamilyPsh D) (hB : Nonempty (indices B)) :
    ∃ Z, goodNonempty S Z ∧ ¬ Nonempty (Unique (B ⟶ Z)) := by
  classical
  by_cases h : ∀ P, S.isLocal P → Nonempty (B ⟶ (diagonalFamily P).pack)
  · have noHom : ∀ i R, S.isLocal R → IsEmpty (R ⟶ fiberP B i) := by
      intro i R hR
      obtain ⟨P, hP, hempty⟩ := weak R hR
      obtain ⟨f⟩ := h P hP
      exact ⟨fun a ↦ hempty.false
        (a ≫ (unpackMap f).p i ≫ (packedP (diagonalFamily P) ((unpackMap f).idx i)).inv)⟩
    obtain ⟨i₀⟩ := hB
    refine ⟨(splitFamily B i₀).pack, ⟨good_pack (split_good i₀ noHom), ⟨none⟩⟩, ?_⟩
    rintro ⟨u⟩
    let f := fromFamily (splitConstant B i₀)
    let g := fromFamily (splitInclusion B i₀)
    have hfg := (u.uniq f).trans (u.uniq g).symm
    have hidx := congrArg (fun k : B ⟶ (splitFamily B i₀).pack ↦
      k.app (op FamilySort.idx) i₀) hfg
    change f.app (op FamilySort.idx) i₀ = g.app (op FamilySort.idx) i₀ at hidx
    rw [fromFamily_index, fromFamily_index] at hidx
    change (none : Option (indices B)) = some i₀ at hidx
    cases hidx
  · push Not at h
    obtain ⟨P, hP, hno⟩ := h
    exact ⟨(diagonalFamily P).pack, ⟨good_pack (diagonal_good hP), ⟨PUnit.unit⟩⟩,
      fun ⟨u⟩ ↦ hno.false u.default⟩

private def emptyFamily (D : Type) [SmallCategory D] : Family D :=
  ⟨PEmpty, PEmpty.elim, PEmpty.elim, fun i _ ↦ PEmpty.elim i⟩

private lemma initial_indices_empty (D : Type) [SmallCategory D] :
    IsEmpty (indices (⊥_ FamilyPsh D)) :=
  ⟨fun i ↦ PEmpty.elim (show PEmpty from
    (initial.to (emptyFamily D).pack).app (op FamilySort.idx) i)⟩

private def initialOfEmptyIndices (Y : FamilyPsh D) (h : IsEmpty (indices Y)) : IsInitial Y := by
  have hempty (d : (FamilySort D)ᵒᵖ) : IsEmpty (Y.obj d) := by
    rcases d with ⟨d⟩
    cases d
    · exact h
    · exact ⟨fun x ↦ h.false (pIndex Y _ x)⟩
    · exact ⟨fun x ↦ h.false (qIndex Y _ false x)⟩
  refine IsInitial.ofUniqueHom (fun Z ↦
    { app := fun d ↦ ↾fun x ↦ (hempty d).elim x
      naturality := fun d _ _ ↦ ConcreteCategory.hom_ext _ _ (fun x ↦ (hempty d).elim x) }) ?_
  intro Z f
  ext d x
  exact (hempty d).elim x

private lemma goodNonempty_not_local (S : MorphismProperty (Presheaves D))
    (weak : ∀ R, S.isLocal R → ∃ P, S.isLocal P ∧ IsEmpty (R ⟶ P))
    (W : MorphismProperty (FamilyPsh D)) : goodNonempty S ≠ W.isLocal := by
  classical
  intro h
  let O := ⊥_ FamilyPsh D
  have hO : ¬ W.isLocal O := by
    rw [← h]
    exact fun h' ↦ (initial_indices_empty D).false h'.2.some
  rw [MorphismProperty.isLocal_iff] at hO
  push Not at hO
  obtain ⟨A, B, f, hf, hbad⟩ := hO
  have hA : IsEmpty (indices A) := by
    constructor
    intro i
    have na (g : A ⟶ O) : False := (initial_indices_empty D).false (g.app (op FamilySort.idx) i)
    exact hbad ⟨fun {g g'} _ ↦ (na (f ≫ g)).elim, fun g ↦ (na g).elim⟩
  let iniA := initialOfEmptyIndices A hA
  have hB : Nonempty (indices B) := by
    by_contra hn
    let iniB := initialOfEmptyIndices B (not_nonempty_iff.mp hn)
    exact hbad ⟨fun {_ _} _ ↦ iniB.hom_ext _ _, fun g ↦ ⟨iniB.to O, iniA.hom_ext _ _⟩⟩
  obtain ⟨Z, hZ, hno⟩ := goodNonempty_no_test S weak B hB
  have hz : W.isLocal Z := h ▸ hZ
  obtain ⟨g, _⟩ := (hz f hf).2 (iniA.to Z)
  exact hno ⟨⟨⟨g⟩, fun g' ↦ (hz f hf).1 (iniA.hom_ext _ _)⟩⟩

end IndexedFamilies

theorem problem10_main :
    ((∀ (K : Type 1) [Category.{0, 1} K] [IsLocallyPresentable.{0} K]
        (C : ObjectProperty K) [C.IsClosedUnderIsomorphisms],
        (∀ (J : Type 0) [SmallCategory J], C.IsClosedUnderLimitsOfShape J) →
        C.ι.IsRightAdjoint) →
      (∀ (K : Type 1) [Category.{0, 1} K] [IsLocallyPresentable.{0} K]
        (C : ObjectProperty K),
        IsInjectivityClass C →
        C.IsClosedUnderLimitsOfShape WalkingParallelPair →
        ∃ (W : MorphismProperty K), C = W.isLocal)) ∧
    ((∀ (K : Type 1) [Category.{0, 1} K] [IsLocallyPresentable.{0} K]
        (C : ObjectProperty K),
        IsInjectivityClass C →
        C.IsClosedUnderLimitsOfShape WalkingParallelPair →
        ∃ (W : MorphismProperty K), C = W.isLocal) →
      (∀ (K : Type 1) [Category.{0, 1} K] [IsLocallyPresentable.{0} K]
        (W : MorphismProperty K),
        W.isLocal.ι.IsRightAdjoint)) := by
  constructor
  · intro h K _ _ C hC he
    obtain ⟨W, rfl⟩ := hC
    let := inj_iso W
    let := he
    obtain ⟨_D, _, L, N, ⟨adj⟩, ⟨ff⟩⟩ := exists_presheaf_presentation K
    let : Reflective N := { L := L
                            adj := adj
                            toFull := ff.full
                            toFaithful := ff.faithful }
    let : HasLimitsOfSize.{0, 0} K := hasLimits_of_reflective N
    let := h K (isInjectiveClass W) (inj_limits W)
    exact reflective_isLocal _
  · intro h K _ _ W
    by_contra hn
    obtain ⟨D, _, S, weak⟩ := presheaf_without_weak_initial W hn
    obtain ⟨V, hV⟩ := h (FamilyPsh D) (goodNonempty S)
      (goodNonempty_injectivity S) (goodNonempty_equalizers S)
    exact goodNonempty_not_local S weak V hV

end

end LPAC.Problem10
