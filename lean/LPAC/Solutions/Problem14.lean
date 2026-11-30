import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Presentable.IsDiscrete
import Mathlib.CategoryTheory.Presentable.Dense
import Mathlib.CategoryTheory.Functor.KanExtension.DenseIff
import Mathlib.CategoryTheory.Limits.Types.CardinalFiltered
import Mathlib.CategoryTheory.Presentable.SharplyLT.Lemmas
import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Yoneda
import Mathlib.SetTheory.Cardinal.Arithmetic

open CategoryTheory CategoryTheory.Limits Cardinal

namespace LPAC.Problem14

/-!
# Problem XIV

These proofs formalize Propositions XIV.1.1 and XIV.2.1 in `latex/chapters/14.tex`.

For the small-target obstruction, the objects of a thin accessible category are distinguished
up to isomorphism by the sets of small generators that map to them.

For a set of large targets, we use the disjoint unions of the fibers of their restricted Yoneda
embeddings as carriers. A synchronized object identifies all of these carriers with one linear
order. The projections are faithful because every coordinate determines the map of that order.

The bounded-subobject argument works with directed colimit presentations of the coordinates.
It closes a common carrier subset under representatives, their stage images, and witnesses for
equalities and directedness. This gives both the small generating objects and the objects with
arbitrarily large carriers.
-/

theorem problem14_small_target.{v, u} :
    ¬ ∃ (T : Type u) (_ : Category.{v} T) (_ : IsAccessibleCategory.{0} T),
      ¬ EssentiallySmall.{0} T ∧
      ∀ (K : Type 0) [SmallCategory K] [IsAccessibleCategory.{0} K],
        ∃ F : T ⥤ K, F.Faithful := by
  classical
  rintro ⟨T, _, _, hLarge, hTarget⟩
  have : IsAccessibleCategory.{0} (Discrete PUnit.{1}) :=
    ⟨ℵ₀, Cardinal.fact_isRegular_aleph0, inferInstance⟩
  obtain ⟨F, hF⟩ := hTarget (Discrete PUnit.{1})
  let : Quiver.IsThin T := fun X Y =>
    ⟨fun f g => F.map_injective (Subsingleton.elim (F.map f) (F.map g))⟩
  obtain ⟨κ, _, _⟩ := IsAccessibleCategory.exists_cardinal.{0} T
  let Q := (isCardinalPresentable T κ).FullSubcategory
  let A : SmallModel.{0} Q ⥤ T :=
    (equivSmallModel.{0} Q).inverse ⋙ (isCardinalPresentable T κ).ι
  let S (X : T) : Set (SmallModel.{0} Q) := {g | Nonempty (A.obj g ⟶ X)}
  have homOfSubset {X Y : T} (h : S X ⊆ S Y) : Nonempty (X ⟶ Y) := by
    obtain ⟨J, _, _, ⟨p⟩⟩ :=
      (isCardinalFilteredGenerator_isCardinalPresentable T κ).exists_colimitsOfShape X
    let q (j : J) : Q := ⟨p.diag.obj j, p.prop_diag_obj j⟩
    let e (j : J) : A.obj ((equivSmallModel.{0} Q).functor.obj (q j)) ≅ p.diag.obj j :=
      (isCardinalPresentable T κ).ι.mapIso ((equivSmallModel.{0} Q).unitIso.app (q j)).symm
    let c : Cocone p.diag :=
      { pt := Y
        ι :=
          { app j := (e j).inv ≫ (h (show _ ∈ S X from ⟨(e j).hom ≫ p.ι.app j⟩)).some
            naturality _ _ _ := Subsingleton.elim _ _ } }
    exact ⟨p.isColimit.desc c⟩
  apply hLarge
  apply (essentiallySmall_iff_of_thin).2
  refine small_of_injective (f := fun x : Skeleton T => S ((fromSkeleton T).obj x)) ?_
  intro x y h
  obtain ⟨f⟩ := homOfSubset h.le
  obtain ⟨g⟩ := homOfSubset h.ge
  simpa only [toSkeleton_fromSkeleton_obj] using
    congr_toSkeleton_of_iso
      ({ hom := f, inv := g, hom_inv_id := Subsingleton.elim _ _,
         inv_hom_id := Subsingleton.elim _ _ } : (fromSkeleton T).obj x ≅ (fromSkeleton T).obj y)

section Synchronized

open Opposite Presheaf

variable {I : Type} {K : I → Type 1} [∀ i, Category.{0} (K i)]
  {D : I → Type} [∀ i, SmallCategory (D i)] (A : ∀ i, D i ⥤ K i)

private abbrev Elements {C : Type 1} [Category.{0} C] {B : Type} [SmallCategory B]
    (L : B ⥤ C) (X : C) := Σ d : B, L.obj d ⟶ X

private abbrev elements {C : Type 1} [Category.{0} C] {B : Type} [SmallCategory B]
    (L : B ⥤ C) : C ⥤ Type where
  obj := Elements L
  map f := ↾fun x => ⟨x.1, x.2 ≫ f⟩
  map_id X := by
    apply ConcreteCategory.hom_ext
    rintro ⟨d, x⟩
    exact congrArg (Sigma.mk d) (Category.comp_id x)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    rintro ⟨d, x⟩
    exact congrArg (Sigma.mk d) (Category.assoc x f g).symm

private structure Sync where
  obj : ∀ i, K i
  S : Type
  order : LinearOrder S
  equiv : ∀ i, Elements (A i) (obj i) ≃ S

namespace Sync

attribute [local instance] Sync.order

variable {A}

private def tag (X : Sync A) (i : I) (d : D i) (x : (A i).obj d ⟶ X.obj i) : X.S :=
  X.equiv i ⟨d, x⟩

@[ext]
private structure Hom (X Y : Sync A) where
  coord : ∀ i, X.obj i ⟶ Y.obj i
  fn : X.S → Y.S
  strict : StrictMono fn
  comm : ∀ i d x, Y.tag i d (x ≫ coord i) = fn (X.tag i d x)

private instance : Category (Sync A) where
  Hom := Hom
  id X := ⟨fun _ => 𝟙 _, id, strictMono_id, by simp⟩
  comp f g := ⟨fun i => f.coord i ≫ g.coord i, g.fn ∘ f.fn, g.strict.comp f.strict,
    fun i d x => by rw [← Category.assoc, g.comm, f.comm]; rfl⟩
  id_comp f := Hom.ext (funext fun i => Category.id_comp _) rfl
  comp_id f := Hom.ext (funext fun i => Category.comp_id _) rfl
  assoc f g h := Hom.ext (funext fun i => Category.assoc _ _ _) rfl

private abbrev proj (i : I) : Sync A ⥤ K i where
  obj X := X.obj i
  map f := f.coord i

private abbrev carrier : Sync A ⥤ Type where
  obj X := X.S
  map f := ↾f.fn

private def carrierIso (i : I) : proj (A := A) i ⋙ elements (A i) ≅ carrier :=
  NatIso.ofComponents (fun X => Equiv.toIso (X.equiv i)) (by
    intro X Y f
    apply ConcreteCategory.hom_ext
    rintro ⟨d, x⟩
    exact f.comm i d x)

private lemma tag_injective (X : Sync A) (i : I) (d : D i) :
    Function.Injective (X.tag i d) :=
  fun _ _ h => (Sigma.mk.inj_iff.1 (X.equiv i |>.injective h)).2 |> eq_of_heq

private lemma hom_ext [∀ i : I, (restrictedYoneda (A i)).Faithful] {X Y : Sync A}
    {f g : X ⟶ Y} (h : f.fn = g.fn) : f = g := by
  apply Hom.ext _ h
  funext i
  apply (restrictedYoneda (A i)).map_injective
  ext d x
  apply tag_injective Y i d.unop
  exact (f.comm i d.unop x).trans ((congrFun h _).trans (g.comm i d.unop x).symm)

private instance [∀ i : I, (restrictedYoneda (A i)).Faithful] (i : I) :
    (proj (A := A) i).Faithful where
  map_injective {X Y} {f g} h := by
    apply hom_ext
    funext s
    obtain ⟨⟨d, x⟩, rfl⟩ := (X.equiv i).surjective s
    exact (f.comm i d x).symm.trans ((congrArg (fun k => Y.tag i d (x ≫ k)) h).trans
      (g.comm i d x))

private lemma realize [∀ i : I, (restrictedYoneda (A i)).Full] {X Y : Sync A}
    (m : X.S → Y.S) (hm : StrictMono m)
    (r : ∀ i (d : D i), ((A i).obj d ⟶ X.obj i) → ((A i).obj d ⟶ Y.obj i))
    (hr : ∀ i d x, Y.tag i d (r i d x) = m (X.tag i d x))
    (hn : ∀ i {d e : D i} (u : d ⟶ e) (x : (A i).obj e ⟶ X.obj i),
      r i d ((A i).map u ≫ x) = (A i).map u ≫ r i e x) :
    ∃ f : X ⟶ Y, f.fn = m := by
  let α (i : I) : (restrictedYoneda (A i)).obj (X.obj i) ⟶
      (restrictedYoneda (A i)).obj (Y.obj i) :=
    { app d := ↾r i d.unop
      naturality := fun d e u => by
        ext x
        exact hn i u.unop x }
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice (fun i =>
    (restrictedYoneda (A i)).map_surjective (α i))
  refine ⟨⟨f, m, hm, fun i d x => ?_⟩, rfl⟩
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (hf i) (op d)) x
  exact (congrArg (Y.tag i d) h).trans (hr i d x)

/-- A factorization on carriers lifts to a synchronized morphism. The second carrier map
is injective and reflects the order, so the proposed factorization respects all restrictions. -/
private lemma factor [∀ i : I, (restrictedYoneda (A i)).Full]
    {X Y Z : Sync A} (f : X ⟶ Z) (g : Y ⟶ Z) (m : X.S → Y.S)
    (h : ∀ s, g.fn (m s) = f.fn s) : ∃ l : X ⟶ Y, l.fn = m := by
  classical
  have htag (i : I) (d : D i) (x : (A i).obj d ⟶ X.obj i) :
      ∃ y : (A i).obj d ⟶ Y.obj i, Y.tag i d y = m (X.tag i d x) := by
    obtain ⟨⟨e, y⟩, hy⟩ := (Y.equiv i).surjective (m (X.tag i d x))
    have hh : Z.tag i e (y ≫ g.coord i) = Z.tag i d (x ≫ f.coord i) :=
      (g.comm i e y).trans (by rw [show Y.tag i e y = _ from hy, h, f.comm])
    have he : e = d := congrArg Sigma.fst ((Z.equiv i).injective hh)
    subst e
    exact ⟨y, hy⟩
  choose r hr using htag
  have hg (i : I) (d : D i) (x : (A i).obj d ⟶ X.obj i) :
      r i d x ≫ g.coord i = x ≫ f.coord i := by
    apply tag_injective Z i d
    rw [g.comm, hr, h, f.comm]
  refine realize m (fun a b hab => g.strict.lt_iff_lt.mp ?_) r hr (fun i d e u x => ?_)
  · rw [h, h]
    exact f.strict hab
  · apply tag_injective Y i d
    apply g.strict.injective
    rw [← g.comm, ← g.comm, hg]
    simp only [Category.assoc, hg]

private noncomputable def typeColimitOfCover {J : Type} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ Type} (c : Cocone F)
    (hs : ∀ x : c.pt, ∃ j y, c.ι.app j y = x)
    (hi : ∀ j, Function.Injective (c.ι.app j)) : IsColimit c :=
  Types.FilteredColimit.isColimitOf' F c (fun x => by simpa only [eq_comm] using hs x)
    (fun j x y h => ⟨j, 𝟙 j, by rw [hi j h]⟩)

private noncomputable def elementsColimit {C : Type 1} [Category.{0} C] {B : Type}
    [SmallCategory B] (L : B ⥤ C) {J : Type} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ C} {c : Cocone F}
    (hc : ∀ d : B, IsColimit ((coyoneda.obj (op (L.obj d))).mapCocone c)) :
    IsColimit ((elements L).mapCocone c) := by
  apply Types.FilteredColimit.isColimitOf'
  · rintro ⟨d, x⟩
    obtain ⟨j, y, hy⟩ := Types.jointly_surjective_of_isColimit (hc d) x
    exact ⟨j, ⟨d, y⟩, congrArg (Sigma.mk d) hy.symm⟩
  · rintro j ⟨d, x⟩ ⟨e, y⟩ h
    have he : d = e := congrArg Sigma.fst h
    subst e
    have hh : x ≫ c.ι.app j = y ≫ c.ι.app j :=
      eq_of_heq ((Sigma.mk.inj_iff.1 h).2)
    obtain ⟨k, u, hu⟩ := (Types.FilteredColimit.isColimit_eq_iff' (hc d) x y).mp hh
    exact ⟨k, u, congrArg (Sigma.mk d) hu⟩

private noncomputable def coordinateColimit {C : Type 1} [Category.{0} C] {B : Type}
    [SmallCategory B] (L : B ⥤ C) [(restrictedYoneda L).Full] [(restrictedYoneda L).Faithful]
    {J : Type} [SmallCategory J] {F : J ⥤ C} {c : Cocone F}
    (hc : ∀ d : B, IsColimit ((coyoneda.obj (op (L.obj d))).mapCocone c)) : IsColimit c :=
  isColimitOfReflects (restrictedYoneda L)
    (evaluationJointlyReflectsColimits _ (fun d => hc d.unop))

private noncomputable def syncColimit [∀ i : I, (restrictedYoneda (A i)).Faithful]
    {J : Type} [SmallCategory J] [IsFiltered J] {F : J ⥤ Sync A} {c : Cocone F}
    (hc : IsColimit ((carrier (A := A)).mapCocone c))
    (hcoord : ∀ i, IsColimit ((proj (A := A) i).mapCocone c)) : IsColimit c := by
  let descend (s : Cocone F) : c.pt ⟶ s.pt :=
    { coord i := (hcoord i).desc ((proj i).mapCocone s)
      fn := hc.desc (carrier.mapCocone s)
      strict := by
        intro x y h
        obtain ⟨j, x', y', rfl, rfl⟩ :=
          Types.FilteredColimit.jointly_surjective_of_isColimit₂ hc x y
        have fac (z : (F.obj j).S) :
            (hc.desc (carrier.mapCocone s)) ((c.ι.app j).fn z) = (s.ι.app j).fn z :=
          ConcreteCategory.congr_hom (hc.fac (carrier.mapCocone s) j) z
        change @LT.lt s.pt.S _ ((hc.desc (carrier.mapCocone s)) ((c.ι.app j).fn x'))
          ((hc.desc (carrier.mapCocone s)) ((c.ι.app j).fn y'))
        rw [fac, fac]
        exact (s.ι.app j).strict ((c.ι.app j).strict.lt_iff_lt.mp (show
          ((c.ι.app j).fn x' : c.pt.S) < (c.ι.app j).fn y' from h))
      comm i d x := by
        obtain ⟨j, y, hy⟩ := Types.jointly_surjective_of_isColimit hc (c.pt.tag i d x)
        obtain ⟨⟨e, z⟩, rfl⟩ := ((F.obj j).equiv i).surjective y
        change (c.ι.app j).fn ((F.obj j).tag i e z) = c.pt.tag i d x at hy
        rw [← (c.ι.app j).comm] at hy
        have he : e = d := congrArg Sigma.fst ((c.pt.equiv i).injective hy)
        subst e
        obtain rfl := tag_injective c.pt i d hy.symm
        have q := (hcoord i).fac ((proj i).mapCocone s) j
        change (c.ι.app j).coord i ≫ _ = (s.ι.app j).coord i at q
        rw [Category.assoc, q, show s.pt.tag i d (z ≫ (s.ι.app j).coord i) = _ from
          (s.ι.app j).comm i d z, show c.pt.tag i d (z ≫ (c.ι.app j).coord i) = _ from
          (c.ι.app j).comm i d z]
        exact (ConcreteCategory.congr_hom (hc.fac (carrier.mapCocone s) j) _).symm }
  refine ⟨descend, fun s j => ?_, fun s m hm => ?_⟩
  · apply hom_ext
    funext z
    exact ConcreteCategory.congr_hom (hc.fac (carrier.mapCocone s) j) z
  · apply hom_ext
    have h := hc.uniq (carrier.mapCocone s) (carrier.map m) (fun j => by
      change carrier.map (c.ι.app j) ≫ carrier.map m = carrier.map (s.ι.app j)
      rw [← Functor.map_comp]; exact congrArg (carrier.map) (hm j))
    exact congrArg (fun f : c.pt.S ⟶ s.pt.S => (f : c.pt.S → s.pt.S)) h

private def colimitOrderRel {J : Type} [SmallCategory J] {F : J ⥤ Sync A}
    (c : Cocone (F ⋙ carrier)) (x y : c.pt) : Prop :=
  ∃ (j : J) (a b : (F.obj j).S), c.ι.app j a = x ∧ c.ι.app j b = y ∧ a < b

private lemma colimitLegInjective {J : Type} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ Sync A} {c : Cocone (F ⋙ carrier)} (hc : IsColimit c) (j : J) :
    Function.Injective (c.ι.app j) := by
  intro x y h
  obtain ⟨k, u, hu⟩ := (Types.FilteredColimit.isColimit_eq_iff' hc x y).mp h
  exact (F.map u).strict.injective hu

@[instance_reducible]
private noncomputable def colimitOrder {J : Type} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ Sync A} {c : Cocone (F ⋙ carrier)} (hc : IsColimit c) : LinearOrder c.pt := by
  classical
  have w {j k : J} (u : j ⟶ k) (a : (F.obj j).S) :
      c.ι.app k ((F.map u).fn a) = c.ι.app j a :=
    ConcreteCategory.congr_hom (c.w u) a
  letI : IsStrictTotalOrder c.pt (colimitOrderRel c) :=
    { irrefl := fun x ⟨j, a, b, ha, hb, h⟩ =>
        (ne_of_lt h) (colimitLegInjective hc j (ha.trans hb.symm))
      trans := fun x y z ⟨j, a, b, ha, hb, hab⟩ ⟨k, d, e, hd, he, hde⟩ => by
        let m := IsFiltered.max j k
        let u := IsFiltered.leftToMax j k
        let v := IsFiltered.rightToMax j k
        have hh : (F.map u).fn b = (F.map v).fn d :=
          colimitLegInjective hc m ((w u b).trans (hb.trans (hd.symm.trans (w v d).symm)))
        refine ⟨m, (F.map u).fn a, (F.map v).fn e, (w u a).trans ha, (w v e).trans he, ?_⟩
        exact lt_trans ((F.map u).strict hab) (by rw [hh]; exact (F.map v).strict hde)
      trichotomous := fun x y hxy hyx => by
        obtain ⟨j, a, b, ha, hb⟩ := Types.FilteredColimit.jointly_surjective_of_isColimit₂ hc x y
        rcases @lt_trichotomy (F.obj j).S _ a b with h | h | h
        · exact (hxy ⟨j, a, b, ha, hb, h⟩).elim
        · exact ha.symm.trans ((congrArg (c.ι.app j) h).trans hb)
        · exact (hyx ⟨j, b, a, hb, ha, h⟩).elim }
  exact linearOrderOfSTO (colimitOrderRel c)

private structure ColimitData {J : Type} [SmallCategory J] (F : J ⥤ Sync A) where
  c : Cocone F
  isColimit : IsColimit c
  isCarrierColimit : IsColimit (carrier.mapCocone c)
  isCoordColimit : ∀ i, IsColimit ((proj i).mapCocone c)

/-- Compute the colimit on the carrier and in each coordinate, using the carrier
isomorphisms of the diagram to identify the resulting disjoint unions with the carrier. -/
private noncomputable def makeColimit [∀ i : I, (restrictedYoneda (A i)).Faithful]
    (μ : Cardinal.{0}) [Fact μ.IsRegular]
    [∀ i : I, HasCardinalFilteredColimits (K i) μ]
    (hp : ∀ i d, IsCardinalPresentable ((A i).obj d) μ)
    {J : Type} [SmallCategory J] [IsCardinalFiltered J μ] (F : J ⥤ Sync A) :
    ColimitData F := by
  have := isFiltered_of_isCardinalFiltered J μ
  let cc := colimit.cocone (F ⋙ carrier)
  let hcc := colimit.isColimit (F ⋙ carrier)
  have hK (i : I) := HasCardinalFilteredColimits.hasColimitsOfShape (K i) μ J
  let ci (i : I) := colimit.cocone (F ⋙ proj i)
  let hci (i : I) := colimit.isColimit (F ⋙ proj i)
  let e (i : I) : (F ⋙ proj i) ⋙ elements (A i) ≅ F ⋙ carrier :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F (carrierIso i)
  let hi (i : I) : IsColimit ((elements (A i)).mapCocone (ci i)) :=
    elementsColimit _ (fun d => by
      have := hp i d
      have := preservesColimitsOfShape_of_isCardinalPresentable ((A i).obj d) μ J
      exact isColimitOfPreserves _ (hci i))
  let ept (i : I) : Elements (A i) (ci i).pt ≅ cc.pt :=
    (hi i).coconePointUniqueUpToIso ((IsColimit.precomposeHomEquiv (e i) cc).symm hcc)
  let X : Sync A :=
    ⟨fun i => (ci i).pt, cc.pt, colimitOrder hcc, fun i => (ept i).toEquiv⟩
  let leg (j : J) : F.obj j ⟶ X :=
    { coord i := (ci i).ι.app j
      fn := cc.ι.app j
      strict := fun x y h => show colimitOrderRel cc (cc.ι.app j x) (cc.ι.app j y) from
        ⟨j, x, y, rfl, rfl, h⟩
      comm i d x := by
        have h := ConcreteCategory.congr_hom
          ((hi i).comp_coconePointUniqueUpToIso_hom
            ((IsColimit.precomposeHomEquiv (e i) cc).symm hcc) j) (⟨d, x⟩ : Elements (A i) _)
        exact h }
  let c : Cocone F :=
    { pt := X
      ι :=
        { app := leg
          naturality := fun j k u => by
            rw [Functor.const_obj_map]
            change F.map u ≫ leg k = leg j ≫ 𝟙 X
            rw [Category.comp_id]
            apply hom_ext
            funext x
            exact ConcreteCategory.congr_hom (cc.w u) x } }
  exact ⟨c, syncColimit hcc hci, hcc, hci⟩

private lemma smallPresentable [∀ i : I, (restrictedYoneda (A i)).Full]
    [∀ i : I, (restrictedYoneda (A i)).Faithful]
    (μ : Cardinal.{0}) [Fact μ.IsRegular]
    [∀ i : I, HasCardinalFilteredColimits (K i) μ]
    (hp : ∀ i d, IsCardinalPresentable ((A i).obj d) μ)
    (X : Sync A) (hX : HasCardinalLT X.S μ) : IsCardinalPresentable X μ := by
  apply IsCardinalPresentable.mk
  intro J _ _ F c hc
  let t := makeColimit μ hp F
  let e := t.isColimit.coconePointUniqueUpToIso hc
  have hfac (j : J) : t.c.ι.app j ≫ e.hom = c.ι.app j :=
    t.isColimit.comp_coconePointUniqueUpToIso_hom hc j
  refine ⟨fun f => ?_, fun j f g h => ?_⟩
  · obtain ⟨j, m, hm⟩ := Types.FilteredColimit.jointly_surjective_of_isColimit_of_hasCardinalLT
      μ t.isCarrierColimit hX (f ≫ e.inv).fn
    obtain ⟨l, hl⟩ := factor (f ≫ e.inv) (t.c.ι.app j) m hm
    have h' : l ≫ t.c.ι.app j = f ≫ e.inv := hom_ext (by
      funext x
      exact (congrArg ((t.c.ι.app j).fn) (congrFun hl x)).trans (hm x))
    refine ⟨j, l, ?_⟩
    rw [← hfac, ← Category.assoc, h', Category.assoc, e.inv_hom_id, Category.comp_id]
  · refine ⟨j, 𝟙 j, ?_⟩
    have he : f = g := by
      apply hom_ext
      funext x
      exact (c.ι.app j).strict.injective (congrArg (fun m : X ⟶ c.pt => m.fn x) h)
    rw [he]

private lemma projPreserves [∀ i : I, (restrictedYoneda (A i)).Faithful]
    (μ : Cardinal.{0}) [Fact μ.IsRegular]
    [∀ i : I, HasCardinalFilteredColimits (K i) μ]
    (hp : ∀ i d, IsCardinalPresentable ((A i).obj d) μ)
    (i : I) (J : Type) [SmallCategory J] [IsCardinalFiltered J μ] :
    PreservesColimitsOfShape J (proj (A := A) i) :=
  ⟨fun {F} => by
    let t := makeColimit μ hp F
    exact preservesColimit_of_preserves_colimit_cocone t.isColimit (t.isCoordColimit i)⟩

section Closure

/-- Iterate an inflationary enlargement through a regular ordinal. Every family of fewer
than `β` elements of the union occurs in a common stage whose enlargement is in the union. -/
private lemma boundedClosure {Ω : Type} {β μ : Cardinal.{0}}
    [Fact β.IsRegular] [Fact μ.IsRegular] (hβ : β < μ)
    (step : Set Ω → Set Ω) (hle : ∀ V, V ⊆ step V)
    (hstep : ∀ V : Set Ω, HasCardinalLT V μ → HasCardinalLT (step V) μ)
    (U : Set Ω) (hU : HasCardinalLT U μ) :
    ∃ W : Set Ω, U ⊆ W ∧ HasCardinalLT W μ ∧
      ∀ {B : Type} (f : B → Ω), HasCardinalLT B β → (∀ b, f b ∈ W) →
        ∃ V : Set Ω, (∀ b, f b ∈ V) ∧ HasCardinalLT V μ ∧ step V ⊆ W := by
  let L := β.ord.ToType
  have : Nonempty L := Cardinal.nonempty_ord_toType (c := β) (Cardinal.IsRegular.ne_zero Fact.out)
  let : OrderBot L := WellFoundedLT.toOrderBot L
  have : NoMaxOrder L := Cardinal.noMaxOrder (Cardinal.IsRegular.aleph0_le Fact.out)
  let V (j : L) : Set Ω := supTransfiniteIterate step j U
  have hV : Monotone V := supTransfiniteIterate_monotone _ hle
  have hcard : ∀ j, HasCardinalLT (V j) μ := by
    intro j
    induction j using SuccOrder.limitRecOn with
    | isMin j hj => simpa [V, hj.eq_bot] using hU
    | succ j hj ih =>
      change HasCardinalLT (supTransfiniteIterate step (Order.succ j) U : Set Ω) μ
      rw [supTransfiniteIterate_succ_of_not_isMax _ _ hj]
      exact hstep _ ih
    | isSuccLimit j hj ih =>
      change HasCardinalLT (supTransfiniteIterate step j U : Set Ω) μ
      rw [supTransfiniteIterate_limit _ _ hj, Set.iSup_eq_iUnion]
      apply hasCardinalLT_iUnion
      · exact (show HasCardinalLT L μ by simpa [L, hasCardinalLT_iff_cardinal_mk_lt]).of_injective _ Subtype.val_injective
      · exact fun k => ih k k.prop
  refine ⟨⋃ j, V j, ?_, hasCardinalLT_iUnion _ ?_ hcard, ?_⟩
  · exact (show U ⊆ V ⊥ by simp [V]).trans (Set.subset_iUnion V ⊥)
  · simpa [L, hasCardinalLT_iff_cardinal_mk_lt]
  · intro B f hB hf
    choose j hj using fun b => Set.mem_iUnion.mp (hf b)
    let k := IsCardinalFiltered.max j hB
    refine ⟨V k, fun b => hV (leOfHom (IsCardinalFiltered.toMax j hB b)) (hj b), hcard k, ?_⟩
    change step (supTransfiniteIterate step k U) ⊆ ⋃ j, V j
    rw [← supTransfiniteIterate_succ step U k]
    exact Set.subset_iUnion V (Order.succ k)

private lemma smallRange {X Y : Type} {μ : Cardinal.{0}} (f : X → Y)
    (h : HasCardinalLT X μ) : HasCardinalLT (Set.range f) μ :=
  h.of_surjective _ Set.rangeFactorization_surjective

private structure Presentation {C : Type 1} [Category.{0} C] {B : Type}
    [SmallCategory B] (L : B ⥤ C) (κ : Cardinal.{0}) [Fact κ.IsRegular] (X : C) where
  J : Type
  order : PartialOrder J
  filtered : @IsCardinalFiltered J (by letI := order; infer_instance) κ _
  diagram : letI := order; ColimitPresentation J X
  isBasis : ∀ j, ∃ b, Nonempty (L.obj b ≅ (letI := order; diagram.diag.obj j))

private abbrev IsImage {C : Type 1} [Category.{0} C] {B : Type} [SmallCategory B]
    (L : B ⥤ C) {X : C} {S : Type} (e : Elements L X ≃ S) (V : Set S)
    {Z : C} (f : Z ⟶ X) : Prop :=
  Function.Injective (e ∘ (elements L).map f) ∧ Set.range (e ∘ (elements L).map f) = V

/-- Enlarge the seed carrier subset so each coordinate is realized on the same subset
by a bounded subdiagram of its directed presentation. -/
private lemma closeCover {κ : I → Cardinal.{0}} [∀ i : I, Fact (κ i).IsRegular]
    [∀ i : I, HasCardinalFilteredColimits (K i) (κ i)]
    (hpres : ∀ i d, IsCardinalPresentable ((A i).obj d) (κ i))
    {β μ : Cardinal.{0}} [Fact β.IsRegular] [Fact μ.IsRegular]
    (hβ : β < μ) (hκ : ∀ i, κ i ≤ β) (hsharp : ∀ i, (κ i).SharplyLT μ)
    (hI : HasCardinalLT I μ) {X : ∀ i, K i} {S : Type}
    (e : ∀ i, Elements (A i) (X i) ≃ S)
    (p : ∀ i, Presentation (A i) (κ i) (X i))
    (hsize : ∀ i d, HasCardinalLT (Elements (A i) ((A i).obj d)) μ)
    (U : Set S) (hU : HasCardinalLT U μ) :
    ∃ V : Set S, U ⊆ V ∧ HasCardinalLT V μ ∧
      ∀ i, ∃ (Z : K i) (f : Z ⟶ X i),
        IsCardinalPresentable Z μ ∧ IsImage (A i) (e i) V f := by
  classical
  let J (i : I) := (p i).J
  let jOrder (i : I) : PartialOrder (J i) := (p i).order
  let jFilt (i : I) : IsCardinalFiltered (J i) (κ i) := (p i).filtered
  have jFiltered (i : I) : IsFiltered (J i) := isFiltered_of_isCardinalFiltered _ (κ i)
  let F (i : I) := (p i).diagram.diag
  let T (i : I) (j : J i) := Elements (A i) ((F i).obj j)
  have hT (i : I) (j : J i) : HasCardinalLT (T i j) μ := by
    obtain ⟨d, ⟨q⟩⟩ := (p i).isBasis j
    exact (hasCardinalLT_iff_of_equiv ((elements (A i)).mapIso q).toEquiv μ).mp (hsize i d)
  let v (i : I) (j : J i) : T i j → S := e i ∘ (elements (A i)).map ((p i).diagram.ι.app j)
  let hcol (i : I) := elementsColimit (A i) (c := (p i).diagram.cocone) (fun d => by
    have := hpres i d
    have := preservesColimitsOfShape_of_isCardinalPresentable ((A i).obj d) (κ i) (J i)
    exact isColimitOfPreserves _ (p i).diagram.isColimit)
  have hv (i : I) (s : S) : ∃ (j : J i) (x : T i j), v i j x = s := by
    obtain ⟨j, x, hx⟩ := Types.jointly_surjective_of_isColimit (hcol i) ((e i).symm s)
    exact ⟨j, x, (congrArg (e i) hx).trans ((e i).apply_symm_apply s)⟩
  choose src elt hsrc using hv
  have heq (i : I) {j k : J i} (x : T i j) (y : T i k) (h : v i j x = v i k y) :
      ∃ m : J i, ∃ (u : j ⟶ m) (w : k ⟶ m),
        (elements (A i)).map ((F i).map u) x = (elements (A i)).map ((F i).map w) y :=
    (Types.FilteredColimit.isColimit_eq_iff _ (hcol i)).mp ((e i).injective h)
  -- Record the chosen carrier elements and the chosen stages together.
  let Ω := S ⊕ (Σ i, J i)
  let sTag : S → Ω := Sum.inl
  let jTag (i : I) (j : J i) : Ω := Sum.inr ⟨i, j⟩
  let js (W : Set Ω) (i : I) : Set (J i) := jTag i ⁻¹' W
  let ss (W : Set Ω) : Set S := sTag ⁻¹' W
  have hjs (W : Set Ω) (hW : HasCardinalLT W μ) (i : I) : HasCardinalLT (js W i) μ :=
    hW.of_injective (fun x => ⟨jTag i x, x.prop⟩) (by
      intro x y h
      exact Subtype.ext (eq_of_heq ((Sigma.mk.inj_iff.1 (Sum.inr.inj (congrArg Subtype.val h))).2)))
  have hss (W : Set Ω) (hW : HasCardinalLT W μ) : HasCardinalLT (ss W) μ :=
    hW.of_injective (fun x => ⟨sTag x, x.prop⟩) (by
      intro x y h
      exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val h)))
  choose bigger hsub hfilt hbig using
    fun (W : Set Ω) (hW : HasCardinalLT W μ) (i : I) =>
      (hsharp i).exists_isCardinalFiltered_set (js W i) (hjs W hW i)
  -- Add stages for carrier elements, images from stages, equality witnesses,
  -- and directed enlargements of each selected set of stages.
  let srcs (W : Set Ω) : Set Ω :=
    Set.range (fun z : I × ss W => jTag z.1 (src z.1 z.2))
  let imgs (W : Set Ω) : Set Ω :=
    Set.range (fun z : Σ i, Σ j : js W i, T i j => sTag (v z.1 z.2.1 z.2.2))
  let E (W : Set Ω) (i : I) := Σ j : js W i, T i j
  let eqs (W : Set Ω) : Set Ω :=
    Set.range (fun z : Σ i, {q : E W i × E W i // v i q.1.1 q.1.2 = v i q.2.1 q.2.2} =>
      jTag z.1 (heq z.1 z.2.1.1.2 z.2.1.2.2 z.2.prop).choose)
  let dirs (W : Set Ω) (hW : HasCardinalLT W μ) : Set Ω :=
    Set.range (fun z : Σ i, bigger W hW i => jTag z.1 z.2)
  let step (W : Set Ω) : Set Ω :=
    if hW : HasCardinalLT W μ then W ∪ (srcs W ∪ (imgs W ∪ (eqs W ∪ dirs W hW))) else W
  have hle (W : Set Ω) : W ⊆ step W := by
    unfold step
    split <;> simp only [Set.subset_union_left, Set.Subset.rfl]
  have hstep (W : Set Ω) (hW : HasCardinalLT W μ) : HasCardinalLT (step W) μ := by
    rw [show step W = _ from dite_eq_left hW]
    have hω := (Fact.out : μ.IsRegular).aleph0_le
    have hE (i : I) : HasCardinalLT (E W i) μ :=
      hasCardinalLT_sigma _ _ (hjs W hW i) (fun j => hT i j)
    refine hasCardinalLT_union hω hW (hasCardinalLT_union hω ?_
      (hasCardinalLT_union hω ?_ (hasCardinalLT_union hω ?_ ?_)))
    · exact smallRange _ (hasCardinalLT_prod hω hI (hss W hW))
    · exact smallRange _ (hasCardinalLT_sigma _ _ hI hE)
    · exact smallRange _ (hasCardinalLT_sigma _ _ hI fun i =>
        (hasCardinalLT_prod hω (hE i) (hE i)).of_injective _ Subtype.val_injective)
    · exact smallRange _ (hasCardinalLT_sigma _ _ hI (hbig W hW))
  obtain ⟨W, hUW, hW, capture⟩ :=
    boundedClosure hβ step hle hstep (Set.range (fun x : U => sTag x)) (smallRange _ hU)
  have captureOne {a : Ω} (ha : a ∈ W) :
      ∃ V : Set Ω, a ∈ V ∧ HasCardinalLT V μ ∧ step V ⊆ W := by
    obtain ⟨V, h, hv, hs⟩ := capture (fun _ : Unit => a)
      (hasCardinalLT_of_finite _ _ (Fact.out : β.IsRegular).aleph0_le) (fun _ => ha)
    exact ⟨V, h (), hv, hs⟩
  have captureTwo {a b : Ω} (ha : a ∈ W) (hb : b ∈ W) :
      ∃ V : Set Ω, a ∈ V ∧ b ∈ V ∧ HasCardinalLT V μ ∧ step V ⊆ W := by
    obtain ⟨V, h, hv, hs⟩ := capture (fun t : Bool => if t then a else b)
      (hasCardinalLT_of_finite _ _ (Fact.out : β.IsRegular).aleph0_le) (by
        intro t; cases t <;> simpa)
    exact ⟨V, by simpa using h true, by simpa using h false, hv, hs⟩
  have stepEq (V : Set Ω) (hV : HasCardinalLT V μ) :
      step V = V ∪ (srcs V ∪ (imgs V ∪ (eqs V ∪ dirs V hV))) := dite_eq_left hV
  have hdir (i : I) : IsCardinalFiltered (js W i) (κ i) := by
    apply isCardinalFiltered_preorder
    intro B f hB
    have hB' := (hasCardinalLT_iff_cardinal_mk_lt B (κ i)).mpr hB
    obtain ⟨V, hf, hV, hVW⟩ := capture (fun b => jTag i (f b)) (hB'.of_le (hκ i))
      (fun b => (f b).prop)
    have := hfilt V hV i
    let g (b : B) : bigger V hV i := ⟨f b, hsub V hV i (hf b)⟩
    let j := IsCardinalFiltered.max g hB'
    have hj : jTag i j ∈ W := hVW (by
      rw [stepEq V hV]
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨i, j⟩, rfl⟩))))
    exact ⟨⟨j, hj⟩, fun b => leOfHom (IsCardinalFiltered.toMax g hB' b)⟩
  have hsrc' (i : I) (s : ss W) : src i s ∈ js W i := by
    obtain ⟨V, hs, hV, hVW⟩ := captureOne s.prop
    exact hVW (by
      rw [stepEq V hV]
      exact Or.inr (Or.inl ⟨(i, ⟨s, hs⟩), rfl⟩))
  have himg (i : I) (j : js W i) (x : T i j) : v i j x ∈ ss W := by
    obtain ⟨V, hj, hV, hVW⟩ := captureOne j.prop
    exact hVW (by
      rw [stepEq V hV]
      exact Or.inr (Or.inr (Or.inl ⟨⟨i, ⟨⟨j, hj⟩, x⟩⟩, rfl⟩)))
  have heq' (i : I) {j k : js W i} (x : T i j) (y : T i k) (h : v i j x = v i k y) :
      (heq i x y h).choose ∈ js W i := by
    obtain ⟨V, hj, hk, hV, hVW⟩ := captureTwo j.prop k.prop
    exact hVW (by
      rw [stepEq V hV]
      exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨⟨i, ⟨(⟨⟨j, hj⟩, x⟩, ⟨⟨k, hk⟩, y⟩), h⟩⟩, rfl⟩))))
  refine ⟨ss W, fun s hs => hUW ⟨⟨s, hs⟩, rfl⟩, hss W hW, fun i => ?_⟩
  have := hdir i
  have := isFiltered_of_isCardinalFiltered (js W i) (κ i)
  let inc : js W i ⥤ J i := (Subtype.mono_coe (p := fun j => j ∈ js W i)).functor
  let G := inc ⋙ F i
  have := HasCardinalFilteredColimits.hasColimitsOfShape (K i) (κ i) (js W i)
  let f := colimit.desc G ((p i).diagram.cocone.whisker inc)
  have hf (j : js W i) (x : T i j) :
      e i ((elements (A i)).map f ((elements (A i)).map (colimit.ι G j) x)) = v i j x := by
    have h := colimit.ι_desc ((p i).diagram.cocone.whisker inc) j
    change e i (((elements (A i)).map (colimit.ι G j) ≫ (elements (A i)).map f) x) = _
    rw [← Functor.map_comp, show colimit.ι G j ≫ f = (p i).diagram.ι.app j from h]
    rfl
  let hc := elementsColimit (A i) (c := colimit.cocone G) (fun d => by
    have := hpres i d
    have := preservesColimitsOfShape_of_isCardinalPresentable ((A i).obj d) (κ i) (js W i)
    exact isColimitOfPreserves _ (colimit.isColimit G))
  refine ⟨colimit G, f, ?_, ?_, ?_⟩
  · refine (ColimitPresentation.colimit G).isCardinalPresentable (κ i) (fun j => ?_)
      μ (hsharp i).le ?_
    · obtain ⟨d, ⟨q⟩⟩ := (p i).isBasis (j : J i)
      have := hpres i d
      exact isCardinalPresentable_of_iso q (κ i)
    · rw [hasCardinalLT_arrow_iff_of_isThin _ _ (Fact.out : μ.IsRegular).aleph0_le]
      exact hjs W hW i
  · intro x y h
    obtain ⟨j, x', rfl⟩ := Types.jointly_surjective_of_isColimit hc x
    obtain ⟨k, y', rfl⟩ := Types.jointly_surjective_of_isColimit hc y
    have hxy : v i j x' = v i k y' := (hf j x').symm.trans (h.trans (hf k y'))
    let m : js W i := ⟨(heq i x' y' hxy).choose, heq' i x' y' hxy⟩
    obtain ⟨u, w, h'⟩ := (heq i x' y' hxy).choose_spec
    exact (Types.FilteredColimit.isColimit_eq_iff _ hc).mpr
      ⟨m, homOfLE (leOfHom u), homOfLE (leOfHom w), h'⟩
  · ext s
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨j, x', rfl⟩ := Types.jointly_surjective_of_isColimit hc x
      change e i ((elements (A i)).map f ((elements (A i)).map (colimit.ι G j) x')) ∈ ss W
      rw [hf]
      exact himg i j x'
    · intro hs
      let j : js W i := ⟨src i s, hsrc' i ⟨s, hs⟩⟩
      exact ⟨(elements (A i)).map (colimit.ι G j) (elt i s),
        (hf j (elt i s)).trans (hsrc i s)⟩

end Closure

private lemma isoOfCarrierBijection [∀ i : I, (restrictedYoneda (A i)).Full]
    [∀ i : I, (restrictedYoneda (A i)).Faithful]
    {X Y : Sync A} (f : X ⟶ Y) (h : Function.Bijective f.fn) : Nonempty (X ≅ Y) := by
  let e := Equiv.ofBijective f.fn h
  obtain ⟨g, hg⟩ := factor (𝟙 Y) f e.symm (fun s => e.apply_symm_apply s)
  refine ⟨⟨f, g, hom_ext ?_, hom_ext ?_⟩⟩
  · funext x
    change g.fn (f.fn x) = x
    rw [hg]
    exact e.symm_apply_apply x
  · funext y
    change f.fn (g.fn y) = y
    rw [hg]
    exact e.apply_symm_apply y

private abbrev good (μ : Cardinal.{0}) [Fact μ.IsRegular] : ObjectProperty (Sync A) :=
  fun X => HasCardinalLT X.S μ ∧ ∀ i, IsCardinalPresentable (X.obj i) μ

private lemma goodCover {κ : I → Cardinal.{0}} [∀ i : I, Fact (κ i).IsRegular]
    [∀ i : I, HasCardinalFilteredColimits (K i) (κ i)]
    (hpres : ∀ i d, IsCardinalPresentable ((A i).obj d) (κ i))
    {β μ : Cardinal.{0}} [Fact β.IsRegular] [Fact μ.IsRegular]
    (hβ : β < μ) (hκ : ∀ i, κ i ≤ β) (hsharp : ∀ i, (κ i).SharplyLT μ)
    (hI : HasCardinalLT I μ)
    (hsize : ∀ i d, HasCardinalLT (Elements (A i) ((A i).obj d)) μ)
    (Y : Sync A) (p : ∀ i, Presentation (A i) (κ i) (Y.obj i))
    (U : Set Y.S) (hU : HasCardinalLT U μ) :
    ∃ (X : Sync A) (f : X ⟶ Y), good μ X ∧ U ⊆ Set.range f.fn := by
  obtain ⟨V, hUV, hV, hcoord⟩ := closeCover hpres hβ hκ hsharp hI Y.equiv p hsize U hU
  choose Z f hZ hf using hcoord
  let X : Sync A :=
    { obj := Z
      S := V
      order := inferInstance
      equiv i := (Equiv.ofInjective _ (hf i).1).trans (Set.equivOfEq (hf i).2) }
  let m : X ⟶ Y :=
    { coord := f
      fn := Subtype.val
      strict := fun _ _ h => h
      comm := fun _ _ _ => rfl }
  exact ⟨X, m, ⟨hV, hZ⟩, fun s hs => ⟨⟨s, hUV hs⟩, rfl⟩⟩

/-- The carrier images of the bounded synchronized subobjects form a filtered poset.
Inclusions of images lift by `factor`, and the union is the original object. -/
private lemma presentationsOfCover [∀ i : I, (restrictedYoneda (A i)).Full]
    [∀ i : I, (restrictedYoneda (A i)).Faithful]
    (μ : Cardinal.{0}) [Fact μ.IsRegular] (Y : Sync A)
    (hcover : ∀ U : Set Y.S, HasCardinalLT U μ →
      ∃ (X : Sync A) (f : X ⟶ Y), good μ X ∧ U ⊆ Set.range f.fn) :
    ∃ (J : Type) (_ : SmallCategory J) (_ : IsCardinalFiltered J μ),
      (good (A := A) μ).colimitsOfShape J Y := by
  classical
  let P (V : Set Y.S) :=
    ∃ (X : Sync A) (f : X ⟶ Y), good μ X ∧ Set.range f.fn = V
  let J := Subtype P
  have hj (j : J) := j.prop
  choose X f hX hf using hj
  have hsmall (j : J) : HasCardinalLT j.val μ := by
    rw [← hf j]
    exact smallRange _ (hX j).1
  have hc (U : Set Y.S) (hU : HasCardinalLT U μ) : ∃ j : J, U ⊆ j.val := by
    obtain ⟨Z, g, hZ, h⟩ := hcover U hU
    exact ⟨⟨_, ⟨Z, g, hZ, rfl⟩⟩, h⟩
  have : IsCardinalFiltered J μ := isCardinalFiltered_preorder _ _ (fun B k hB => by
    obtain ⟨j, hj'⟩ := hc (⋃ b, (k b).val)
      (hasCardinalLT_iUnion _ ((hasCardinalLT_iff_cardinal_mk_lt _ _).mpr hB)
        (fun b => hsmall (k b)))
    exact ⟨j, fun b => (Set.subset_iUnion (fun a => (k a).val) b).trans hj'⟩)
  have := isFiltered_of_isCardinalFiltered J μ
  have lift {j k : J} (u : j ⟶ k) :
      ∃ g : X j ⟶ X k, g ≫ f k = f j := by
    have hx (s : (X j).S) : ∃ t, (f k).fn t = (f j).fn s := by
      have hs : (f j).fn s ∈ j.val := hf j ▸ Set.mem_range_self s
      have hs' : (f j).fn s ∈ k.val := leOfHom u hs
      rw [← hf k] at hs'
      exact hs'
    choose m hm using hx
    obtain ⟨g, hg⟩ := factor (f j) (f k) m hm
    exact ⟨g, hom_ext (by funext s; exact (congrArg ((f k).fn) (congrFun hg s)).trans (hm s))⟩
  let map {j k : J} (u : j ⟶ k) : X j ⟶ X k := (lift u).choose
  have w {j k : J} (u : j ⟶ k) : map u ≫ f k = f j := (lift u).choose_spec
  have cancel {j k : J} {g g' : X j ⟶ X k} (h : g ≫ f k = g' ≫ f k) : g = g' :=
    hom_ext (funext fun s => (f k).strict.injective (congrArg (fun a : X j ⟶ Y => a.fn s) h))
  let F : J ⥤ Sync A :=
    { obj := X
      map := map
      map_id j := cancel ((w (𝟙 j)).trans (Category.id_comp _).symm)
      map_comp u v := cancel ((w (u ≫ v)).trans (by
        rw [Category.assoc, w v, w u])) }
  let c : Cocone F :=
    { pt := Y
      ι :=
        { app := f
          naturality := fun j k u => by
            rw [Functor.const_obj_map]
            change map u ≫ f k = f j ≫ 𝟙 Y
            exact (w u).trans (Category.comp_id _).symm } }
  have hs (s : Y.S) : ∃ j t, (f j).fn t = s := by
    obtain ⟨j, hj'⟩ := hc {s} (hasCardinalLT_of_finite _ _ (Fact.out : μ.IsRegular).aleph0_le)
    have hs' := hj' (Set.mem_singleton s)
    rw [← hf j] at hs'
    exact ⟨j, hs'⟩
  have hcoord (i : I) : Nonempty (IsColimit ((proj i).mapCocone c)) := by
    refine ⟨coordinateColimit (A i) (fun d => typeColimitOfCover _ (fun x => ?_) (fun j x y h => ?_))⟩
    · obtain ⟨j, t, ht⟩ := hs (Y.tag i d x)
      obtain ⟨⟨e, z⟩, hz⟩ := ((X j).equiv i).surjective t
      have h : Y.tag i e (z ≫ (f j).coord i) = Y.tag i d x :=
        ((f j).comm i e z).trans ((congrArg ((f j).fn) hz).trans ht)
      have hd : e = d := congrArg Sigma.fst ((Y.equiv i).injective h)
      subst e
      exact ⟨j, z, tag_injective Y i d h⟩
    · apply tag_injective (X j) i d
      apply (f j).strict.injective
      rw [← (f j).comm, ← (f j).comm]
      exact congrArg (Y.tag i d) h
  refine ⟨J, inferInstance, inferInstance, ⟨?_⟩⟩
  exact
    { diag := F
      ι := c.ι
      isColimit := syncColimit (typeColimitOfCover _ hs (fun j => (f j).strict.injective))
        (fun i => (hcoord i).some)
      prop_diag_obj := hX }

/-- Code the bounded objects using small models for the presentable coordinates
and an order and carrier bijections on a subset of `θ.out`. -/
private lemma goodEssentiallySmall [∀ i : I, (restrictedYoneda (A i)).Full]
    [∀ i : I, (restrictedYoneda (A i)).Faithful]
    (θ : Cardinal.{0}) [Fact (Order.succ θ).IsRegular]
    [∀ i : I, IsCardinalAccessibleCategory (K i) (Order.succ θ)] :
    ObjectProperty.EssentiallySmall.{0} (good (A := A) (Order.succ θ)) := by
  classical
  let Q (i : I) := (isCardinalPresentable (K i) (Order.succ θ)).FullSubcategory
  let V (i : I) (g : SmallModel.{0} (Q i)) := ((equivSmallModel.{0} (Q i)).inverse.obj g).obj
  let Code := Σ g : (∀ i, SmallModel.{0} (Q i)), Σ S : Set θ.out,
    LinearOrder S × (∀ i, Elements (A i) (V i (g i)) ≃ S)
  let rep (c : Code) : Sync A := ⟨fun i => V i (c.1 i), c.2.1, c.2.2.1, c.2.2.2⟩
  refine ⟨⟨ObjectProperty.ofObj rep, inferInstance, fun Y hY => ?_⟩⟩
  let y (i : I) : Q i := ⟨Y.obj i, hY.2 i⟩
  let g (i : I) := (equivSmallModel.{0} (Q i)).functor.obj (y i)
  let ei (i : I) : V i (g i) ≅ Y.obj i :=
    (isCardinalPresentable (K i) (Order.succ θ)).ι.mapIso
      ((equivSmallModel.{0} (Q i)).unitIso.app (y i)).symm
  have hcard : #Y.S ≤ #θ.out := by
    rw [Cardinal.mk_out, ← Order.lt_succ_iff]
    exact (hasCardinalLT_iff_cardinal_mk_lt _ _).mp hY.1
  let emb := ((Cardinal.le_def _ _).mp hcard).some
  let e := Equiv.ofInjective emb emb.injective
  let c : Code :=
    ⟨g, Set.range emb, LinearOrder.lift' e.symm e.symm.injective,
      fun i => (((elements (A i)).mapIso (ei i)).toEquiv.trans (Y.equiv i)).trans e⟩
  let f : rep c ⟶ Y :=
    { coord i := (ei i).hom
      fn := e.symm
      strict := fun _ _ h => h
      comm := fun i d x => (e.symm_apply_apply (Y.tag i d (x ≫ (ei i).hom))).symm }
  obtain ⟨iso⟩ := isoOfCarrierBijection f e.symm.bijective
  exact ⟨rep c, ⟨c⟩, ⟨iso.symm⟩⟩

private lemma isIsoOfElementsBijection {C : Type 1} [Category.{0} C] {B : Type}
    [SmallCategory B] (L : B ⥤ C) [(restrictedYoneda L).Full] [(restrictedYoneda L).Faithful]
    {X Y : C} (f : X ⟶ Y) (h : Function.Bijective ((elements L).map f)) : IsIso f := by
  have : IsIso ((restrictedYoneda L).map f) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro d
    rw [isIso_iff_bijective]
    constructor
    · intro x y he
      exact eq_of_heq ((Sigma.mk.inj_iff.1 (h.1 (congrArg (Sigma.mk d.unop) he))).2)
    · intro x
      obtain ⟨⟨b, y⟩, hy⟩ := h.2 ⟨d.unop, x⟩
      have hb : b = d.unop := congrArg Sigma.fst hy
      subst b
      exact ⟨y, eq_of_heq ((Sigma.mk.inj_iff.1 hy).2)⟩
  exact isIso_of_reflects_iso f (restrictedYoneda L)

/-- In a large target, the total sizes of the restricted Yoneda fibers are unbounded.
Closing a subset of size `2 ^ ρ` at rank `(2 ^ ρ)⁺` realizes that exact size. -/
private lemma exactSize {C : Type 1} [Category.{0} C] {B : Type} [SmallCategory B]
    (L : B ⥤ C) [(restrictedYoneda L).Full] [(restrictedYoneda L).Faithful]
    {κ : Cardinal.{0}} [Fact κ.IsRegular] [IsCardinalAccessibleCategory C κ]
    (hLarge : ¬ EssentiallySmall.{0} C)
    (hpres : ∀ d, IsCardinalPresentable (L.obj d) κ)
    (p : ∀ X, Nonempty (Presentation L κ X))
    (ρ : Cardinal.{0}) (hω : ℵ₀ ≤ ρ) (hκ : κ ≤ ρ)
    (hsize : ∀ d, #(Elements L (L.obj d)) ≤ ρ) :
    ∃ X : C, #(Elements L X) = 2 ^ ρ := by
  classical
  let θ : Cardinal.{0} := 2 ^ ρ
  let μ := Order.succ θ
  let β := Order.succ ρ
  have hρθ : ρ < θ := cantor _
  have : Fact μ.IsRegular := ⟨isRegular_succ (hω.trans hρθ.le)⟩
  have : Fact β.IsRegular := ⟨isRegular_succ hω⟩
  have hβ : β < μ := Order.lt_succ_iff.mpr (Order.succ_le_of_lt hρθ)
  have sharp : κ.SharplyLT μ := Cardinal.SharplyLT.succ_two_pow_of_le hκ hω
  have : IsCardinalAccessibleCategory C μ := sharp.isCardinalAccessibleCategory C
  have cover (X : C) (U : Set (Elements L X)) (hU : HasCardinalLT U μ) :
      ∃ V : Set (Elements L X), U ⊆ V ∧ HasCardinalLT V μ ∧
        ∃ (Z : C) (f : Z ⟶ X), IsCardinalPresentable Z μ ∧ IsImage L (Equiv.refl _) V f := by
    obtain ⟨V, hV, hv, h⟩ := closeCover (I := Unit) (K := fun _ => C) (D := fun _ => B)
      (A := fun _ => L) (κ := fun _ => κ) (X := fun _ => X)
      (fun _ => hpres) hβ (fun _ => hκ.trans (Order.le_succ ρ)) (fun _ => sharp)
      (hasCardinalLT_of_finite _ _ (Fact.out : μ.IsRegular).aleph0_le)
      (fun _ => Equiv.refl _) (fun _ => (p X).some) (fun _ d =>
        (hasCardinalLT_iff_cardinal_mk_lt _ _).mpr
          (Order.lt_succ_iff.mpr ((hsize d).trans hρθ.le))) U hU
    exact ⟨V, hV, hv, h ()⟩
  have hUnbounded : ∃ X : C, θ ≤ #(Elements L X) := by
    by_contra! h
    have hall (X : C) : IsCardinalPresentable X μ := by
      have hu : HasCardinalLT (Set.univ : Set (Elements L X)) μ := by
        rw [hasCardinalLT_iff_of_equiv (Equiv.Set.univ _), hasCardinalLT_iff_cardinal_mk_lt]
        exact (h X).trans (Order.lt_succ _)
      obtain ⟨V, hV, _, Z, f, hZ, hf⟩ := cover X Set.univ hu
      have hs : Function.Surjective ((elements L).map f) := by
        intro x
        have hx : x ∈ V := hV (Set.mem_univ _)
        rw [← hf.2] at hx
        exact hx
      have := isIsoOfElementsBijection L f ⟨hf.1, hs⟩
      exact isCardinalPresentable_of_iso (asIso f) μ
    have : (isCardinalPresentable C μ).ι.EssSurj :=
      ⟨fun X => ⟨⟨X, hall X⟩, ⟨Iso.refl _⟩⟩⟩
    have : (isCardinalPresentable C μ).ι.IsEquivalence := {}
    exact hLarge ((essentiallySmall_congr (isCardinalPresentable C μ).ι.asEquivalence).mp inferInstance)
  obtain ⟨X, hX⟩ := hUnbounded
  have hX' : #θ.out ≤ #(Elements L X) := by rwa [Cardinal.mk_out]
  let j := ((Cardinal.le_def _ _).mp hX').some
  let U := Set.range j
  have hU : #U = θ := (Cardinal.mk_range_eq j j.injective).trans (Cardinal.mk_out θ)
  obtain ⟨V, hUV, hV, Z, f, _, hf⟩ := cover X U
    ((hasCardinalLT_iff_cardinal_mk_lt _ _).mpr (hU.symm ▸ Order.lt_succ θ))
  have hv : #V = θ := le_antisymm
    (Order.lt_succ_iff.mp ((hasCardinalLT_iff_cardinal_mk_lt _ _).mp hV))
    (hU ▸ Cardinal.mk_le_mk_of_subset hUV)
  exact ⟨Z, (Cardinal.mk_congr ((Equiv.ofInjective _ hf.1).trans (Set.equivOfEq hf.2))).trans hv⟩

end Sync

private abbrev Basis (C : Type 1) [Category.{0} C] (κ : Cardinal.{0}) [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory C κ] := SmallModel.{0} (isCardinalPresentable C κ).FullSubcategory

private noncomputable abbrev basis (C : Type 1) [Category.{0} C] (κ : Cardinal.{0})
    [Fact κ.IsRegular] [IsCardinalAccessibleCategory C κ] : Basis C κ ⥤ C :=
  (equivSmallModel.{0} (isCardinalPresentable C κ).FullSubcategory).inverse ⋙
    (isCardinalPresentable C κ).ι

private lemma basisPresentation (C : Type 1) [Category.{0} C] (κ : Cardinal.{0})
    [Fact κ.IsRegular] [IsCardinalAccessibleCategory C κ] (X : C) :
    Nonempty (Sync.Presentation (basis C κ) κ X) := by
  obtain ⟨J, _, _, ⟨p⟩⟩ :=
    (isCardinalFilteredGenerator_isCardinalPresentable C κ).exists_colimitsOfShape X
  obtain ⟨B, hB, hFilt, G, hFinal⟩ := IsCardinalFiltered.exists_cardinal_directed J κ
  refine ⟨⟨B, hB, hFilt, p.toColimitPresentation.reindex G, fun j => ?_⟩⟩
  let x : (isCardinalPresentable C κ).FullSubcategory := ⟨p.diag.obj (G.obj j), p.prop_diag_obj _⟩
  let e := equivSmallModel.{0} (isCardinalPresentable C κ).FullSubcategory
  exact ⟨e.functor.obj x, ⟨(isCardinalPresentable C κ).ι.mapIso (e.unitIso.app x).symm⟩⟩

end Synchronized

theorem problem14_set_of_targets
    (I : Type 0) (K : I → Type 1)
    [∀ i, Category.{0, 1} (K i)]
    [∀ i, IsAccessibleCategory.{0} (K i)]
    (hLarge : ∀ i, ¬ EssentiallySmall.{0} (K i)) :
    ∃ (T : Type 1) (_ : Category.{0, 1} T) (_ : IsAccessibleCategory.{0} T),
      ¬ EssentiallySmall.{0} T ∧
      ∀ i : I, ∃ (P : T ⥤ K i),
        P.Faithful ∧
        ∃ (μ : Cardinal.{0}) (_ : Fact μ.IsRegular),
          ∀ (J : Type 0) [SmallCategory J] [IsCardinalFiltered J μ],
            PreservesColimitsOfShape J P := by
  classical
  choose κ hreg hacc using fun i => IsAccessibleCategory.exists_cardinal.{0} (K i)
  have reg (i : I) : Fact (κ i).IsRegular := hreg i
  have acc (i : I) : IsCardinalAccessibleCategory (K i) (κ i) := hacc i
  let D (i : I) := Basis (K i) (κ i)
  let A (i : I) : D i ⥤ K i := basis (K i) (κ i)
  have hpres (i : I) (d : D i) : IsCardinalPresentable ((A i).obj d) (κ i) :=
    ((equivSmallModel.{0} (isCardinalPresentable (K i) (κ i)).FullSubcategory).inverse.obj d).property
  let ρ := max ℵ₀ (max #I (Cardinal.sum fun i => max (κ i) #(Arrow (D i))))
  have hω : ℵ₀ ≤ ρ := le_max_left _ _
  have hI : #I ≤ ρ := (le_max_left _ _).trans (le_max_right _ _)
  have hbound (i : I) : max (κ i) #(Arrow (D i)) ≤ ρ :=
    (Cardinal.le_sum (fun j => max (κ j) #(Arrow (D j))) i).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have hκ (i : I) : κ i ≤ ρ := (le_max_left _ _).trans (hbound i)
  have hsize (i : I) (d : D i) : #(Elements (A i) ((A i).obj d)) ≤ ρ := by
    have full : (A i).Full := by dsimp [A, basis]; infer_instance
    let f (x : Elements (A i) ((A i).obj d)) : Arrow (D i) := Arrow.mk ((A i).preimage x.2)
    refine (Cardinal.mk_le_of_injective (f := f) ?_).trans ((le_max_right _ _).trans (hbound i))
    rintro ⟨a, x⟩ ⟨b, y⟩ h
    have hh : a = b := congrArg Arrow.left h
    subst b
    have h' := ((Arrow.mk_eq_mk_iff _ _).mp h)
    obtain ⟨ha, hd, hxy⟩ := h'
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hxy
    exact congrArg (Sigma.mk a) (by simpa using congrArg (A i).map hxy)
  let θ : Cardinal.{0} := 2 ^ ρ
  let μ := Order.succ θ
  let β := Order.succ ρ
  have hρθ : ρ < θ := cantor _
  have : Fact μ.IsRegular := ⟨isRegular_succ (hω.trans hρθ.le)⟩
  have : Fact β.IsRegular := ⟨isRegular_succ hω⟩
  have hβ : β < μ := Order.lt_succ_iff.mpr (Order.succ_le_of_lt hρθ)
  have hsharp (i : I) : (κ i).SharplyLT μ := Cardinal.SharplyLT.succ_two_pow_of_le (hκ i) hω
  have haccμ (i : I) : IsCardinalAccessibleCategory (K i) μ :=
    (hsharp i).isCardinalAccessibleCategory (K i)
  have hcol (i : I) : HasCardinalFilteredColimits (K i) (κ i) := inferInstance
  have hcolμ (i : I) : HasCardinalFilteredColimits (K i) μ := inferInstance
  have hfaith (i : I) : (Presheaf.restrictedYoneda (A i)).Faithful := by
    dsimp [A]
    infer_instance
  have hfull (i : I) : (Presheaf.restrictedYoneda (A i)).Full := by
    dsimp [A]
    infer_instance
  have hpμ (i : I) (d : D i) : IsCardinalPresentable ((A i).obj d) μ := by
    have := hpres i d
    exact isCardinalPresentable_of_le _ (hsharp i).le
  let T := Sync A
  have hgen : (Sync.good (A := A) μ).IsCardinalFilteredGenerator μ :=
    { le_isCardinalPresentable := fun X hX => Sync.smallPresentable μ hpμ X hX.1
      exists_colimitsOfShape := fun Y => Sync.presentationsOfCover μ Y (fun U hU =>
        Sync.goodCover hpres hβ (fun i => (hκ i).trans (Order.le_succ ρ)) hsharp
          ((hasCardinalLT_iff_cardinal_mk_lt _ _).mpr (hI.trans_lt (hρθ.trans (Order.lt_succ _))))
          (fun i d => (hasCardinalLT_iff_cardinal_mk_lt _ _).mpr
            ((hsize i d).trans_lt (hρθ.trans (Order.lt_succ _))))
          Y (fun i => (basisPresentation (K i) (κ i) (Y.obj i)).some) U hU) }
  have : ObjectProperty.EssentiallySmall.{0} (Sync.good (A := A) μ) :=
    Sync.goodEssentiallySmall θ
  have hT : IsCardinalAccessibleCategory T μ :=
    { toHasCardinalFilteredGenerator := hgen.hasCardinalFilteredGenerator
      hasColimitsOfShape' := fun J _ _ => ⟨fun F =>
        let c := Sync.makeColimit μ hpμ F
        ⟨c.c, c.isColimit⟩⟩ }
  refine ⟨T, inferInstance, ⟨μ, inferInstance, hT⟩, ?_, fun i =>
    ⟨Sync.proj i, inferInstance, μ, inferInstance, Sync.projPreserves μ hpμ i⟩⟩
  intro hsmall
  let e := equivSmallModel.{0} T
  let size (g : SmallModel.{0} T) : Cardinal.{0} := #((e.inverse.obj g).S)
  let τ := Cardinal.sum size
  let ρ' := max ρ τ
  have hρ : ρ ≤ ρ' := le_max_left _ _
  obtain ⟨X, hX⟩ := Classical.axiomOfChoice (fun i => Sync.exactSize (A i) (hLarge i)
    (hpres i) (basisPresentation (K i) (κ i)) ρ' (hω.trans hρ) ((hκ i).trans hρ)
      (fun d => (hsize i d).trans hρ))
  let θ' : Cardinal.{0} := 2 ^ ρ'
  let Y : T :=
    ⟨X, θ'.out, IsWellOrder.linearOrder WellOrderingRel,
      fun i => (Cardinal.eq.mp ((hX i).trans (Cardinal.mk_out θ').symm)).some⟩
  have hy : #Y.S = size (e.functor.obj Y) :=
    Cardinal.mk_congr ((Sync.carrier (A := A)).mapIso (e.unitIso.app Y)).toEquiv
  have hle : θ' ≤ τ := by
    rw [show θ' = #Y.S from (Cardinal.mk_out θ').symm, hy]
    exact Cardinal.le_sum size (e.functor.obj Y)
  exact (cantor ρ').not_ge (hle.trans (le_max_right _ _))

end LPAC.Problem14
