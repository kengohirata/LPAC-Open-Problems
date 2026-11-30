import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.Topology.Category.TopCat.Limits.Products
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape
import Mathlib.CategoryTheory.ObjectProperty.Local
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Topology.Separation.Connected
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Order.Sum.Order
import LPAC.Literature.Koubek1974

open CategoryTheory CategoryTheory.Limits Cardinal LPAC.Literature.Koubek1974

namespace LPAC.Problem08b

open Set

/-!
# Problem VIII(b)

The construction follows Sections VIII.3–VIII.4 of `latex/chapters/08.tex`.
Products of stiff factors give the limit-closed class, and small-subspace
separation supplies the two-point space that passes its orthogonality tests.
When the original family lacks that separation, long circles supply it.
-/

noncomputable section

private def StiffMaps (T : Ordinal.{0} → TopCat.{0}) : Prop :=
  (∀ α β (f : T α ⟶ T β), α ≠ β → ∃ y : T β, ∀ x : T α, f x = y) ∧
  (∀ α (f : T α ⟶ T α), (∀ x : T α, f x = x) ∨
    (∃ y : T α, ∀ x : T α, f x = y))

private def transport {T : Ordinal.{0} → TopCat.{0}} {a b : Ordinal.{0}}
    (e : a = b) (x : T a) : T b := cast (congrArg (fun c ↦ (T c : Type)) e) x

private theorem continuous_transport {T : Ordinal.{0} → TopCat.{0}} {a b : Ordinal.{0}}
    (e : a = b) : Continuous (transport (T := T) e) := by
  subst b
  exact continuous_id

private theorem transport_eq_iff {T : Ordinal.{0} → TopCat.{0}} {a b : Ordinal.{0}}
    (e : a = b) (x : T a) (y : T b) : transport e x = y ↔ HEq x y := by
  subst b
  exact heq_iff_eq.symm

private theorem dependent_congr {I : Type*} {X : I → Type*}
    (f : ∀ i, X i) {a b : I} (e : a = b) : HEq (f a) (f b) := by
  subst b
  rfl

private theorem constant_of_updates {I : Type*} {X : I → Type*} [∀ i, TopologicalSpace (X i)]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [DecidableEq I]
    (f : (∀ i, X i) → Y) (hf : Continuous f) (p : ∀ i, X i)
    (h : ∀ i (x : ∀ i, X i) (a : X i), f (Function.update x i a) = f x) :
    ∀ x, f x = f p := by
  classical
  let splice (s : Finset I) (x : ∀ i, X i) (i : I) :=
    if i ∈ s then x i else p i
  have hs (s : Finset I) (x : ∀ i, X i) : f (splice s x) = f p := by
    induction s using Finset.induction_on with
    | empty => simp [splice]
    | @insert i s hi ih =>
      have eq : splice (insert i s) x = Function.update (splice s x) i (x i) := by
        funext j
        by_cases e : j = i
        · subst j
          simp [splice, Function.update_self]
        · simp [splice, e, Function.update_of_ne]
      rw [eq, h, ih]
  have hd : Dense (range (fun (z : Finset I × (∀ i, X i)) ↦ splice z.1 z.2)) := by
    apply dense_iff_inter_open.mpr
    intro U hU ⟨x, hx⟩
    obtain ⟨s, V, hV, hsub⟩ := isOpen_pi_iff.mp hU x hx
    refine ⟨splice s x, hsub ?_, ⟨(s, x), rfl⟩⟩
    intro i hi
    have hi' : i ∈ s := hi
    simpa [splice, hi'] using (hV i hi).2
  have eq := hf.ext_on hd continuous_const (show
      EqOn f (fun _ ↦ f p) (range (fun (z : Finset I × (∀ i, X i)) ↦ splice z.1 z.2)) by
    rintro _ ⟨⟨s, x⟩, rfl⟩
    exact hs s x)
  exact congrFun eq

private theorem uniform_slices {I : Type} {T : Ordinal.{0} → TopCat.{0}}
    [∀ a, ConnectedSpace (T a)] [∀ a, T2Space (T a)] [∀ a, Nontrivial (T a)]
    [DecidableEq I] (h : StiffMaps T) {α : I → Ordinal.{0}} (i : I)
    (f : (∀ j, T (α j)) → T (α i)) (hf : Continuous f) :
    (∀ x, f x = x i) ∨
      (∀ (x : ∀ j, T (α j)) (c : T (α i)), f (Function.update x i c) = f x) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne (T (α i))
  let fa (x : ∀ j, T (α j)) := f (Function.update x i a)
  let fb (x : ∀ j, T (α j)) := f (Function.update x i b)
  have hfa : Continuous fa := hf.comp ((continuous_update i).comp
    (continuous_id.prodMk continuous_const))
  have hfb : Continuous fb := hf.comp ((continuous_update i).comp
    (continuous_id.prodMk continuous_const))
  have hs (x : ∀ j, T (α j)) :=
    h.2 (α i) (TopCat.ofHom ⟨fun c ↦ f (Function.update x i c),
      hf.comp (continuous_const.update i continuous_id)⟩)
  let U := {x | fa x ≠ fb x}
  have hU : IsClopen U := by
    refine ⟨?_, isOpen_ne_fun hfa hfb⟩
    have eq : U = {x | (fa x, fb x) = (a, b)} := by
      ext x
      change fa x ≠ fb x ↔ (fa x, fb x) = (a, b)
      rcases hs x with hid | ⟨c, hc⟩
      · simp [show fa x = a from hid a, show fb x = b from hid b, hab]
      · simp [show fa x = c from hc a, show fb x = c from hc b]
        exact fun hca hcb ↦ hab (hca.symm.trans hcb)
    rw [eq]
    exact isClosed_eq (hfa.prodMk hfb) continuous_const
  rcases isClopen_iff.mp hU with he | he
  · right
    intro x c
    rcases hs x with hid | ⟨d, hd⟩
    · have hx : x ∈ U := by change fa x ≠ fb x; rw [show fa x = a from hid a,
          show fb x = b from hid b]; exact hab
      rw [he] at hx
      exact False.elim hx
    · exact (hd c).trans (by simpa using (hd (x i)).symm)
  · left
    intro x
    rcases hs x with hid | ⟨d, hd⟩
    · simpa using hid (x i)
    · have hx : x ∈ U := he ▸ Set.mem_univ x
      exact (hx ((hd a).trans (hd b).symm)).elim

/-- The two forms of a continuous map from a product to a stiff factor. -/
private abbrev Coordinate {I : Type} (T : Ordinal.{0} → TopCat.{0})
    (α : I → Ordinal.{0}) (β : Ordinal.{0}) :=
  {i : I // α i = β} ⊕ T β

private def Coordinate.eval {I : Type} {T : Ordinal.{0} → TopCat.{0}}
    {α : I → Ordinal.{0}} {β : Ordinal.{0}} (c : Coordinate T α β)
    (x : ∀ i, T (α i)) : T β :=
  match c with
  | .inl i => transport i.2 (x i.1)
  | .inr b => b

private theorem projection_or_constant {I : Type} {T : Ordinal.{0} → TopCat.{0}}
    [∀ a, ConnectedSpace (T a)] [∀ a, T2Space (T a)] [∀ a, Nontrivial (T a)]
    (h : StiffMaps T) {α : I → Ordinal.{0}} {β : Ordinal.{0}}
    (f : (∀ j, T (α j)) → T β) (hf : Continuous f) :
    ∃ c : Coordinate T α β, ∀ x, f x = c.eval x := by
  classical
  by_cases hp : ∃ (i : I) (e : α i = β), ∀ x, f x = transport e (x i)
  · obtain ⟨i, e, he⟩ := hp
    exact ⟨Sum.inl ⟨i, e⟩, he⟩
  · let p : ∀ i, T (α i) := fun i ↦ Classical.arbitrary _
    refine ⟨Sum.inr (f p), constant_of_updates f hf p ?_⟩
    intro i x c
    by_cases e : α i = β
    · subst β
      rcases uniform_slices h i f hf with hi | hi
      · exact (hp ⟨i, rfl, hi⟩).elim
      · exact hi x c
    · obtain ⟨d, hd⟩ := h.1 (α i) β
        (TopCat.ofHom ⟨fun a ↦ f (Function.update x i a),
          hf.comp (continuous_const.update i continuous_id)⟩) e
      exact (hd c).trans (by simpa using (hd (x i)).symm)

private def productClass (T : Ordinal.{0} → TopCat.{0}) : ObjectProperty TopCat.{0} :=
  fun X ↦ IsEmpty X ∨ ∃ (I : Type) (α : I → Ordinal.{0}),
    Nonempty (X ≅ TopCat.of (∀ i, T (α i)))

private instance productClass_replete (T : Ordinal.{0} → TopCat.{0}) :
    (productClass T).IsClosedUnderIsomorphisms where
  of_iso e h := by
    rcases h with h | ⟨I, α, ⟨i⟩⟩
    · exact Or.inl ⟨fun x ↦ h.false (e.inv x)⟩
    · exact Or.inr ⟨I, α, ⟨e.symm.trans i⟩⟩

private theorem mem_productClass (T : Ordinal.{0} → TopCat.{0}) (a : Ordinal.{0}) :
    productClass T (T a) :=
  Or.inr ⟨PUnit, fun _ ↦ a, ⟨TopCat.isoOfHomeo (Homeomorph.piUnique (fun _ : PUnit ↦ (T a : Type))).symm⟩⟩

private theorem bool_not_mem_productClass (T : Ordinal.{0} → TopCat.{0})
    [∀ a, ConnectedSpace (T a)] : ¬ productClass T (TopCat.of Bool) := by
  rintro (h | ⟨I, α, ⟨e⟩⟩)
  · exact h.false true
  · let : ConnectedSpace Bool := (TopCat.homeoOfIso e).connectedSpace_iff.mpr inferInstance
    have hc : IsClopen ({true} : Set Bool) := ⟨isClosed_discrete _, isOpen_discrete _⟩
    have hu := hc.eq_univ ⟨true, rfl⟩
    have hn : false ∈ ({true} : Set Bool) := hu ▸ mem_univ false
    exact Bool.false_ne_true hn

private theorem equations_product {I K : Type} {T : Ordinal.{0} → TopCat.{0}}
    {α : I → Ordinal.{0}} {β : K → Ordinal.{0}}
    (l r : ∀ k, Coordinate T α (β k)) :
    productClass T (TopCat.of {x : ∀ i, T (α i) // ∀ k, (l k).eval x = (r k).eval x}) := by
  classical
  let E := {x : ∀ i, T (α i) // ∀ k, (l k).eval x = (r k).eval x}
  by_cases hn : Nonempty E
  · let x₀ := hn.some
    let edge (i j : I) : Prop := ∃ (k : K) (hi : α i = β k) (hj : α j = β k),
      l k = Sum.inl ⟨i, hi⟩ ∧ r k = Sum.inl ⟨j, hj⟩
    let fixed (i : I) : Prop := ∃ (k : K) (hi : α i = β k) (c : T (β k)),
      (l k = Sum.inl ⟨i, hi⟩ ∧ r k = Sum.inr c) ∨
      (l k = Sum.inr c ∧ r k = Sum.inl ⟨i, hi⟩)
    have heq (x : E) (i j : I) (h : edge i j) : HEq (x.1 i) (x.1 j) := by
      obtain ⟨k, hi, hj, hl, hr⟩ := h
      have h := x.2 k
      rw [hl, hr] at h
      exact ((transport_eq_iff hi _ _).mp h).trans
        ((transport_eq_iff hj _ _).mp rfl).symm
    have hfixed (x : E) (i : I) (h : fixed i) : x.1 i = x₀.1 i := by
      obtain ⟨k, hi, c, hh⟩ := h
      have hx := x.2 k
      have hy := x₀.2 k
      rcases hh with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · rw [hl, hr] at hx hy
        exact heq_iff_eq.mp (((transport_eq_iff hi _ _).mp hx).trans
          ((transport_eq_iff hi _ _).mp hy).symm)
      · rw [hl, hr] at hx hy
        exact heq_iff_eq.mp (((transport_eq_iff hi _ _).mp hx.symm).trans
          ((transport_eq_iff hi _ _).mp hy.symm).symm)
    let s : Setoid I := ⟨Relation.EqvGen edge, Relation.EqvGen.is_equivalence edge⟩
    let q (i : I) : Quotient s := Quotient.mk s i
    let free := {c : Quotient s // ∀ i, q i = c → ¬ fixed i}
    have hr (c : Quotient s) : ∃ i, q i = c := Quotient.exists_rep c
    let rep (c : Quotient s) : I := (hr c).choose
    have hrep (c : Quotient s) : q (rep c) = c := (hr c).choose_spec
    have hlabel (i j : I) (h : q i = q j) : α i = α j := by
      have h' : Relation.EqvGen edge i j := Quotient.exact h
      clear h
      induction h' with
      | rel _ _ h =>
        obtain ⟨_, hi, hj, _, _⟩ := h
        exact hi.trans hj.symm
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    have hcoord (x : E) (i j : I) (h : q i = q j) : HEq (x.1 i) (x.1 j) := by
      have h' : Relation.EqvGen edge i j := Quotient.exact h
      clear h
      induction h' with
      | rel i j h => exact heq x i j h
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    let P := ∀ c : free, T (α (rep c.1))
    let take (x : E) : P := fun c ↦ x.1 (rep c.1)
    let fill (y : P) (i : I) : T (α i) :=
      if h : ∀ j, q j = q i → ¬ fixed j then
        transport (hlabel _ _ (hrep (q i))) (y ⟨q i, h⟩)
      else x₀.1 i
    have hfill (y : P) (i j : I) (h : q i = q j) : HEq (fill y i) (fill y j) := by
      have hh : (∀ t, q t = q i → ¬ fixed t) ↔ (∀ t, q t = q j → ¬ fixed t) := by rw [h]
      by_cases hi : ∀ t, q t = q i → ¬ fixed t
      · simp only [fill, dite_eq_left hi, dite_eq_left (hh.mp hi)]
        have e : (⟨q i, hi⟩ : free) = ⟨q j, hh.mp hi⟩ := Subtype.ext h
        exact ((transport_eq_iff _ _ _).mp rfl).symm.trans
          ((dependent_congr y e).trans
            ((transport_eq_iff _ _ _).mp rfl))
      · simpa only [fill, dite_eq_right hi, dite_eq_right (mt hh.mpr hi)] using hcoord x₀ i j h
    have hfill_fixed (y : P) (i : I) (h : fixed i) : fill y i = x₀.1 i :=
      dite_eq_right (fun hi ↦ hi i rfl h)
    have hmem (y : P) (k : K) : (l k).eval (fill y) = (r k).eval (fill y) := by
      have hx := x₀.2 k
      cases hl : l k with
      | inl i =>
        cases hr : r k with
        | inl j =>
          exact heq_iff_eq.mp (((transport_eq_iff i.2 _ _).mp rfl).symm.trans
            ((hfill y i.1 j.1 (Quotient.sound (Relation.EqvGen.rel _ _
              ⟨k, i.2, j.2, hl, hr⟩))).trans ((transport_eq_iff j.2 _ _).mp rfl)))
        | inr c =>
          rw [hl, hr] at hx
          change transport i.2 (fill y i.1) = c
          rw [hfill_fixed y i.1 ⟨k, i.2, c, Or.inl ⟨hl, hr⟩⟩]
          exact hx
      | inr c =>
        cases hr : r k with
        | inl j =>
          rw [hl, hr] at hx
          change c = transport j.2 (fill y j.1)
          rw [hfill_fixed y j.1 ⟨k, j.2, c, Or.inr ⟨hl, hr⟩⟩]
          exact hx
        | inr d =>
          simpa only [hl, hr, Coordinate.eval] using hx
    have hleft (x : E) (i : I) : fill (take x) i = x.1 i := by
      by_cases h : ∀ j, q j = q i → ¬ fixed j
      · simp only [fill, dite_eq_left h]
        exact (transport_eq_iff _ _ _).mpr (hcoord x _ _ (hrep (q i)))
      · simp only [fill, dite_eq_right h]
        push Not at h
        obtain ⟨j, hj, hfix⟩ := h
        exact heq_iff_eq.mp ((hcoord x₀ i j hj.symm).trans
          ((heq_of_eq (hfixed x j hfix).symm).trans (hcoord x j i hj)))
    have hright (y : P) (c : free) : fill y (rep c.1) = y c := by
      have h : ∀ j, q j = q (rep c.1) → ¬ fixed j := fun j hj ↦
        c.2 j (hj.trans (hrep c.1))
      simp only [fill, dite_eq_left h]
      have e : (⟨q (rep c.1), h⟩ : free) = c := Subtype.ext (hrep c.1)
      exact (transport_eq_iff _ _ _).mpr (dependent_congr y e)
    let homeo : E ≃ₜ P :=
      { toFun := take
        invFun := fun y ↦ ⟨fill y, hmem y⟩
        left_inv := fun x ↦ Subtype.ext (funext (hleft x))
        right_inv := fun y ↦ funext (hright y)
        continuous_toFun := continuous_pi fun c ↦
          (continuous_apply (rep c.1)).comp continuous_subtype_val
        continuous_invFun := by
          apply Continuous.subtype_mk
          apply continuous_pi
          intro i
          by_cases h : ∀ j, q j = q i → ¬ fixed j
          · simp only [fill, dite_eq_left h]
            exact (continuous_transport _).comp (continuous_apply (⟨q i, h⟩ : free))
          · simp only [fill, dite_eq_right h]
            exact continuous_const }
    exact Or.inr ⟨free, fun c ↦ α (rep c.1), ⟨TopCat.isoOfHomeo homeo⟩⟩
  · exact Or.inl ⟨fun x ↦ hn ⟨x⟩⟩

/-- Use the coordinate equations of the usual subtype model of a limit in TopCat. -/
private theorem products_limit_closed (T : Ordinal.{0} → TopCat.{0})
    [∀ a, ConnectedSpace (T a)] [∀ a, T2Space (T a)] [∀ a, Nontrivial (T a)]
    (h : StiffMaps T) (J : Type) [SmallCategory J] :
    (productClass T).IsClosedUnderLimitsOfShape J := by
  classical
  constructor
  rintro X ⟨c⟩
  by_cases hEmpty : ∃ j, IsEmpty (c.diag.obj j)
  · obtain ⟨j, hj⟩ := hEmpty
    exact Or.inl ⟨fun x ↦ hj.false (c.π.app j x)⟩
  have hProd (j : J) : ∃ (I : Type) (α : I → Ordinal.{0}),
      Nonempty (c.diag.obj j ≅ TopCat.of (∀ i, T (α i))) :=
    (c.prop_diag_obj j).resolve_left (fun he ↦ hEmpty ⟨j, he⟩)
  choose I α he using hProd
  let P (j : J) := TopCat.of (∀ i, T (α j i))
  let e (j : J) : c.diag.obj j ≅ P j := (he j).some
  let F := c.diag.copyObj P e
  let c' := c.toLimitPresentation.changeDiag (c.diag.isoCopyObj P e).symm
  let D := Σ j, I j
  let γ (d : D) := α d.1 d.2
  let K := Σ i : J, Σ j : J, (i ⟶ j) × I j
  let β (k : K) := α k.2.1 k.2.2.2
  let f (k : K) (x : ∀ d : D, T (γ d)) : T (β k) :=
    F.map k.2.2.1 (fun a ↦ x ⟨k.1, a⟩) k.2.2.2
  have hf (k : K) : Continuous (f k) := by
    exact (continuous_apply _).comp
      ((F.map k.2.2.1).hom.continuous.comp (continuous_pi fun _ ↦ continuous_apply _))
  choose l hl using fun k ↦ projection_or_constant h (f k) (hf k)
  let r (k : K) : Coordinate T γ (β k) := Sum.inl ⟨⟨k.2.1, k.2.2.2⟩, rfl⟩
  let E := {x : ∀ d : D, T (γ d) // ∀ k, (l k).eval x = (r k).eval x}
  have hE : productClass T (TopCat.of E) := equations_product l r
  let homeo : (TopCat.limitCone F).pt ≃ₜ E :=
    { toFun := fun x ↦ ⟨fun d ↦ x.1 d.1 d.2, fun k ↦ by
        rw [← hl k]
        exact congrFun (x.2 k.2.2.1) k.2.2.2⟩
      invFun := fun x ↦ ⟨fun j i ↦ x.1 ⟨j, i⟩, fun {i j} u ↦ by
        funext a
        exact (hl ⟨i, j, u, a⟩ x.1).trans (x.2 ⟨i, j, u, a⟩)⟩
      left_inv := fun x ↦ Subtype.ext rfl
      right_inv := fun x ↦ Subtype.ext (funext fun ⟨_, _⟩ ↦ rfl)
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun d ↦
        (continuous_apply d.2).comp ((continuous_apply d.1).comp continuous_subtype_val)) _
      continuous_invFun := Continuous.subtype_mk (continuous_pi fun j ↦
        continuous_pi fun i ↦ (continuous_apply (⟨j, i⟩ : D)).comp (continuous_subtype_val (p := fun x ↦ ∀ k, (l k).eval x = (r k).eval x))) _ }
  exact (productClass T).prop_of_iso
    ((c'.isLimit.conePointUniqueUpToIso (TopCat.limitConeIsLimit F)).trans
      (TopCat.isoOfHomeo homeo)).symm hE

private def SmallSeparation (T : Ordinal.{0} → TopCat.{0}) : Prop :=
  ∀ (bound : Cardinal.{0}), ℵ₀ ≤ bound → ∃ (γ : Ordinal.{0}) (a b : T γ), a ≠ b ∧
    ∀ (S : Set (T γ)) (ha : a ∈ S) (hb : b ∈ S), #S ≤ bound →
      ∃ U : Set S, IsClopen U ∧ (⟨a, ha⟩ : S) ∈ U ∧ (⟨b, hb⟩ : S) ∉ U

private theorem bool_local_of_separation {T : Ordinal.{0} → TopCat.{0}}
    (sep : SmallSeparation T) (W : MorphismProperty TopCat.{0})
    (hW : ∀ γ, W.isLocal (T γ)) : W.isLocal (TopCat.of Bool) := by
  classical
  intro A B u hu
  let bound := max ℵ₀ #B
  obtain ⟨γ, a, b, hab, hsep⟩ := sep bound (le_max_left _ _)
  let i : TopCat.of Bool ⟶ T γ := TopCat.ofHom
    ⟨fun t ↦ if t then a else b, continuous_of_discreteTopology⟩
  have hi : Function.Injective i := by
    intro x y he
    cases x <;> cases y <;> simp_all [i]
  obtain ⟨hInj, hSurj⟩ := hW γ u hu
  constructor
  · intro f g eq
    have e : f ≫ i = g ≫ i := hInj (by
      change u ≫ (f ≫ i) = u ≫ (g ≫ i)
      change u ≫ f = u ≫ g at eq
      rw [← Category.assoc, ← Category.assoc, eq])
    apply ConcreteCategory.hom_ext
    intro x
    apply hi
    exact ConcreteCategory.congr_hom e x
  · intro f
    obtain ⟨g, hg⟩ := hSurj (f ≫ i)
    let S : Set (T γ) := insert a (insert b (range g))
    have ha : a ∈ S := mem_insert _ _
    have hb : b ∈ S := mem_insert_of_mem _ (mem_insert _ _)
    have hB : #B ≤ bound := le_max_right _ _
    have hlarge : ℵ₀ ≤ bound := le_max_left _ _
    have hadd : bound + 1 = bound := Cardinal.add_eq_left hlarge
      ((Cardinal.natCast_le_aleph0 (n := 1)).trans hlarge)
    have hS : #S ≤ bound := by
      have hinner : #(insert b (range g) : Set (T γ)) ≤ bound := calc
        _ ≤ #(range g) + 1 := Cardinal.mk_insert_le
        _ ≤ bound + 1 := add_le_add_left (Cardinal.mk_range_le.trans hB) 1
        _ = bound := hadd
      calc
        #S ≤ #(insert b (range g) : Set (T γ)) + 1 := Cardinal.mk_insert_le
        _ ≤ bound + 1 := add_le_add_left hinner 1
        _ = bound := hadd
    obtain ⟨U, hU, hUa, hUb⟩ := hsep S ha hb hS
    let g' (x : B) : S := ⟨g x, mem_insert_of_mem _ (mem_insert_of_mem _ ⟨x, rfl⟩)⟩
    have hg' : Continuous g' := g.hom.continuous.subtype_mk _
    let r : S → Bool := U.boolIndicator
    have hr : Continuous r := (continuous_boolIndicator_iff_isClopen U).mpr hU
    refine ⟨TopCat.ofHom ⟨r ∘ g', hr.comp hg'⟩, ?_⟩
    apply ConcreteCategory.hom_ext
    intro x
    have eq := ConcreteCategory.congr_hom hg x
    change g (u x) = i (f x) at eq
    change r (g' (u x)) = f x
    cases hfx : f x
    · have e : g' (u x) = ⟨b, hb⟩ := Subtype.ext (by simpa [hfx, i] using eq)
      rw [e]
      exact (U.notMem_iff_boolIndicator _).mp hUb
    · have e : g' (u x) = ⟨a, ha⟩ := Subtype.ext (by simpa [hfx, i] using eq)
      rw [e]
      exact (U.mem_iff_boolIndicator _).mp hUa

private theorem counterexample_of_separation (T : Ordinal.{0} → TopCat.{0})
    [∀ a, ConnectedSpace (T a)] [∀ a, T2Space (T a)] [∀ a, Nontrivial (T a)]
    (h : StiffMaps T) (sep : SmallSeparation T) :
    ∃ (C : ObjectProperty TopCat.{0}),
      C.IsClosedUnderIsomorphisms ∧
      (∀ (J : Type 0) [SmallCategory J], C.IsClosedUnderLimitsOfShape J) ∧
      ∀ (W : MorphismProperty TopCat.{0}), C ≠ W.isLocal := by
  refine ⟨productClass T, inferInstance, fun J _ ↦ products_limit_closed T h J, ?_⟩
  intro W eq
  apply bool_not_mem_productClass T
  rw [eq]
  exact bool_local_of_separation sep W (fun γ ↦ eq ▸ mem_productClass T γ)

/-! The line and circle constructions of Sections VIII.3–VIII.4. -/

private structure MarkedFactors (I : Type) where
  X : I → TopCat.{0}
  a : ∀ i, X i
  b : ∀ i, X i
  ne : ∀ i, a i ≠ b i

namespace MarkedFactors

variable {I : Type} [LinearOrder I] (D : MarkedFactors I)

/-- A point can have an unfinished coordinate only after all preceding coordinates
have reached their right endpoints, and before any later coordinate has departed. -/
private abbrev Line :=
  {x : ∀ i, D.X i // ∀ ⦃i j⦄, i < j → x i = D.b i ∨ x j = D.a j}

private theorem line_isClosed [∀ i, T2Space (D.X i)] :
    IsClosed {x : ∀ i, D.X i | ∀ ⦃i j⦄, i < j → x i = D.b i ∨ x j = D.a j} := by
  have hc : IsClosed (⋂ (i : I) (j : I) (_ : i < j),
      {x : ∀ k, D.X k | x i = D.b i} ∪ {x | x j = D.a j}) :=
    isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      (isClosed_eq (continuous_apply i) continuous_const).union
        (isClosed_eq (continuous_apply j) continuous_const)
  convert hc using 1
  ext x
  simp

private def start : D.Line := ⟨D.a, fun _ _ _ ↦ Or.inr rfl⟩

private def finish : D.Line := ⟨D.b, fun _ _ _ ↦ Or.inl rfl⟩

private def piece (i : I) (z : D.X i) : D.Line := by
  refine ⟨fun j ↦ if h : j = i then h.symm ▸ z else if j < i then D.b j else D.a j, ?_⟩
  intro j k hjk
  by_cases hk : i < k
  · right
    simp [hk.ne', hk.not_gt]
  · left
    have hj := hjk.trans_le (le_of_not_gt hk)
    simp [hj, hj.ne]

@[simp] private theorem piece_same (i : I) (z : D.X i) : (D.piece i z).1 i = z := by
  simp [piece]

private theorem piece_lt {i j : I} (h : j < i) (z : D.X i) :
    (D.piece i z).1 j = D.b j := by simp [piece, h, h.ne]

private theorem piece_gt {i j : I} (h : i < j) (z : D.X i) :
    (D.piece i z).1 j = D.a j := by simp [piece, h.ne', h.not_gt]

private theorem continuous_piece (i : I) : Continuous (D.piece i) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  change Continuous (fun z : D.X i ↦ (D.piece i z).1 j)
  rcases lt_trichotomy j i with h | rfl | h
  · simpa only [D.piece_lt h] using
      (continuous_const : Continuous (fun _ : D.X i ↦ D.b j))
  · rw [show (fun z : D.X j ↦ (D.piece j z).1 j) = id from funext (D.piece_same j)]
    exact continuous_id
  · simpa only [D.piece_gt h] using
      (continuous_const : Continuous (fun _ : D.X i ↦ D.a j))

private theorem line_eq_piece_or_finish [WellFoundedLT I] (x : D.Line) :
    (∃ i, x = D.piece i (x.1 i)) ∨ x = D.finish := by
  classical
  by_cases hx : ∃ i, x.1 i ≠ D.b i
  · obtain ⟨i, hi, hmin⟩ := wellFounded_lt.has_min {j | x.1 j ≠ D.b j} hx
    left
    refine ⟨i, Subtype.ext (funext fun j ↦ ?_)⟩
    rcases lt_trichotomy j i with hj | rfl | hj
    · rw [D.piece_lt hj]
      by_contra hn
      exact hmin j hn hj
    · exact (D.piece_same _ _).symm
    · rw [D.piece_gt hj]
      exact (x.2 hj).resolve_left hi
  · right
    exact Subtype.ext (funext fun i ↦ not_ne_iff.mp (fun h ↦ hx ⟨i, h⟩))

/-- A vertex belongs to every closed set containing the initial vertex and the
right endpoints of its preceding pieces. A basic neighbourhood tests finitely
many coordinates, so the last preceding coordinate it tests suffices. -/
private theorem vertex_mem_closed (F : Set D.Line) (hF : IsClosed F)
    (hstart : D.start ∈ F) (x : D.Line)
    (hv : ∀ i, x.1 i = D.a i ∨ x.1 i = D.b i)
    (hp : ∀ i, x.1 i = D.b i → D.piece i (D.b i) ∈ F) : x ∈ F := by
  classical
  by_contra hx
  obtain ⟨U, hU, eU⟩ := (Topology.IsInducing.subtypeVal (t := {x : ∀ i, D.X i |
    ∀ ⦃i j⦄, i < j → x i = D.b i ∨ x j = D.a j})).isOpen_iff.mp hF.isOpen_compl
  have hxU : x.1 ∈ U := (Set.ext_iff.mp eU x).mpr hx
  obtain ⟨s, V, hV, hsub⟩ := isOpen_pi_iff.mp hU x.1 hxU
  let t := s.filter (fun i ↦ x.1 i = D.b i)
  have ht (i : I) : i ∈ t ↔ i ∈ s ∧ x.1 i = D.b i := Finset.mem_filter
  have no_match (y : D.Line) (hy : y ∈ F) (hm : ∀ i ∈ s, y.1 i = x.1 i) : False := by
    have h : y ∈ Subtype.val ⁻¹' U := hsub (fun i hi ↦ by rw [hm i hi]; exact (hV i hi).2)
    exact (Set.ext_iff.mp eU y).mp h hy
  by_cases ht' : t.Nonempty
  · let j := t.max' ht'
    have hj : j ∈ t := Finset.max'_mem t ht'
    have hxb := (ht j).mp hj |>.2
    apply no_match _ (hp j hxb)
    intro i hi
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [D.piece_lt hij]
      exact ((x.2 hij).resolve_right (fun h ↦ D.ne j (h.symm.trans hxb))).symm
    · rw [D.piece_same, hxb]
    · rw [D.piece_gt hij]
      exact ((hv i).resolve_right (fun h ↦
        hij.not_ge (Finset.le_max' t i ((ht i).mpr ⟨hi, h⟩)))).symm
  · apply no_match _ hstart
    intro i hi
    exact ((hv i).resolve_right (fun h ↦ ht' ⟨i, (ht i).mpr ⟨hi, h⟩⟩)).symm

private theorem closed_induction [WellFoundedLT I] (F : Set D.Line) (hF : IsClosed F)
    (hstart : D.start ∈ F)
    (hstep : ∀ i, D.piece i (D.a i) ∈ F → ∀ z, D.piece i z ∈ F) :
    ∀ x : D.Line, x ∈ F := by
  have allPieces (i : I) : ∀ z, D.piece i z ∈ F := by
    refine wellFounded_lt.induction (C := fun i : I ↦ ∀ z, D.piece i z ∈ F) i ?_
    intro i ih
    apply hstep i
    apply D.vertex_mem_closed F hF hstart
    · intro j
      rcases lt_trichotomy j i with hj | rfl | hj
      · exact Or.inr (D.piece_lt hj _)
      · exact Or.inl (D.piece_same _ _)
      · exact Or.inl (D.piece_gt hj _)
    · intro j hj
      apply ih j (lt_of_not_ge ?_)
      intro h
      rcases h.eq_or_lt with rfl | h
      · exact D.ne i ((D.piece_same i _).symm.trans hj)
      · exact D.ne j ((D.piece_gt h _).symm.trans hj)
  intro x
  rcases D.line_eq_piece_or_finish x with ⟨i, hi⟩ | rfl
  · exact hi ▸ allPieces i _
  · exact D.vertex_mem_closed F hF hstart _ (fun _ ↦ Or.inr rfl) (fun i _ ↦ allPieces i _)

private theorem eq_of_constant_pieces [WellFoundedLT I]
    {Z : Type} [TopologicalSpace Z] [T2Space Z] (f : D.Line → Z) (hf : Continuous f)
    (h : ∀ i (z : D.X i), f (D.piece i z) = f (D.piece i (D.a i))) :
    ∀ x, f x = f D.start :=
  D.closed_induction {x | f x = f D.start} (isClosed_eq hf continuous_const) rfl
    (fun i hi z ↦ (h i z).trans hi)

private instance [WellFoundedLT I] [∀ i, ConnectedSpace (D.X i)] : ConnectedSpace D.Line where
  toPreconnectedSpace := preconnectedSpace_of_forall_constant fun f hf x y ↦ by
    have h (i : I) (z : D.X i) :
        f (D.piece i z) = f (D.piece i (D.a i)) := by
      let S := (f ∘ D.piece i) ⁻¹' ({true} : Set Bool)
      have hc : IsClopen S := ⟨(isClosed_discrete _).preimage (hf.comp (D.continuous_piece i)),
        (isOpen_discrete _).preimage (hf.comp (D.continuous_piece i))⟩
      rcases isClopen_iff.mp hc with hs | hs
      · have hfalse (w : D.X i) : f (D.piece i w) = false := by
          cases he : f (D.piece i w)
          · rfl
          · have hm : w ∈ S := he
            rw [hs] at hm
            exact hm.elim
        rw [hfalse, hfalse]
      · have htrue (w : D.X i) : f (D.piece i w) = true :=
          show w ∈ S from hs ▸ mem_univ w
        rw [htrue, htrue]
    exact (D.eq_of_constant_pieces f hf h x).trans (D.eq_of_constant_pieces f hf h y).symm
  toNonempty := ⟨D.start⟩

private def ends : Set D.Line := {D.start, D.finish}

private def cycleSetoid : Setoid D.Line where
  r x y := x = y ∨ x ∈ D.ends ∧ y ∈ D.ends
  iseqv := ⟨fun _ ↦ Or.inl rfl, fun h ↦ h.elim (Or.inl ∘ Eq.symm)
    (fun h ↦ Or.inr ⟨h.2, h.1⟩), fun h k ↦ by
      rcases h with rfl | ⟨hx, hy⟩
      · exact k
      · rcases k with rfl | ⟨_, hz⟩
        · exact Or.inr ⟨hx, hy⟩
        · exact Or.inr ⟨hx, hz⟩⟩

private abbrev Circle := Quotient D.cycleSetoid

private def join : D.Line → D.Circle := Quotient.mk D.cycleSetoid

private theorem join_eq {x y : D.Line} :
    D.join x = D.join y ↔ x = y ∨ x ∈ D.ends ∧ y ∈ D.ends :=
  ⟨Quotient.exact, fun h ↦ Quotient.sound (s := D.cycleSetoid) h⟩

private theorem join_ends : D.join D.start = D.join D.finish :=
  D.join_eq.mpr (Or.inr ⟨by simp [ends], by simp [ends]⟩)

private theorem join_quotient : Topology.IsQuotientMap D.join :=
  isQuotientMap_quotient_mk'

private theorem join_closed [∀ i, T2Space (D.X i)] : IsClosedMap D.join := by
  classical
  intro S hS
  apply D.join_quotient.isClosed_preimage.mp
  let L := if (S ∩ D.ends).Nonempty then D.ends else ∅
  have e : D.join ⁻¹' (D.join '' S) = S ∪ L := by
    ext x
    constructor
    · rintro ⟨y, hy, he⟩
      rcases D.join_eq.mp he with rfl | ⟨hye, hxe⟩
      · exact Or.inl hy
      · exact Or.inr (by simpa [L, show (S ∩ D.ends).Nonempty from ⟨y, hy, hye⟩] using hxe)
    · rintro (hx | hx)
      · exact ⟨x, hx, rfl⟩
      · by_cases h : (S ∩ D.ends).Nonempty
        · obtain ⟨y, hy, hye⟩ := h
          have hx' : x ∈ D.ends := by
            simpa [L, show (S ∩ D.ends).Nonempty from ⟨y, hy, hye⟩] using hx
          exact ⟨y, hy, D.join_eq.mpr (Or.inr ⟨hye, hx'⟩)⟩
        · simp [L, h] at hx
  rw [e]
  apply hS.union
  dsimp only [L]
  split
  · exact ((finite_singleton D.finish).insert D.start).isClosed
  · exact isClosed_empty

private instance [∀ i, T2Space (D.X i)] : T2Space D.Circle where
  t2 x y hxy := by
    let F (z : D.Circle) : Set D.Line := D.join ⁻¹' {z}
    have hF (z : D.Circle) : (F z).Finite := by
      obtain ⟨w, rfl⟩ := D.join_quotient.surjective z
      refine (finite_singleton D.finish |>.insert D.start |>.insert w).subset ?_
      intro v hv
      rcases D.join_eq.mp (show D.join v = D.join w from hv) with rfl | h
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ h.1
    have dis : Disjoint (F x) (F y) := by
      apply Set.disjoint_left.mpr
      intro w hw hw'
      exact hxy ((show D.join w = x from hw).symm.trans (show D.join w = y from hw'))
    obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ :=
      SeparatedNhds.of_isCompact_isCompact_isClosed (hF x).isCompact (hF y).isCompact
        (hF y).isClosed dis
    refine ⟨(D.join '' Uᶜ)ᶜ, (D.join '' Vᶜ)ᶜ, (D.join_closed _ hU.isClosed_compl).isOpen_compl,
      (D.join_closed _ hV.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
    · rintro ⟨w, hw, e⟩
      exact hw (hx (show w ∈ F x from e))
    · rintro ⟨w, hw, e⟩
      exact hw (hy (show w ∈ F y from e))
    · apply Set.disjoint_left.mpr
      rintro z hz hz'
      obtain ⟨w, rfl⟩ := D.join_quotient.surjective z
      exact Set.disjoint_left.mp hUV (not_not.mp (fun hw ↦ hz ⟨w, hw, rfl⟩))
        (not_not.mp (fun hw ↦ hz' ⟨w, hw, rfl⟩))

private instance [WellFoundedLT I] [∀ i, ConnectedSpace (D.X i)] : ConnectedSpace D.Circle :=
  D.join_quotient.surjective.connectedSpace D.join_quotient.continuous

private def incl (i : I) (x : D.X i) : D.Circle := D.join (D.piece i x)

private theorem continuous_incl (i : I) : Continuous (D.incl i) :=
  D.join_quotient.continuous.comp (D.continuous_piece i)

private theorem circle_eq_of_constant_pieces [WellFoundedLT I]
    {Z : Type} [TopologicalSpace Z] [T2Space Z] (f : D.Circle → Z) (hf : Continuous f)
    (h : ∀ i (z : D.X i), f (D.incl i z) = f (D.incl i (D.a i))) :
    ∀ x, f x = f (D.join D.start) := by
  intro x
  obtain ⟨y, rfl⟩ := D.join_quotient.surjective x
  exact D.eq_of_constant_pieces (f ∘ D.join) (hf.comp D.join_quotient.continuous) h y

private def interior (i : I) : Set D.Circle :=
  D.join '' {x | x.1 i ≠ D.a i ∧ x.1 i ≠ D.b i}

private theorem preimage_interior (i : I) :
    D.join ⁻¹' D.interior i = {x | x.1 i ≠ D.a i ∧ x.1 i ≠ D.b i} := by
  ext x
  constructor
  · rintro ⟨y, hy, he⟩
    rcases D.join_eq.mp he with rfl | ⟨hh, _⟩
    · exact hy
    · rcases mem_insert_iff.mp hh with rfl | h
      · exact (hy.1 rfl).elim
      · have e : y = D.finish := h
        subst y
        exact (hy.2 rfl).elim
  · intro h
    exact ⟨x, h, rfl⟩

private theorem isOpen_interior [∀ i, T2Space (D.X i)] (i : I) :
    IsOpen (D.interior i) := by
  apply D.join_quotient.isOpen_preimage.mp
  rw [D.preimage_interior]
  exact (isOpen_ne_fun ((continuous_apply i).comp continuous_subtype_val) continuous_const).inter
    (isOpen_ne_fun ((continuous_apply i).comp continuous_subtype_val) continuous_const)

private theorem incl_mem_interior (i : I) {z : D.X i} (ha : z ≠ D.a i) (hb : z ≠ D.b i) :
    D.incl i z ∈ D.interior i := by
  change D.piece i z ∈ D.join ⁻¹' D.interior i
  rw [D.preimage_interior]
  simpa using (show (D.piece i z).1 i ≠ D.a i ∧ (D.piece i z).1 i ≠ D.b i from by simp [ha, hb])

private theorem interior_disjoint {i j : I} (e : i ≠ j) :
    Disjoint (D.interior i) (D.interior j) := by
  apply Set.disjoint_left.mpr
  intro x hi hj
  obtain ⟨y, rfl⟩ := D.join_quotient.surjective x
  have hi' : y ∈ D.join ⁻¹' D.interior i := hi
  have hj' : y ∈ D.join ⁻¹' D.interior j := hj
  rw [D.preimage_interior] at hi' hj'
  rcases lt_or_gt_of_ne e with h | h
  · exact (y.2 h).elim hi'.2 hj'.1
  · exact (y.2 h).elim hj'.2 hi'.1

private theorem incl_not_mem_other_interior {i j : I} (h : j ≠ i) (z : D.X j) :
    D.incl j z ∉ D.interior i := by
  intro hz
  change D.piece j z ∈ D.join ⁻¹' D.interior i at hz
  rw [D.preimage_interior] at hz
  rcases lt_or_gt_of_ne h with hlt | hlt
  · exact hz.1 (D.piece_gt hlt _)
  · exact hz.2 (D.piece_lt hlt _)

private theorem interior_eq_incl {i : I} {x : D.Line}
    (h : D.join x ∈ D.interior i) : x = D.piece i (x.1 i) := by
  change x ∈ D.join ⁻¹' D.interior i at h
  rw [D.preimage_interior] at h
  apply Subtype.ext
  funext j
  rcases lt_trichotomy j i with hj | rfl | hj
  · exact ((x.2 hj).resolve_right h.1).trans (D.piece_lt hj _).symm
  · exact (D.piece_same _ _).symm
  · exact ((x.2 hj).resolve_left h.2).trans (D.piece_gt hj _).symm

private def cut (i : I) : Set D.Circle := (D.interior i)ᶜ

private theorem preimage_cut (i : I) :
    D.join ⁻¹' D.cut i = {x | x.1 i = D.a i} ∪ {x | x.1 i = D.b i} := by
  change (D.join ⁻¹' D.interior i)ᶜ = _
  rw [D.preimage_interior]
  ext x
  change ¬(x.1 i ≠ D.a i ∧ x.1 i ≠ D.b i) ↔ x.1 i = D.a i ∨ x.1 i = D.b i
  tauto

private theorem isClosed_preimage_cut [∀ i, T2Space (D.X i)] (i : I) :
    IsClosed (D.join ⁻¹' D.cut i) := by
  rw [D.preimage_cut]
  exact (isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const).union
    (isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const)

private def cutJoin (i : I) (x : D.join ⁻¹' D.cut i) : D.cut i := ⟨D.join x.1, x.2⟩

private theorem cutJoin_quotient [∀ i, T2Space (D.X i)] (i : I) :
    Topology.IsQuotientMap (D.cutJoin i) := by
  refine (D.join_closed.mapsToRestrict (D.isClosed_preimage_cut i) (fun _ h ↦ h)).isQuotientMap
    (D.join_quotient.continuous.restrictPreimage) ?_
  intro x
  obtain ⟨y, ey⟩ := D.join_quotient.surjective x.1
  exact ⟨⟨y, show D.join y ∈ D.cut i from ey.symm ▸ x.2⟩, Subtype.ext ey⟩

private def cutValue (i j : I) (x : D.Line) : D.X j := by
  classical
  exact if x.1 i = D.a i then
    if j < i then x.1 j else D.b j
  else
    if j < i then D.a j else x.1 j

private theorem continuousOn_cutValue [∀ i, T2Space (D.X i)] (i j : I) :
    ContinuousOn (D.cutValue i j) (D.join ⁻¹' D.cut i) := by
  classical
  rw [D.preimage_cut]
  refine ContinuousOn.union_of_isClosed ?_ ?_
    (isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const)
    (isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const)
  · by_cases h : j < i
    · exact ((continuous_apply j).comp continuous_subtype_val).continuousOn.congr
        (fun x hx ↦ by simp [cutValue, show x.1 i = D.a i from hx, h])
    · exact (continuous_const : Continuous (fun _ : D.Line ↦ D.b j)).continuousOn.congr
        (fun x hx ↦ by simp [cutValue, show x.1 i = D.a i from hx, h])
  · have hn (x : D.Line) (hx : x.1 i = D.b i) : x.1 i ≠ D.a i := by rw [hx]; exact (D.ne i).symm
    by_cases h : j < i
    · exact (continuous_const : Continuous (fun _ : D.Line ↦ D.a j)).continuousOn.congr
        (fun x hx ↦ by simp [cutValue, hn x hx, h])
    · exact ((continuous_apply j).comp continuous_subtype_val).continuousOn.congr
        (fun x hx ↦ by simp [cutValue, hn x hx, h])

private theorem cutValue_ends (i j : I) :
    D.cutValue i j D.start = D.cutValue i j D.finish := by
  by_cases h : j < i <;> simp [cutValue, start, finish, (D.ne i).symm, h]

private def cutProj [∀ i, T2Space (D.X i)] (i j : I) (x : D.cut i) : D.X j :=
  D.cutValue i j ((D.cutJoin_quotient i).surjective x).choose.1

private theorem cutProj_apply [∀ i, T2Space (D.X i)] {i j : I}
    (x : D.join ⁻¹' D.cut i) : D.cutProj i j (D.cutJoin i x) = D.cutValue i j x.1 := by
  let y := ((D.cutJoin_quotient i).surjective (D.cutJoin i x)).choose
  have e : D.join y.1 = D.join x.1 :=
    congrArg Subtype.val ((D.cutJoin_quotient i).surjective (D.cutJoin i x)).choose_spec
  change D.cutValue i j y.1 = D.cutValue i j x.1
  rcases D.join_eq.mp e with h | ⟨hy, hx⟩
  · rw [h]
  · rcases (show y.1 = D.start ∨ y.1 = D.finish by simpa [ends] using hy) with h | h <;>
      rcases (show x.1 = D.start ∨ x.1 = D.finish by simpa [ends] using hx) with h' | h' <;>
      rw [h, h'] <;> first | exact D.cutValue_ends i j | exact (D.cutValue_ends i j).symm

private theorem continuous_cutProj [∀ i, T2Space (D.X i)] (i j : I) :
    Continuous (D.cutProj i j) := by
  apply (D.cutJoin_quotient i).continuous_iff.mpr
  have e : D.cutProj i j ∘ D.cutJoin i = fun x : D.join ⁻¹' D.cut i ↦ D.cutValue i j x.1 :=
    funext D.cutProj_apply
  rw [e]
  exact continuousOn_iff_continuous_domRestrict.mp (D.continuousOn_cutValue i j)

private theorem cut_cases {i : I} {x : D.Line} (h : D.join x ∈ D.cut i) :
    x.1 i = D.a i ∨ x.1 i = D.b i := by
  change x ∈ D.join ⁻¹' D.cut i at h
  rw [D.preimage_cut] at h
  exact h

private theorem cutProj_ext [∀ i, T2Space (D.X i)] {i : I} {s t : D.cut i}
    (h : ∀ j, j ≠ i → D.cutProj i j s = D.cutProj i j t) : s = t := by
  obtain ⟨x, rfl⟩ := (D.cutJoin_quotient i).surjective s
  obtain ⟨y, rfl⟩ := (D.cutJoin_quotient i).surjective t
  have e (j : I) (hj : j ≠ i) := h j hj
  simp only [D.cutProj_apply] at e
  apply Subtype.ext
  change D.join x.1 = D.join y.1
  rcases D.cut_cases x.2 with hx | hx <;> rcases D.cut_cases y.2 with hy | hy
  · congr 1
    apply Subtype.ext
    funext j
    rcases lt_trichotomy j i with hj | rfl | hj
    · simpa [cutValue, hx, hy, hj] using e j hj.ne
    · exact hx.trans hy.symm
    · exact ((x.1.2 hj).resolve_left (fun he ↦ D.ne i (hx.symm.trans he))).trans
        ((y.1.2 hj).resolve_left (fun he ↦ D.ne i (hy.symm.trans he))).symm
  · have ex : x.1 = D.start := by
      apply Subtype.ext
      funext j
      rcases lt_trichotomy j i with hj | rfl | hj
      · simpa [cutValue, hx, hy, (D.ne i).symm, hj, start] using e j hj.ne
      · exact hx
      · exact (x.1.2 hj).resolve_left (fun he ↦ D.ne i (hx.symm.trans he))
    have ey : y.1 = D.finish := by
      apply Subtype.ext
      funext j
      rcases lt_trichotomy j i with hj | rfl | hj
      · exact (y.1.2 hj).resolve_right (fun he ↦ D.ne i (he.symm.trans hy))
      · exact hy
      · simpa [cutValue, hx, hy, (D.ne i).symm, hj.not_gt, finish] using (e j hj.ne').symm
    rw [ex, ey, D.join_ends]
  · have ex : x.1 = D.finish := by
      apply Subtype.ext
      funext j
      rcases lt_trichotomy j i with hj | rfl | hj
      · exact (x.1.2 hj).resolve_right (fun he ↦ D.ne i (he.symm.trans hx))
      · exact hx
      · simpa [cutValue, hx, hy, (D.ne i).symm, hj.not_gt, finish] using e j hj.ne'
    have ey : y.1 = D.start := by
      apply Subtype.ext
      funext j
      rcases lt_trichotomy j i with hj | rfl | hj
      · simpa [cutValue, hx, hy, (D.ne i).symm, hj, start] using (e j hj.ne).symm
      · exact hy
      · exact (y.1.2 hj).resolve_left (fun he ↦ D.ne i (hy.symm.trans he))
    rw [ex, ey, D.join_ends]
  · congr 1
    apply Subtype.ext
    funext j
    rcases lt_trichotomy j i with hj | rfl | hj
    · exact ((x.1.2 hj).resolve_right (fun he ↦ D.ne i (he.symm.trans hx))).trans
        ((y.1.2 hj).resolve_right (fun he ↦ D.ne i (he.symm.trans hy))).symm
    · exact hx.trans hy.symm
    · simpa [cutValue, hx, hy, (D.ne i).symm, hj.not_gt] using e j hj.ne'

private theorem cutProj_interior [∀ i, T2Space (D.X i)] {i j : I} (x : D.cut i)
    {z : D.X j} (ha : z ≠ D.a j) (hb : z ≠ D.b j) (hz : D.cutProj i j x = z) :
    x.1 = D.incl j z := by
  obtain ⟨y, rfl⟩ := (D.cutJoin_quotient i).surjective x
  rw [D.cutProj_apply] at hz
  have hcoord : y.1.1 j = z := by
    rcases D.cut_cases y.2 with hy | hy <;> by_cases hj : j < i
    · simpa [cutValue, hy, hj] using hz
    · exact (hb (by simpa [cutValue, hy, hj] using hz.symm)).elim
    · exact (ha (by simpa [cutValue, hy, (D.ne i).symm, hj] using hz.symm)).elim
    · simpa [cutValue, hy, (D.ne i).symm, hj] using hz
  have hmem : D.join y.1 ∈ D.interior j := by
    change y.1 ∈ D.join ⁻¹' D.interior j
    rw [D.preimage_interior]
    exact ⟨hcoord.trans_ne ha, hcoord.trans_ne hb⟩
  change D.join y.1 = D.join (D.piece j z)
  exact congrArg D.join ((D.interior_eq_incl hmem).trans (congrArg (D.piece j) hcoord))

private def clipLeft (i : I) (x : D.Line) : D.Line :=
  ⟨fun j ↦ if j < i then x.1 j else D.a j, fun {j k} h ↦ by
    by_cases hk : k < i
    · simpa [hk, h.trans hk] using x.2 h
    · exact Or.inr (ite_eq_right hk)⟩

private def clipRight (i : I) (x : D.Line) : D.Line :=
  ⟨fun j ↦ if i < j then x.1 j else D.b j, fun {j k} h ↦ by
    by_cases hj : i < j
    · simpa [hj, hj.trans h] using x.2 h
    · exact Or.inl (ite_eq_right hj)⟩

private theorem continuous_clipLeft (i : I) : Continuous (D.clipLeft i) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  change Continuous (fun x : D.Line ↦ if j < i then x.1 j else D.a j)
  split
  · exact (continuous_apply j).comp continuous_subtype_val
  · exact continuous_const

private theorem continuous_clipRight (i : I) : Continuous (D.clipRight i) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  change Continuous (fun x : D.Line ↦ if i < j then x.1 j else D.b j)
  split
  · exact (continuous_apply j).comp continuous_subtype_val
  · exact continuous_const

private theorem clipLeft_eq {i : I} {x : D.Line} (h : x.1 i = D.a i) : D.clipLeft i x = x := by
  apply Subtype.ext
  funext j
  change (if j < i then x.1 j else D.a j) = x.1 j
  rcases lt_trichotomy j i with hj | rfl | hj
  · rw [ite_eq_left hj]
  · simpa using h.symm
  · rw [ite_eq_right hj.not_gt]
    exact ((x.2 hj).resolve_left (fun hb ↦ D.ne i (h.symm.trans hb))).symm

private theorem clipRight_eq {i : I} {x : D.Line} (h : x.1 i = D.b i) : D.clipRight i x = x := by
  apply Subtype.ext
  funext j
  change (if i < j then x.1 j else D.b j) = x.1 j
  rcases lt_trichotomy j i with hj | rfl | hj
  · rw [ite_eq_right hj.not_gt]
    exact ((x.2 hj).resolve_right (fun ha ↦ D.ne i (ha.symm.trans h))).symm
  · simpa using h.symm
  · rw [ite_eq_left hj]

private theorem equal_endpoints_of_other_pieces_constant [WellFoundedLT I]
    {Z : Type} [TopologicalSpace Z] [T2Space Z] (f : D.Circle → Z) (hf : Continuous f)
    (i : I) (h : ∀ j, j ≠ i → ∀ z, f (D.incl j z) = f (D.incl j (D.a j))) :
    f (D.incl i (D.a i)) = f (D.incl i (D.b i)) := by
  let g := f ∘ D.join
  have hg := hf.comp D.join_quotient.continuous
  have hl := D.eq_of_constant_pieces (g ∘ D.clipLeft i) (hg.comp (D.continuous_clipLeft i))
  have hr := D.eq_of_constant_pieces (g ∘ D.clipRight i) (hg.comp (D.continuous_clipRight i))
  have clip_left (j : I) (z : D.X j) :
      g (D.clipLeft i (D.piece j z)) = g (D.clipLeft i (D.piece j (D.a j))) := by
    by_cases hj : j < i
    · rw [D.clipLeft_eq (D.piece_gt hj _), D.clipLeft_eq (D.piece_gt hj _)]
      exact h j hj.ne z
    · congr 1
      apply Subtype.ext
      funext k
      change (if k < i then (D.piece j z).1 k else D.a k) =
        (if k < i then (D.piece j (D.a j)).1 k else D.a k)
      split
      · rename_i hk
        rw [D.piece_lt (hk.trans_le (le_of_not_gt hj)), D.piece_lt (hk.trans_le (le_of_not_gt hj))]
      · rfl
  have clip_right (j : I) (z : D.X j) :
      g (D.clipRight i (D.piece j z)) = g (D.clipRight i (D.piece j (D.a j))) := by
    by_cases hj : i < j
    · rw [D.clipRight_eq (D.piece_lt hj _), D.clipRight_eq (D.piece_lt hj _)]
      exact h j hj.ne' z
    · congr 1
      apply Subtype.ext
      funext k
      change (if i < k then (D.piece j z).1 k else D.b k) =
        (if i < k then (D.piece j (D.a j)).1 k else D.b k)
      split
      · rename_i hk
        rw [D.piece_gt ((le_of_not_gt hj).trans_lt hk), D.piece_gt ((le_of_not_gt hj).trans_lt hk)]
      · rfl
  have leftEq := hl clip_left (D.piece i (D.a i))
  have rightEq := (hr clip_right (D.piece i (D.b i))).trans (hr clip_right D.finish).symm
  change g (D.clipLeft i _) = g (D.clipLeft i D.start) at leftEq
  change g (D.clipRight i _) = g (D.clipRight i D.finish) at rightEq
  rw [D.clipLeft_eq (D.piece_same _ _), D.clipLeft_eq (x := D.start) rfl] at leftEq
  rw [D.clipRight_eq (D.piece_same _ _), D.clipRight_eq (x := D.finish) rfl] at rightEq
  exact leftEq.trans ((congrArg f D.join_ends).trans rightEq.symm)

private def middle (i j : I) : Set D.Circle :=
  D.join '' {x | x.1 i = D.b i ∧ x.1 j = D.a j}

private def outer (i j : I) : Set D.Circle :=
  D.join '' {x | x.1 i = D.a i ∨ x.1 j = D.b j}

private theorem middle_mem {i j : I} {x : D.Line} :
    D.join x ∈ D.middle i j ↔ x.1 i = D.b i ∧ x.1 j = D.a j := by
  constructor
  · rintro ⟨y, hy, eq⟩
    rcases D.join_eq.mp eq with rfl | ⟨he, _⟩
    · exact hy
    · rcases (show y = D.start ∨ y = D.finish by simpa [ends] using he) with rfl | rfl
      · exact (D.ne i hy.1).elim
      · exact ((D.ne j).symm hy.2).elim
  · intro h
    exact ⟨x, h, rfl⟩

private theorem middle_outer_disjoint (i j : I) : Disjoint (D.middle i j) (D.outer i j) := by
  apply Set.disjoint_left.mpr
  rintro _ hx ⟨y, hy, rfl⟩
  obtain ⟨hi, hj⟩ := D.middle_mem.mp hx
  exact hy.elim (fun h ↦ D.ne i (h.symm.trans hi)) (fun h ↦ D.ne j (hj.symm.trans h))

private theorem clopen_middle [∀ i, T2Space (D.X i)] {i j : I} {S : Set D.Circle}
    (hS : ∀ x ∈ S, x ∉ D.interior i ∧ x ∉ D.interior j) :
    IsClopen (Subtype.val ⁻¹' D.middle i j : Set S) := by
  have hclosed (k : I) (c : D.X k) : IsClosed {x : D.Line | x.1 k = c} :=
    isClosed_eq ((continuous_apply k).comp continuous_subtype_val) continuous_const
  have hm : IsClosed (D.middle i j) := D.join_closed _ ((hclosed i _).inter (hclosed j _))
  have ho : IsClosed (D.outer i j) := D.join_closed _ ((hclosed i _).union (hclosed j _))
  have e : (Subtype.val ⁻¹' D.middle i j : Set S)ᶜ = Subtype.val ⁻¹' D.outer i j := by
    ext x
    constructor
    · intro hn
      obtain ⟨y, ey⟩ := D.join_quotient.surjective x.1
      have hs := hS x.1 x.2
      rw [← ey] at hs
      rcases D.cut_cases hs.1 with hi | hi
      · exact ⟨y, Or.inl hi, ey⟩
      · rcases D.cut_cases hs.2 with hj | hj
        · exact (hn ⟨y, ⟨hi, hj⟩, ey⟩).elim
        · exact ⟨y, Or.inr hj, ey⟩
    · exact fun ho hm ↦ Set.disjoint_left.mp (D.middle_outer_disjoint i j) hm ho
  have hop := (ho.preimage (continuous_subtype_val : Continuous (Subtype.val : S → D.Circle))).isOpen_compl
  rw [← e, compl_compl] at hop
  exact ⟨hm.preimage continuous_subtype_val, hop⟩

/-- A small subset cannot meet every interior along an embedded block of pieces. -/
private theorem misses_interior {A : Type} (e : A ↪ I) {S : Set D.Circle} (h : #S < #A) :
    ∃ i : A, ∀ x ∈ S, x ∉ D.interior (e i) := by
  classical
  by_contra hn
  push Not at hn
  choose x hx hmem using hn
  let f (i : A) : S := ⟨x i, hx i⟩
  have hf : Function.Injective f := by
    intro i j he
    by_contra hij
    have eq : x i = x j := congrArg Subtype.val he
    exact Set.disjoint_left.mp (D.interior_disjoint (e.injective.ne hij)) (hmem i) (eq ▸ hmem j)
  exact h.not_ge (Cardinal.mk_le_of_injective hf)

private theorem neighborhood_test [∀ i, T2Space (D.X i)] (i : I)
    (φ : ContinuousMap (D.X i) (Set.Icc (0 : ℝ) 1))
    (ha : φ (D.a i) = 1) (hb : φ (D.b i) = 1) :
    ∃ w : ContinuousMap D.Circle (Set.Icc (0 : ℝ) 1),
      (∀ x ∉ D.interior i, w x = 1) ∧ ∀ z : D.X i, w (D.incl i z) = φ z := by
  let f (x : D.Line) := φ (x.1 i)
  have hf : Continuous f := φ.continuous.comp ((continuous_apply i).comp continuous_subtype_val)
  have h (x y : D.Line) (e : D.cycleSetoid x y) : f x = f y := by
    rcases e with rfl | ⟨hx, hy⟩
    · rfl
    · rcases (show x = D.start ∨ x = D.finish by simpa [ends] using hx) with rfl | rfl <;>
        rcases (show y = D.start ∨ y = D.finish by simpa [ends] using hy) with rfl | rfl <;>
        simp [f, start, finish, ha, hb]
  refine ⟨⟨Quotient.lift f h, hf.quotient_lift h⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, rfl⟩ := D.join_quotient.surjective x
    change φ (y.1 i) = 1
    exact (D.cut_cases hx).elim (fun e ↦ (congrArg φ e).trans ha)
      (fun e ↦ (congrArg φ e).trans hb)
  · intro z
    change φ ((D.piece i z).1 i) = φ z
    rw [D.piece_same]

end MarkedFactors

private abbrev CircleIndex (κ : Cardinal.{0}) :=
  κ.ord.ToType ⊕ₗ κ.ord.ToType

private def leftIndex (κ : Cardinal.{0}) : κ.ord.ToType ↪ CircleIndex κ :=
  ⟨Sum.inlₗ, Sum.inl_injective⟩

private def rightIndex (κ : Cardinal.{0}) : κ.ord.ToType ↪ CircleIndex κ :=
  ⟨Sum.inrₗ, Sum.inr_injective⟩

private def firstIndex (κ : Cardinal.{0}) (h : ℵ₀ ≤ κ) : κ.ord.ToType :=
  Ordinal.ToType.mk ⟨0, Cardinal.ord_pos.mpr (aleph0_pos.trans_le h)⟩

private theorem firstIndex_le {κ : Cardinal.{0}} (h : ℵ₀ ≤ κ) (i : κ.ord.ToType) :
    firstIndex κ h ≤ i := by
  change Ordinal.ToType.mk _ ≤ i
  rw [← Ordinal.ToType.mk.apply_symm_apply i, OrderIso.le_iff_le]
  change (0 : Ordinal.{0}) ≤ (Ordinal.ToType.mk.symm i).1
  exact bot_le

private def PoorSeparation (M : Ordinal.{0} → TopCat.{0}) (μ : Cardinal.{0}) : Prop :=
  ∀ (γ : Ordinal.{0}) (x y : M γ), x ≠ y →
    ∃ (S : Set (M γ)) (hx : x ∈ S) (hy : y ∈ S), #S ≤ μ ∧
      ∀ U : Set S, IsClopen U → (⟨x, hx⟩ : S) ∈ U → (⟨y, hy⟩ : S) ∈ U

private theorem poor_of_not_small {M : Ordinal.{0} → TopCat.{0}}
    (h : ¬ SmallSeparation M) : ∃ μ, ℵ₀ ≤ μ ∧ PoorSeparation M μ := by
  classical
  unfold SmallSeparation at h
  push Not at h
  obtain ⟨μ, hμ, h⟩ := h
  refine ⟨μ, hμ, ?_⟩
  intro γ x y hxy
  obtain ⟨S, hx, hy, hS, hU⟩ := h γ x y hxy
  exact ⟨S, hx, hy, hS, hU⟩

namespace MarkedFactors

private theorem wide_separation {κ : Cardinal.{0}} (D : MarkedFactors (CircleIndex κ))
    [∀ i, T2Space (D.X i)] (hκ : ℵ₀ ≤ κ) :
    ∃ a b : D.Circle, a ≠ b ∧
      ∀ (S : Set D.Circle) (ha : a ∈ S) (hb : b ∈ S), #S < κ →
        ∃ U : Set S, IsClopen U ∧ (⟨a, ha⟩ : S) ∈ U ∧ (⟨b, hb⟩ : S) ∉ U := by
  let m := rightIndex κ (firstIndex κ hκ)
  let a := D.incl m (D.a m)
  let b := D.join D.start
  have ha (i j : κ.ord.ToType) : a ∈ D.middle (leftIndex κ i) (rightIndex κ j) := by
    apply D.middle_mem.mpr
    refine ⟨D.piece_lt (Sum.Lex.inl_lt_inr _ _) _, ?_⟩
    rcases (firstIndex_le hκ j).eq_or_lt with eq | lt
    · subst j
      exact D.piece_same _ _
    · exact D.piece_gt (Sum.Lex.inr_lt_inr_iff.mpr lt) _
  have hb (i j : κ.ord.ToType) : b ∉ D.middle (leftIndex κ i) (rightIndex κ j) :=
    fun h ↦ D.ne (leftIndex κ i) (D.middle_mem.mp h).1
  refine ⟨a, b, fun e ↦ hb _ _ (e ▸ ha (firstIndex κ hκ) (firstIndex κ hκ)), ?_⟩
  intro S hSa hSb hS
  have hS' : #S < #κ.ord.ToType := by simpa only [mk_toType, card_ord] using hS
  obtain ⟨i, hi⟩ := D.misses_interior (leftIndex κ) hS'
  obtain ⟨j, hj⟩ := D.misses_interior (rightIndex κ) hS'
  exact ⟨Subtype.val ⁻¹' D.middle (leftIndex κ i) (rightIndex κ j),
    D.clopen_middle (fun x hx ↦ ⟨hi x hx, hj x hx⟩), ha i j, hb i j⟩

private theorem map_misses_cut {κ μ : Cardinal.{0}} (D : MarkedFactors (CircleIndex κ))
    [∀ i, T2Space (D.X i)] {M : Ordinal.{0} → TopCat.{0}}
    (hp : PoorSeparation M μ) (hμκ : μ < κ) (hκ : ℵ₀ ≤ κ)
    {γ : Ordinal.{0}} (f : M γ → D.Circle) (hf : Continuous f) :
    ∃ i, ∀ x, f x ∈ D.cut i := by
  classical
  let o := firstIndex κ hκ
  by_contra hn
  push Not at hn
  obtain ⟨x, hxc⟩ := hn (leftIndex κ o)
  obtain ⟨y, hyc⟩ := hn (rightIndex κ o)
  have hx : f x ∈ D.interior (leftIndex κ o) := by simpa [cut] using hxc
  have hy : f y ∈ D.interior (rightIndex κ o) := by simpa [cut] using hyc
  have hxy : y ≠ x := fun e ↦ Set.disjoint_left.mp (D.interior_disjoint
    (Sum.Lex.inl_lt_inr o o).ne) hx (e ▸ hy)
  obtain ⟨S, hSy, hSx, hS, hU⟩ := hp γ y x hxy
  let S' := f '' S
  have hS' : #S' < #κ.ord.ToType := by
    rw [mk_toType, card_ord]
    exact (Cardinal.mk_image_le.trans hS).trans_lt hμκ
  obtain ⟨i, hi⟩ := D.misses_interior (leftIndex κ) hS'
  obtain ⟨j, hj⟩ := D.misses_interior (rightIndex κ) hS'
  have hxi : leftIndex κ o < leftIndex κ i := by
    apply Sum.Lex.inl_lt_inl_iff.mpr
    refine lt_of_le_of_ne (firstIndex_le hκ i) (fun e ↦ ?_)
    exact hi (f x) ⟨x, hSx, rfl⟩ (e ▸ hx)
  have hyj : rightIndex κ o < rightIndex κ j := by
    apply Sum.Lex.inr_lt_inr_iff.mpr
    refine lt_of_le_of_ne (firstIndex_le hκ j) (fun e ↦ ?_)
    exact hj (f y) ⟨y, hSy, rfl⟩ (e ▸ hy)
  let f' (z : S) : S' := ⟨f z.1, ⟨z.1, z.2, rfl⟩⟩
  have hf' : Continuous f' := (hf.comp continuous_subtype_val).subtype_mk _
  let U : Set S' := Subtype.val ⁻¹' D.middle (leftIndex κ i) (rightIndex κ j)
  have hcl : IsClopen U := D.clopen_middle (fun z hz ↦ ⟨hi z hz, hj z hz⟩)
  have hfy : f y ∈ D.middle (leftIndex κ i) (rightIndex κ j) := by
    obtain ⟨p, ep⟩ := D.join_quotient.surjective (f y)
    rw [← ep] at hy ⊢
    rw [D.interior_eq_incl hy]
    exact D.middle_mem.mpr ⟨D.piece_lt (Sum.Lex.inl_lt_inr _ _) _, D.piece_gt hyj _⟩
  have hfx : f x ∉ D.middle (leftIndex κ i) (rightIndex κ j) := by
    obtain ⟨p, ep⟩ := D.join_quotient.surjective (f x)
    rw [← ep] at hx ⊢
    rw [D.interior_eq_incl hx]
    intro h
    exact D.ne (leftIndex κ i) ((D.piece_gt hxi _).symm.trans (D.middle_mem.mp h).1)
  exact hfx (hU (f' ⁻¹' U) (hcl.preimage hf') hfy)

end MarkedFactors

private theorem unmarked_dense {X : Type} [TopologicalSpace X] [T2Space X]
    [ConnectedSpace X] [Nontrivial X] (a b : X) : Dense {z | z ≠ a ∧ z ≠ b} := by
  classical
  convert (dense_univ.sdiff_finset ({a, b} : Finset X)) using 1
  ext z
  simp

private abbrev marking (M : Ordinal.{0} → TopCat.{0}) [∀ a, Nontrivial (M a)]
    {I : Type} (tag : I → Ordinal.{0}) : MarkedFactors I where
  X i := M (tag i)
  a i := (exists_pair_ne (M (tag i))).choose
  b i := (exists_pair_ne (M (tag i))).choose_spec.choose
  ne i := (exists_pair_ne (M (tag i))).choose_spec.choose_spec

section CircleMaps

open MarkedFactors

variable {M : Ordinal.{0} → TopCat.{0}} [∀ a, Nontrivial (M a)]
  [∀ a, ConnectedSpace (M a)] [∀ a, T2Space (M a)]

/-- Lemma VIII.4.1. A nonconstant map into a circle includes its uniquely
matching factor. -/
private theorem factor_to_circle (rigid : StiffMaps M) {κ μ : Cardinal.{0}} {tag : CircleIndex κ → Ordinal.{0}}
    (hp : PoorSeparation M μ) (hμκ : μ < κ) (hκ : ℵ₀ ≤ κ) {γ : Ordinal.{0}}
    (f : M γ → (marking M tag).Circle) (hf : Continuous f) :
    (∃ c, ∀ x, f x = c) ∨
      ∃ (j : CircleIndex κ) (e : γ = tag j),
        ∀ x, f x = (marking M tag).incl j (transport e x) := by
  classical
  let D := marking M tag
  obtain ⟨i, hi⟩ := D.map_misses_cut hp hμκ hκ f hf
  let f' (x : M γ) : D.cut i := ⟨f x, hi x⟩
  have hf' : Continuous f' := hf.subtype_mk _
  let g (j : CircleIndex κ) : M γ ⟶ M (tag j) :=
    TopCat.ofHom ⟨D.cutProj i j ∘ f', (D.continuous_cutProj i j).comp hf'⟩
  by_cases he : ∃ (j : CircleIndex κ) (e : γ = tag j),
      j ≠ i ∧ ∀ x, g j x = transport e x
  · obtain ⟨j, e, _, hg⟩ := he
    subst γ
    right
    refine ⟨j, rfl, congrFun (hf.ext_on (unmarked_dense (D.a j) (D.b j))
      (D.continuous_incl j) ?_)⟩
    intro z hz
    exact D.cutProj_interior (f' z) hz.1 hz.2 (hg z)
  · left
    let x₀ : M γ := Classical.arbitrary _
    refine ⟨f x₀, fun x ↦ congrArg Subtype.val
      (D.cutProj_ext (s := f' x) (t := f' x₀) ?_)⟩
    intro j hj
    change g j x = g j x₀
    by_cases e : γ = tag j
    · subst γ
      rcases rigid.2 (tag j) (g j) with hid | ⟨c, hc⟩
      · exact (he ⟨j, rfl, hj, hid⟩).elim
      · exact (hc x).trans (hc x₀).symm
    · obtain ⟨c, hc⟩ := rigid.1 γ (tag j) (g j) e
      exact (hc x).trans (hc x₀).symm

omit [∀ a, ConnectedSpace (M a)] in
/-- Lemma VIII.4.2. Cutting at the matching piece forces its endpoints to have
equal images, so a map out of the circle is constant on that piece too. -/
private theorem circle_to_factor (rigid : StiffMaps M) {I : Type} [LinearOrder I] [WellFoundedLT I]
    {tag : I → Ordinal.{0}} (htag : Function.Injective tag) {γ : Ordinal.{0}}
    (f : (marking M tag).Circle → M γ) (hf : Continuous f) : ∃ c, ∀ x, f x = c := by
  let D := marking M tag
  let g (j : I) : M (tag j) ⟶ M γ := TopCat.ofHom
    ⟨f ∘ D.incl j, hf.comp (D.continuous_incl j)⟩
  have hconst (j : I) (hj : tag j ≠ γ) (x : D.X j) :
      f (D.incl j x) = f (D.incl j (D.a j)) := by
    obtain ⟨c, hc⟩ := rigid.1 (tag j) γ (g j) hj
    exact (hc x).trans (hc (D.a j)).symm
  refine ⟨f (D.join D.start), D.circle_eq_of_constant_pieces f hf ?_⟩
  intro j z
  by_cases e : tag j = γ
  · subst γ
    have he := D.equal_endpoints_of_other_pieces_constant f hf j
      (fun k hk ↦ hconst k (htag.ne hk))
    rcases rigid.2 (tag j) (g j) with hid | ⟨c, hc⟩
    · exact (D.ne j ((hid (D.a j)).symm.trans (he.trans (hid (D.b j))))).elim
    · exact (hc z).trans (hc (D.a j)).symm
  · exact hconst j e z

/-- Distinct circles whose labels are disjoint have only constant maps. -/
private theorem maps_between_circles (rigid : StiffMaps M) {κ κ' μ : Cardinal.{0}}
    {tag : CircleIndex κ → Ordinal.{0}} {tag' : CircleIndex κ' → Ordinal.{0}}
    (hp : PoorSeparation M μ) (hμκ' : μ < κ') (hκ' : ℵ₀ ≤ κ')
    (hdis : ∀ i j, tag i ≠ tag' j)
    (f : (marking M tag).Circle → (marking M tag').Circle) (hf : Continuous f) :
    ∃ c, ∀ x, f x = c := by
  let D := marking M tag
  refine ⟨f (D.join D.start), D.circle_eq_of_constant_pieces f hf ?_⟩
  intro i z
  rcases factor_to_circle rigid hp hμκ' hκ' (f ∘ D.incl i)
      (hf.comp (D.continuous_incl i)) with ⟨c, hc⟩ | ⟨j, e, _⟩
  · exact (hc z).trans (hc (D.a i)).symm
  · exact (hdis i j e).elim

private theorem maps_on_circle (rigid : StiffMaps M) {κ μ : Cardinal.{0}} {tag : CircleIndex κ → Ordinal.{0}}
    (regular : ∀ α (x : M α) (K : Set (M α)), IsClosed K → x ∉ K →
      ∃ φ : ContinuousMap (M α) (Set.Icc (0 : ℝ) 1), φ x = 0 ∧ ∀ y ∈ K, φ y = 1)
    (hp : PoorSeparation M μ) (hμκ : μ < κ) (hκ : ℵ₀ ≤ κ)
    (htag : Function.Injective tag)
    (f : (marking M tag).Circle → (marking M tag).Circle) (hf : Continuous f) :
    (∀ x, f x = x) ∨ (∃ c, ∀ x, f x = c) := by
  classical
  let D := marking M tag
  let active (i : CircleIndex κ) := ∀ z : D.X i, f (D.incl i z) = D.incl i z
  have cases_piece (i : CircleIndex κ) :
      (∃ c, ∀ z : D.X i, f (D.incl i z) = c) ∨ active i := by
    rcases factor_to_circle rigid hp hμκ hκ (f ∘ D.incl i)
      (hf.comp (D.continuous_incl i)) with h | ⟨j, e, h⟩
    · exact Or.inl h
    · right
      have ej := htag e
      subst j
      exact h
  by_cases hconstant : ∃ c, ∀ x, f x = c
  · exact Or.inr hconstant
  left
  have exists_active : ∃ i, active i := by
    by_contra hn
    apply hconstant
    refine ⟨f (D.join D.start), D.circle_eq_of_constant_pieces f hf (fun i z ↦ ?_)⟩
    obtain ⟨c, hc⟩ := (cases_piece i).resolve_right (fun h ↦ hn ⟨i, h⟩)
    exact (hc z).trans (hc (D.a i)).symm
  have all_active (i : CircleIndex κ) : active i := by
    by_contra hn
    have hCut (x : D.Circle) : f x ∈ D.cut i := by
      by_contra hxi
      have hmem : f x ∈ D.interior i := by simpa [cut] using hxi
      obtain ⟨y, ey⟩ := D.join_quotient.surjective (f x)
      have hy : D.join y ∈ D.interior i := ey.symm ▸ hmem
      have hy' : y.1 i ≠ D.a i ∧ y.1 i ≠ D.b i := by
        change y ∈ D.join ⁻¹' D.interior i at hy
        rwa [D.preimage_interior] at hy
      obtain ⟨φ, hz, hφ⟩ := regular (tag i) (y.1 i) {D.a i, D.b i}
        ((finite_singleton (D.b i)).insert (D.a i)).isClosed (by
          simpa [not_or] using hy')
      obtain ⟨w, hw, hwi⟩ := D.neighborhood_test i φ (hφ _ (by simp)) (hφ _ (by simp))
      have hc : ∀ t, w (f t) = w (f (D.join D.start)) := by
        apply D.circle_eq_of_constant_pieces (w ∘ f) (w.continuous.comp hf)
        intro j z
        rcases cases_piece j with ⟨c, hc⟩ | hact
        · exact congrArg w ((hc z).trans (hc (D.a j)).symm)
        · have hj : j ≠ i := fun e ↦ hn (e ▸ hact)
          change w (f (D.incl j z)) = w (f (D.incl j (D.a j)))
          rw [hact, hact, hw _ (D.incl_not_mem_other_interior hj z),
            hw _ (D.incl_not_mem_other_interior hj (D.a j))]
      obtain ⟨j, hj⟩ := exists_active
      have hjne : j ≠ i := fun e ↦ hn (e ▸ hj)
      have h1 : w (f (D.incl j (D.a j))) = 1 := by
        rw [hj, hw _ (D.incl_not_mem_other_interior hjne (D.a j))]
      have h0 : w (f x) = 0 := by
        rw [← ey, D.interior_eq_incl hy, ← incl, hwi, hz]
      have eq := (hc x).trans (hc (D.incl j (D.a j))).symm
      rw [h0, h1] at eq
      exact zero_ne_one eq
    let g (x : D.Circle) : D.cut i := ⟨f x, hCut x⟩
    have hg : Continuous g := hf.subtype_mk _
    apply hconstant
    refine ⟨f (D.join D.start), fun x ↦ congrArg Subtype.val
      (D.cutProj_ext (s := g x) (t := g (D.join D.start)) ?_)⟩
    intro j _
    obtain ⟨c, hc⟩ := circle_to_factor rigid htag (D.cutProj i j ∘ g)
      ((D.continuous_cutProj i j).comp hg)
    exact (hc x).trans (hc (D.join D.start)).symm
  intro x
  obtain ⟨y, rfl⟩ := D.join_quotient.surjective x
  rcases D.line_eq_piece_or_finish y with ⟨i, e⟩ | rfl
  · rw [e]
    exact all_active i _
  · rw [← D.join_ends]
    let i := leftIndex κ (firstIndex κ hκ)
    have ei : D.piece i (D.a i) = D.start := by
      apply Subtype.ext
      funext j
      rcases lt_trichotomy j i with hj | rfl | hj
      · exact False.elim (by
          change _ < Sum.inlₗ (firstIndex κ hκ) at hj
          cases j using Sum.rec with
          | inl j => exact (firstIndex_le hκ j).not_gt (Sum.Lex.inl_lt_inl_iff.mp hj)
          | inr j => exact Sum.Lex.not_inr_lt_inl hj)
      · exact D.piece_same _ _
      · exact D.piece_gt hj _
    rw [← ei]
    exact all_active i _

end CircleMaps

/-- Use increasing initial cardinals to allocate disjoint ordinal intervals
of labels to the circles. -/
private abbrev circleCard (μ : Cardinal.{0}) (δ : Ordinal.{0}) : Cardinal.{0} :=
  ℵ_ (μ.ord + (δ + 1))

private theorem circleCard_large (μ : Cardinal.{0}) (δ : Ordinal.{0}) :
    ℵ₀ ≤ circleCard μ δ := aleph0_le_aleph _

private theorem circleCard_above (μ : Cardinal.{0}) (δ : Ordinal.{0}) :
    μ < circleCard μ δ := by
  refine (le_aleph_ord μ).trans_lt (Cardinal.aleph.strictMono ?_)
  apply lt_add_of_pos_right
  exact (bot_le : (0 : Ordinal.{0}) ≤ δ).trans_lt (by simp)

private theorem circleCard_above_card (μ : Cardinal.{0}) (δ : Ordinal.{0}) :
    δ.card < circleCard μ δ := by
  refine δ.card_le_aleph.trans_lt (Cardinal.aleph.strictMono ?_)
  have h : δ < δ + 1 := by simp
  exact h.trans_le le_add_self

private theorem circleCard_strict (μ : Cardinal.{0}) : StrictMono (circleCard μ) := by
  intro δ ε h
  apply Cardinal.aleph.strictMono
  apply add_lt_add_right
  apply lt_of_not_ge
  intro hn
  apply h.not_ge
  exact (Ordinal.add_le_add_iff_right (a := ε) (b := δ) 1).mp (by
    simpa only [Nat.cast_one] using hn)

private theorem circleIndex_card (κ : Cardinal.{0}) (h : ℵ₀ ≤ κ) :
    #(CircleIndex κ) = κ := by
  change #(κ.ord.ToType ⊕ κ.ord.ToType) = _
  simp only [mk_sum, lift_id, mk_toType, card_ord, Cardinal.add_eq_left h le_rfl]

private def circleTag (μ : Cardinal.{0}) (δ : Ordinal.{0}) (i : CircleIndex (circleCard μ δ)) :
    Ordinal.{0} :=
  (circleCard μ δ).ord + Ordinal.typein (α := CircleIndex (circleCard μ δ)) (· < ·) i

private theorem circleTag_injective (μ : Cardinal.{0}) (δ : Ordinal.{0}) :
    Function.Injective (circleTag μ δ) := by
  intro i j h
  exact Ordinal.typein_injective (α := CircleIndex (circleCard μ δ)) (· < ·) (add_left_cancel h)

private theorem circleTag_disjoint (μ : Cardinal.{0}) {δ ε : Ordinal.{0}}
    (h : δ ≠ ε) (i : CircleIndex (circleCard μ δ)) (j : CircleIndex (circleCard μ ε)) :
    circleTag μ δ i ≠ circleTag μ ε j := by
  have above (d : Ordinal.{0}) (k : CircleIndex (circleCard μ d)) :
      (circleCard μ d).ord ≤ circleTag μ d k := le_self_add
  have card (d : Ordinal.{0}) (k : CircleIndex (circleCard μ d)) :
      (circleTag μ d k).card ≤ circleCard μ d := by
    have hk := Ordinal.card_le_card
      (Ordinal.typein_lt_type (α := CircleIndex (circleCard μ d)) (· < ·) k).le
    rw [Ordinal.card_type, circleIndex_card _ (circleCard_large μ d)] at hk
    rw [circleTag, Ordinal.card_add, card_ord]
    exact (add_le_add_right hk _).trans_eq (Cardinal.add_eq_left (circleCard_large μ d) le_rfl)
  rcases lt_or_gt_of_ne h with hlt | hlt
  · exact ((Cardinal.lt_ord.mpr ((card δ i).trans_lt (circleCard_strict μ hlt))).trans_le
      (above ε j)).ne
  · exact ((Cardinal.lt_ord.mpr ((card ε j).trans_lt (circleCard_strict μ hlt))).trans_le
      (above δ i)).ne'

private def circleFamily (M : Ordinal.{0} → TopCat.{0}) [∀ a, Nontrivial (M a)]
    (μ : Cardinal.{0}) (δ : Ordinal.{0}) : TopCat.{0} :=
  TopCat.of (marking M (circleTag μ δ)).Circle

theorem problem08b_of_koubek (hKoubek : KoubekStiffFamily) :
    ∃ (C : ObjectProperty TopCat.{0}),
      C.IsClosedUnderIsomorphisms ∧
      (∀ (J : Type 0) [SmallCategory J], C.IsClosedUnderLimitsOfShape J) ∧
      ∀ (W : MorphismProperty TopCat.{0}), C ≠ W.isLocal := by
  classical
  obtain ⟨M, hM⟩ := hKoubek
  let : ∀ a, Nontrivial (M a) := fun a ↦ (hM.1 a).1
  let : ∀ a, ConnectedSpace (M a) := fun a ↦ (hM.1 a).2.1
  let : ∀ a, T2Space (M a) := fun a ↦ (hM.1 a).2.2.1
  have rigid : StiffMaps M := hM.2
  by_cases sep : SmallSeparation M
  · exact counterexample_of_separation M rigid sep
  obtain ⟨μ, _, hpoor⟩ := poor_of_not_small sep
  let T := circleFamily M μ
  let : ∀ a, ConnectedSpace (T a) := fun a ↦ inferInstanceAs
    (ConnectedSpace (marking M (circleTag μ a)).Circle)
  let : ∀ a, T2Space (T a) := fun a ↦ inferInstanceAs
    (T2Space (marking M (circleTag μ a)).Circle)
  have wide (δ : Ordinal.{0}) :=
    (marking M (circleTag μ δ)).wide_separation (circleCard_large μ δ)
  let : ∀ a, Nontrivial (T a) := fun a ↦ by
    obtain ⟨x, y, hxy, _⟩ := wide a
    exact ⟨⟨x, y, hxy⟩⟩
  have hsep : SmallSeparation T := by
    intro bound _
    obtain ⟨a, b, hab, hU⟩ := wide bound.ord
    refine ⟨bound.ord, a, b, hab, fun S ha hb hS ↦ hU S ha hb (hS.trans_lt ?_)⟩
    simpa only [card_ord] using circleCard_above_card μ bound.ord
  have hrigid : StiffMaps T := by
    constructor
    · intro δ ε f h
      exact maps_between_circles rigid hpoor (circleCard_above μ ε) (circleCard_large μ ε)
        (circleTag_disjoint μ h) f f.hom.continuous
    · intro δ f
      exact maps_on_circle rigid (fun a ↦ (hM.1 a).2.2.2) hpoor (circleCard_above μ δ)
        (circleCard_large μ δ) (circleTag_injective μ δ) f f.hom.continuous
  exact counterexample_of_separation T hrigid hsep

end

end LPAC.Problem08b
