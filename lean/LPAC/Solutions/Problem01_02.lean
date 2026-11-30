import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Functor.KanExtension.Yoneda
import Mathlib.CategoryTheory.Functor.KanExtension.DenseAtYoneda
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Ordinal.Topology
import Mathlib.Topology.Order.SuccPred
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Compactness.Compact
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.SetTheory.Ordinal.Arithmetic
import LPAC.Defs.Measurable
import LPAC.Shared.EndSetEval

open CategoryTheory CategoryTheory.Limits Cardinal LPAC.Defs LPAC.Shared

namespace LPAC.Problem01_02

/-!
# Common counterexample for Problems I and II (`Theorem I.6.1` in `latex/chapters/01.tex`)

Fix `Ω : Type 0` of infinite cardinality `ρ` with no measurable cardinal strictly above `ρ`.
Let `M = Function.End Ω`. We build the category `FinSuppPair Ω` of parallel pairs
`Z₀ ⇉ Z₁` of left `M`-sets where `Z₀` is finitely supported, prove it is equivalent to a
presheaf category `D ⥤ Type 0`, and establish that any full replete coreflective subcategory
containing `⊥{σ}` must also contain `B = (Ω ⇉ 1)`.
-/

/-- An object of `K = FinSuppPair Ω`: a parallel pair `Z₀ ⇉ Z₁` of left `End(Ω)`-sets
where every element of `Z₀` is finitely supported. -/
structure FinSuppPair (Ω : Type 0) : Type 1 where
  Z0 : Type 0
  Z1 : Type 0
  [act0 : MulAction (Function.End Ω) Z0]
  [act1 : MulAction (Function.End Ω) Z1]
  p : EndHom Ω Z0 Z1
  q : EndHom Ω Z0 Z1
  finSupp : ∀ z : Z0, ∃ E : Finset Ω,
    ∀ m n : Function.End Ω, (∀ x ∈ E, m x = n x) → m • z = n • z

attribute [instance] FinSuppPair.act0 FinSuppPair.act1

noncomputable section

/-- Morphism in `FinSuppPair Ω`: a commuting pair of `End(Ω)`-equivariant maps. -/
@[ext]
structure FinSuppPairHom {Ω : Type 0} (Z W : FinSuppPair Ω) : Type 0 where
  f0 : EndHom Ω Z.Z0 W.Z0
  f1 : EndHom Ω Z.Z1 W.Z1
  comm_p : ∀ z : Z.Z0, f1 (Z.p z) = W.p (f0 z)
  comm_q : ∀ z : Z.Z0, f1 (Z.q z) = W.q (f0 z)

instance (Ω : Type 0) : Category.{0} (FinSuppPair Ω) where
  Hom := FinSuppPairHom
  id Z :=
    { f0 := ⟨id, fun _ _ ↦ rfl⟩
      f1 := ⟨id, fun _ _ ↦ rfl⟩
      comm_p := fun _ ↦ rfl
      comm_q := fun _ ↦ rfl }
  comp a b :=
    { f0 := ⟨b.f0 ∘ a.f0, fun m z ↦ by simp [a.f0.map_smul', b.f0.map_smul']⟩
      f1 := ⟨b.f1 ∘ a.f1, fun m z ↦ by simp [a.f1.map_smul', b.f1.map_smul']⟩
      comm_p := fun z ↦ by simp [a.comm_p, b.comm_p]
      comm_q := fun z ↦ by simp [a.comm_q, b.comm_q] }
  id_comp _ := by ext <;> rfl
  comp_id _ := by ext <;> rfl
  assoc _ _ _ := by ext <;> rfl

/-- Trivial `End(Ω)`-action on `PUnit`. -/
private instance punitEndAction (Ω : Type 0) : MulAction (Function.End Ω) PUnit where
  smul _ _ := PUnit.unit
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- `B = (Ω ⇉ 1)`. -/
private abbrev objB (Ω : Type 0) : FinSuppPair Ω where
  Z0 := Ω
  Z1 := PUnit
  p := ⟨fun _ ↦ PUnit.unit, fun _ _ ↦ rfl⟩
  q := ⟨fun _ ↦ PUnit.unit, fun _ _ ↦ rfl⟩
  finSupp z := ⟨{z}, fun _ _ h ↦ h z (Finset.mem_singleton_self z)⟩

/-- `U = (Ω² ⇉ Ω)` with the two projections. -/
private def objU (Ω : Type 0) : FinSuppPair Ω where
  Z0 := Bool → Ω
  Z1 := Ω
  p := coordEval false
  q := coordEval true
  finSupp f := by
    classical
    refine ⟨{f false, f true}, fun m n h ↦ ?_⟩
    funext b
    cases b
    · exact h (f false) (by simp)
    · exact h (f true) (by simp)

/-- `σ = (π₀, !) : U ⟶ B`. -/
private def sigmaMap (Ω : Type 0) : objU Ω ⟶ objB Ω where
  f0 := coordEval false
  f1 := ⟨fun _ ↦ PUnit.unit, fun _ _ ↦ rfl⟩
  comm_p _ := rfl
  comm_q _ := rfl

private abbrev endComp {Ω X Y Z : Type 0} [MulAction (Function.End Ω) X]
    [MulAction (Function.End Ω) Y] [MulAction (Function.End Ω) Z]
    (g : EndHom Ω Y Z) (f : EndHom Ω X Y) : EndHom Ω X Z :=
  ⟨g ∘ f, fun m x ↦ by simp [f.map_smul', g.map_smul']⟩

private def EndHom.ident (Ω X : Type 0) [MulAction (Function.End Ω) X] :
    EndHom Ω X X := ⟨id, fun _ _ ↦ rfl⟩

private lemma endHom_ext {Ω X Y : Type 0} [MulAction (Function.End Ω) X]
    [MulAction (Function.End Ω) Y] {f g : EndHom Ω X Y} (h : ∀ x, f x = g x) :
    f = g := EndHom.ext (funext h)

private lemma pairHom_ext {Ω : Type 0} {Z W : FinSuppPair Ω} {f g : Z ⟶ W}
    (h₀ : ∀ z, f.f0 z = g.f0 z) (h₁ : ∀ z, f.f1 z = g.f1 z) : f = g :=
  FinSuppPairHom.ext (endHom_ext h₀) (endHom_ext h₁)

@[simp] private lemma comp_f0 {Ω : Type 0} {X Y Z : FinSuppPair Ω}
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.Z0) : (f ≫ g).f0 x = g.f0 (f.f0 x) := rfl

@[simp] private lemma comp_f1 {Ω : Type 0} {X Y Z : FinSuppPair Ω}
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.Z1) : (f ≫ g).f1 x = g.f1 (f.f1 x) := rfl

private def toB {Ω : Type 0} {Z : FinSuppPair Ω} (k : EndHom Ω Z.Z0 Ω) :
    Z ⟶ objB Ω :=
  ⟨k, ⟨fun _ ↦ PUnit.unit, fun _ _ ↦ rfl⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private def homBEquiv {Ω : Type 0} (Z : FinSuppPair Ω) :
    (Z ⟶ objB Ω) ≃ EndHom Ω Z.Z0 Ω where
  toFun f := f.f0
  invFun := toB
  left_inv _ := pairHom_ext (fun _ ↦ rfl) (fun _ ↦ rfl)
  right_inv _ := rfl

private def homUEquiv {Ω : Type 0} (Z : FinSuppPair Ω) :
    (Z ⟶ objU Ω) ≃ EndHom Ω Z.Z1 Ω where
  toFun f := f.f1
  invFun k :=
    { f0 := ⟨fun z b ↦ if b then k (Z.q z) else k (Z.p z), fun m z ↦ by
        funext b
        cases b
        · exact (endComp k Z.p).map_smul' m z
        · exact (endComp k Z.q).map_smul' m z⟩
      f1 := k
      comm_p _ := rfl
      comm_q _ := rfl }
  left_inv f := by
    apply pairHom_ext
    · intro z
      funext b
      cases b
      · exact f.comm_p z
      · exact f.comm_q z
    · intro z
      rfl
  right_inv _ := rfl

private def kernelSigma (Ω : Type 0) : FinSuppPair Ω where
  Z0 := Fin 3 → Ω
  Z1 := Bool → Ω
  p := ⟨fun z _ ↦ z 0, fun _ _ ↦ rfl⟩
  q := ⟨fun z b ↦ if b then z 2 else z 1, fun _ _ ↦ by
    funext b
    cases b <;> rfl⟩
  finSupp z := by
    classical
    refine ⟨Finset.univ.image z, fun m n h ↦ ?_⟩
    exact funext fun i ↦ h _ (Finset.mem_image_of_mem z (Finset.mem_univ i))

private def kernelSigmaLeg (Ω : Type 0) (b : Bool) : kernelSigma Ω ⟶ objU Ω where
  f0 := ⟨fun z c ↦ if c then (kernelSigma Ω).q z b else z 0, fun m z ↦ by
    funext c
    cases c
    · rfl
    · exact congrFun ((kernelSigma Ω).q.map_smul' m z) b⟩
  f1 := coordEval b
  comm_p _ := rfl
  comm_q _ := rfl

private def diagPower {Ω : Type 0} : EndHom Ω Ω (Bool → Ω) :=
  ⟨fun x _ ↦ x, fun _ _ ↦ rfl⟩

/-- The coequalizer of the componentwise kernel pair from Lemma I.6.2. -/
private lemma isRegularEpi_sigmaMap (Ω : Type 0) (hΩ : ℵ₀ ≤ Cardinal.mk Ω) :
    IsRegularEpi (sigmaMap Ω) := by
  letI : Infinite Ω := aleph0_le_mk_iff.mp hΩ
  let w : kernelSigmaLeg Ω false ≫ sigmaMap Ω =
      kernelSigmaLeg Ω true ≫ sigmaMap Ω := pairHom_ext (fun _ ↦ rfl) (fun _ ↦ rfl)
  refine ⟨⟨⟨kernelSigma Ω, kernelSigmaLeg Ω false, kernelSigmaLeg Ω true, w, ?_⟩⟩⟩
  refine Cofork.IsColimit.mk _ (fun S ↦ ?_) (fun S ↦ ?_) (fun S g hg ↦ ?_)
  ·
    let f := S.π
    have h₁ (x y : Ω) : f.f1 x = f.f1 y :=
      congrArg (fun g : kernelSigma Ω ⟶ S.pt ↦ g.f1 (fun b ↦ if b then y else x))
        S.condition
    let x : Ω := Classical.choice inferInstance
    exact
      { f0 := endComp f.f0 diagPower
        f1 := ⟨fun _ ↦ f.f1 x, fun m _ ↦ (h₁ x (m x)).trans (f.f1.map_smul' m x)⟩
        comm_p := fun y ↦ (h₁ x y).trans (f.comm_p (diagPower y))
        comm_q := fun y ↦ (h₁ x y).trans (f.comm_q (diagPower y)) }
  · apply pairHom_ext
    · intro z
      change S.π.f0 (diagPower (z false)) = S.π.f0 z
      symm
      let f := S.π
      have h₀ (z : Bool → Ω) : f.f0 z = f.f0 (diagPower (z false)) := by
        let t : Fin 3 → Ω := fun i ↦ if i = 1 then z true else z false
        have h := congrArg (fun g : kernelSigma Ω ⟶ S.pt ↦ g.f0 t) S.condition
        change f.f0 ((kernelSigmaLeg Ω false).f0 t) =
          f.f0 ((kernelSigmaLeg Ω true).f0 t) at h
        have hleft : (kernelSigmaLeg Ω false).f0 t = z := by
          funext b
          cases b <;> rfl
        have hright : (kernelSigmaLeg Ω true).f0 t = diagPower (z false) := by
          funext b
          cases b <;> rfl
        rwa [hleft, hright] at h
      exact h₀ z
    · intro z
      exact congrArg (fun g : kernelSigma Ω ⟶ S.pt ↦
        g.f1 (fun b ↦ if b then z else Classical.choice (inferInstance : Nonempty Ω)))
        S.condition
  · apply pairHom_ext
    · intro z
      exact congrArg (fun a : objU Ω ⟶ S.pt ↦ a.f0 (diagPower z)) hg
    · intro z
      cases z
      exact congrArg (fun a : objU Ω ⟶ S.pt ↦ a.f1 (Classical.choice (inferInstance : Nonempty Ω))) hg

private lemma colocal_sigmaMap_iff (Ω : Type 0) (Z : FinSuppPair Ω) :
    Function.Bijective (fun (f : Z ⟶ objU Ω) ↦ f ≫ sigmaMap Ω) ↔
      Function.Bijective (fun (k : EndHom Ω Z.Z1 Ω) ↦
        (⟨k ∘ Z.p, fun m z ↦ by simp [Z.p.map_smul', k.map_smul']⟩ : EndHom Ω Z.Z0 Ω)) := by
  let a := homUEquiv Z
  let b := homBEquiv Z
  have heq : (fun (k : EndHom Ω Z.Z1 Ω) ↦ endComp k Z.p) =
      b ∘ (fun (f : Z ⟶ objU Ω) ↦ f ≫ sigmaMap Ω) ∘ a.symm := rfl
  change _ ↔ Function.Bijective (fun k : EndHom Ω Z.Z1 Ω ↦ endComp k Z.p)
  rw [heq]
  constructor
  · intro h
    exact b.bijective.comp (h.comp a.symm.bijective)
  · intro h
    have h' := b.symm.bijective.comp (h.comp a.bijective)
    simpa [Function.comp_def] using h'

private lemma not_colocal_objB (Ω : Type 0) (hΩ : ℵ₀ ≤ Cardinal.mk Ω) :
    ¬ Function.Bijective (fun (f : objB Ω ⟶ objU Ω) ↦ f ≫ sigmaMap Ω) := by
  letI : Infinite Ω := aleph0_le_mk_iff.mp hΩ
  intro h
  obtain ⟨k, _⟩ := ((colocal_sigmaMap_iff Ω (objB Ω)).mp h).2 (EndHom.ident Ω Ω)
  obtain ⟨y, hy⟩ := exists_ne (k PUnit.unit)
  exact hy (k.map_smul' (fun _ ↦ y) PUnit.unit).symm

private def IsColocal {Ω : Type 0} (Z : FinSuppPair Ω) : Prop :=
  Function.Bijective (fun (f : Z ⟶ objU Ω) ↦ f ≫ sigmaMap Ω)

private def UniversalAt {Ω : Type 0} {T : FinSuppPair Ω} (r : T ⟶ objB Ω) : Prop :=
  ∀ Z : FinSuppPair Ω, IsColocal Z →
    Function.Bijective (fun (f : Z ⟶ T) ↦ f ≫ r)

private def Supported {Ω X : Type 0} [MulAction (Function.End Ω) X]
    (E : Finset Ω) (x : X) : Prop :=
  ∀ m n : Function.End Ω, (∀ t ∈ E, m t = n t) → m • x = n • x

private def FinitelySupported (Ω X : Type 0) [MulAction (Function.End Ω) X] : Prop :=
  ∀ x : X, ∃ E : Finset Ω, Supported E x

private instance pemptyEndAction (Ω : Type 0) : MulAction (Function.End Ω) PEmpty where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private abbrev emptyPair (Ω X : Type 0) [MulAction (Function.End Ω) X] : FinSuppPair Ω where
  Z0 := PEmpty
  Z1 := X
  p := ⟨PEmpty.elim, fun _ x ↦ x.elim⟩
  q := ⟨PEmpty.elim, fun _ x ↦ x.elim⟩
  finSupp x := x.elim

private abbrev emptyHom {Ω X : Type 0} [MulAction (Function.End Ω) X]
    {Z : FinSuppPair Ω} (k : EndHom Ω X Z.Z1) : emptyPair Ω X ⟶ Z :=
  ⟨⟨PEmpty.elim, fun _ x ↦ x.elim⟩, k, (fun x ↦ x.elim), (fun x ↦ x.elim)⟩

private lemma emptyPair_colocal {Ω X : Type 0} [MulAction (Function.End Ω) X]
    (k : EndHom Ω X Ω) (hk : ∀ l : EndHom Ω X Ω, l = k) :
    IsColocal (emptyPair Ω X) := by
  apply (colocal_sigmaMap_iff Ω _).2
  exact ⟨fun h l _ ↦ (hk h).trans (hk l).symm,
    fun l ↦ ⟨k, endHom_ext (fun x ↦ x.elim)⟩⟩

private def equalPair {Ω X : Type 0} [MulAction (Function.End Ω) X]
    (hs : FinitelySupported Ω X) : FinSuppPair Ω where
  Z0 := X
  Z1 := X
  p := EndHom.ident Ω X
  q := EndHom.ident Ω X
  finSupp := hs

private lemma equalPair_colocal {Ω X : Type 0} [MulAction (Function.End Ω) X]
    (hs : FinitelySupported Ω X) : IsColocal (equalPair hs) := by
  apply (colocal_sigmaMap_iff Ω _).2
  change Function.Bijective (fun (k : EndHom Ω X Ω) ↦ endComp k (EndHom.ident Ω X))
  have heq : (fun (k : EndHom Ω X Ω) ↦ endComp k (EndHom.ident Ω X)) = id :=
    funext fun _ ↦ endHom_ext fun _ ↦ rfl
  rw [heq]
  exact Function.bijective_id

private def equalHom {Ω X : Type 0} [MulAction (Function.End Ω) X]
    {hs : FinitelySupported Ω X} {Z : FinSuppPair Ω}
    (k : EndHom Ω X Z.Z0) (h : ∀ x, Z.p (k x) = Z.q (k x)) :
    equalPair hs ⟶ Z :=
  ⟨k, endComp Z.p k, fun _ ↦ rfl, h⟩

private def constEnd {Ω : Type 0} (n : Ω) : Function.End Ω := fun _ ↦ n

private def root {Ω X : Type 0} [MulAction (Function.End Ω) X] (x : X) : EndHom Ω Ω X :=
  ⟨fun n ↦ constEnd n • x, fun m n ↦ by
    change constEnd (m n) • x = m • (constEnd n • x)
    rw [← mul_smul]
    rfl⟩

private lemma endHom_self {Ω : Type 0} [Nonempty Ω] (k : EndHom Ω Ω Ω) (x : Ω) :
    k x = x := by
  obtain ⟨y⟩ := ‹Nonempty Ω›
  exact k.map_smul' (fun _ ↦ x) y

private lemma root_injective_or_constant {Ω X : Type 0} [MulAction (Function.End Ω) X]
    (k : EndHom Ω Ω X) : Function.Injective k ∨ ∀ x y, k x = k y := by
  classical
  by_cases hk : Function.Injective k
  · exact Or.inl hk
  have hx : ∃ u v, k u = k v ∧ u ≠ v := by
    by_contra! h
    exact hk (fun _ _ h' ↦ h _ _ h')
  obtain ⟨u, v, huv, hne⟩ := hx
  apply Or.inr
  intro x y
  let m : Function.End Ω := fun t ↦ if t = u then x else y
  have h := congrArg (fun z : X ↦ m • z) huv
  rw [← k.map_smul', ← k.map_smul'] at h
  change k (m u) = k (m v) at h
  simpa [m, hne.symm] using h

@[instance_reducible] private def restrictAction {M X : Type 0} [Monoid M] [MulAction M X]
    (s : Set X) (hs : ∀ (m : M) {x}, x ∈ s → m • x ∈ s) : MulAction M s where
  smul m x := ⟨m • x.1, hs m x.2⟩
  one_smul x := Subtype.ext (one_smul M x.1)
  mul_smul m n x := Subtype.ext (mul_smul m n x.1)

private abbrev restrictInclusion {Ω X : Type 0} [MulAction (Function.End Ω) X]
    (s : Set X) (hs : ∀ (m : Function.End Ω) {x}, x ∈ s → m • x ∈ s) :
    @EndHom Ω s X (restrictAction s hs) inferInstance :=
  @EndHom.mk Ω s X (restrictAction s hs) inferInstance Subtype.val (fun _ _ ↦ rfl)

/-- The roots and the diagonal of a noninvertible coreflection, as in Lemma I.6.3. -/
private lemma roots_and_diag {Ω : Type 0} [Nonempty Ω] {T : FinSuppPair Ω}
    (r : T ⟶ objB Ω) (hr : UniversalAt r)
    (hself : Function.Injective (fun f : T ⟶ T ↦ f ≫ r)) (hn : ¬ IsIso r) :
    ∃ (i₀ : EndHom Ω Ω T.Z0) (i₁ : EndHom Ω Ω T.Z1),
      (∀ x, r.f0 (i₀ x) = x) ∧
      (∀ x, T.p (i₀ x) = i₁ x) ∧
      Function.Injective i₁ ∧
      (∀ k : EndHom Ω Ω T.Z1, k = i₁) ∧
      (∀ z : T.Z0, T.p z = T.q z → z = i₀ (r.f0 z)) := by
  have he := hr (emptyPair Ω Ω) (emptyPair_colocal (EndHom.ident Ω Ω)
    (fun k ↦ endHom_ext (endHom_self k)))
  obtain ⟨f, _⟩ := he.2 (emptyHom ⟨fun _ ↦ PUnit.unit, fun _ _ ↦ rfl⟩)
  let i₁ := f.f1
  have hi₁ (k : EndHom Ω Ω T.Z1) : k = i₁ := by
    have h : emptyHom k = f :=
      he.1 (pairHom_ext (fun x ↦ x.elim) (fun _ ↦ rfl))
    exact congrArg FinSuppPairHom.f1 h
  obtain ⟨g, hg⟩ := hr (equalPair (objB Ω).finSupp) (equalPair_colocal (objB Ω).finSupp)
    |>.2 (toB (EndHom.ident Ω Ω))
  let i₀ := g.f0
  have hi₀ (x : Ω) : r.f0 (i₀ x) = x :=
    congrArg (fun k : equalPair (objB Ω).finSupp ⟶ objB Ω ↦ k.f0 x) hg
  have hp (x : Ω) : T.p (i₀ x) = i₁ x :=
    (g.comm_p x).symm.trans (congrArg (fun k : EndHom Ω Ω T.Z1 ↦ k x) (hi₁ g.f1))
  have hq (x : Ω) : T.q (i₀ x) = i₁ x :=
    (g.comm_q x).symm.trans (congrArg (fun k : EndHom Ω Ω T.Z1 ↦ k x) (hi₁ g.f1))
  have hinj : Function.Injective i₁ := by
    rcases root_injective_or_constant i₁ with h | h
    · exact h
    obtain ⟨x⟩ := ‹Nonempty Ω›
    let s : objB Ω ⟶ T :=
      ⟨i₀, ⟨fun _ ↦ i₁ x, fun m _ ↦ (h x (m x)).trans (i₁.map_smul' m x)⟩,
        fun y ↦ (h x y).trans (hp y).symm, fun y ↦ (h x y).trans (hq y).symm⟩
    have hs : s ≫ r = 𝟙 _ := pairHom_ext hi₀ (fun _ ↦ rfl)
    have hsr : r ≫ s = 𝟙 _ := hself (by simp [Category.assoc, hs])
    exact (hn (⟨⟨s, hsr, hs⟩⟩)).elim
  refine ⟨i₀, i₁, hi₀, hp, hinj, hi₁, ?_⟩
  let S : Set T.Z0 := {z | T.p z = T.q z}
  let hS : ∀ (m : Function.End Ω) {z}, z ∈ S → m • z ∈ S := fun m z hz ↦ by
    change T.p (m • z) = T.q (m • z)
    change T.p z = T.q z at hz
    rw [T.p.map_smul', T.q.map_smul', hz]
  letI : MulAction (Function.End Ω) S := restrictAction S hS
  let k : EndHom Ω S T.Z0 := restrictInclusion S hS
  let hs : FinitelySupported Ω S := fun z ↦ by
    obtain ⟨E, hE⟩ := T.finSupp z.1
    exact ⟨E, fun m n h ↦ Subtype.ext (hE m n h)⟩
  let u : equalPair hs ⟶ T := equalHom k (fun z ↦ z.2)
  let v : equalPair hs ⟶ T := equalHom (endComp i₀ (endComp r.f0 k))
    (fun z ↦ (hp (r.f0 z.1)).trans (hq (r.f0 z.1)).symm)
  have huv : u = v :=
    (hr _ (equalPair_colocal hs)).1
      (pairHom_ext (fun z ↦ (hi₀ (r.f0 z.1)).symm) (fun _ ↦ rfl))
  intro z hz
  exact congrArg (fun a : equalPair hs ⟶ T ↦ a.f0 ⟨z, hz⟩) huv

private instance pairAction {Ω X Y : Type 0}
    [MulAction (Function.End Ω) X] [MulAction (Function.End Ω) Y] :
    MulAction (Function.End Ω) (X × Y) where
  smul m x := (m • x.1, m • x.2)
  one_smul _ := Prod.ext (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := Prod.ext (mul_smul _ _ _) (mul_smul _ _ _)

private abbrev orbitEnd {Ω : Type 0} (f : Ω ⊕ PUnit → Ω) : Function.End Ω :=
  fun x ↦ f (.inl x)

private abbrev orbitProduct {Ω X : Type 0} [MulAction (Function.End Ω) X] (z : X) :
    EndHom Ω (Ω ⊕ PUnit → Ω) (X × Ω) where
  toFun f := (orbitEnd f • z, f (.inr PUnit.unit))
  map_smul' m f := Prod.ext (by
    change orbitEnd (m • f) • z = _
    exact mul_smul m (orbitEnd f) z) rfl

private lemma productEval_or_factor {Ω X : Type 0} [Nontrivial Ω]
    [MulAction (Function.End Ω) X] [Nonempty X]
    (hΩ : ℵ₀ ≤ Cardinal.mk Ω)
    (hn : ¬ ∃ κ : Cardinal.{0}, Cardinal.mk Ω < κ ∧ IsMeasurableCardinal κ)
    (i : EndHom Ω Ω X) (hi : ∀ k : EndHom Ω Ω X, k = i)
    (h : EndHom Ω (X × Ω) Ω) :
    (∀ z n, h (z, n) = n) ∨ ∃ k : EndHom Ω X Ω, ∀ z n, h (z, n) = k z := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne Ω
  have hc (z : X) (m : Function.End Ω) (n : Ω) :
      (∃ x : Ω, ∀ (m : Function.End Ω) (n : Ω), h (m • z, n) = m x) ∨
        (∀ (m : Function.End Ω) (n : Ω), h (m • z, n) = n) := by
    obtain ⟨j, hj, _⟩ := existsUnique_coordEval_of_no_measurable hΩ hn _
      (endComp h (orbitProduct z))
    have he (m : Function.End Ω) (n : Ω) :=
      congrArg (fun k : EndHom Ω (Ω ⊕ PUnit → Ω) Ω ↦
        k (Sum.elim m (fun _ ↦ n))) hj
    cases j with
    | inl x =>
      refine Or.inl ⟨x, fun m n ↦ ?_⟩
      exact he m n
    | inr b =>
      cases b
      refine Or.inr fun m n ↦ ?_
      exact he m n
  have hr (z : X) : constEnd u • z = i u :=
    congrArg (fun k : EndHom Ω Ω X ↦ k u) (hi (root z))
  by_cases hp : ∀ n, h (i u, n) = n
  · left
    intro z n
    rcases hc z 1 n with ⟨x, hx⟩ | hz
    · have h := hx (constEnd u) v
      rw [hr z, hp v] at h
      exact (huv h.symm).elim
    · simpa using hz 1 n
  · right
    have hz (z : X) : ∀ n, h (z, n) = h (z, u) := by
      intro n
      rcases hc z 1 n with ⟨x, hx⟩ | hz
      · simpa using (hx 1 n).trans (hx 1 u).symm
      · exact (hp (fun n ↦ by simpa only [hr z] using hz (constEnd u) n)).elim
    refine ⟨⟨fun z ↦ h (z, u), fun m z ↦ ?_⟩, hz⟩
    exact (hz (m • z) (m u)).symm.trans (h.map_smul' m (z, u))

private lemma exists_functional {Ω : Type 0} [Nontrivial Ω] {T : FinSuppPair Ω}
    {r : T ⟶ objB Ω} (hr : UniversalAt r)
    (hΩ : ℵ₀ ≤ Cardinal.mk Ω)
    (hn : ¬ ∃ κ : Cardinal.{0}, Cardinal.mk Ω < κ ∧ IsMeasurableCardinal κ)
    (i : EndHom Ω Ω T.Z1) (hi : ∀ k : EndHom Ω Ω T.Z1, k = i)
    (hinj : Function.Injective i) : Nonempty (EndHom Ω T.Z1 Ω) := by
  by_contra hempty
  obtain ⟨u, v, huv⟩ := exists_pair_ne Ω
  letI : Nonempty T.Z1 := ⟨i u⟩
  let proj : EndHom Ω (T.Z1 × Ω) Ω := ⟨Prod.snd, fun _ _ ↦ rfl⟩
  have hp (k : EndHom Ω (T.Z1 × Ω) Ω) : k = proj := by
    rcases productEval_or_factor hΩ hn i hi k with h | ⟨l, _⟩
    · exact endHom_ext fun z ↦ h z.1 z.2
    · exact (hempty ⟨l⟩).elim
  let f := emptyHom (Z := T) (⟨Prod.fst, fun _ _ ↦ rfl⟩ :
    EndHom Ω (T.Z1 × Ω) T.Z1)
  let g := emptyHom (Z := T) (endComp i proj)
  have h : f = g := (hr _ (emptyPair_colocal proj hp)).1
    (pairHom_ext (fun x ↦ x.elim) (fun _ ↦ rfl))
  exact huv (hinj (congrArg (fun k : emptyPair Ω (T.Z1 × Ω) ⟶ T ↦ k.f1 (i u, v)) h))

private def WMap {Ω X Y : Type 0}
    [MulAction (Function.End Ω) X] [MulAction (Function.End Ω) Y]
    (e : EndHom Ω X Y) : Prop :=
  Function.Bijective (fun h : EndHom Ω Y Ω ↦ endComp h e)

private def RMap {Ω P L : Type 0}
    [MulAction (Function.End Ω) P] [MulAction (Function.End Ω) L]
    (a : EndHom Ω P L) : Prop :=
  ∀ {X Y : Type 0} [MulAction (Function.End Ω) X] [MulAction (Function.End Ω) Y]
    (e : EndHom Ω X Y), WMap e → ∀ (u : EndHom Ω X P) (v : EndHom Ω Y L),
    (∀ x, a (u x) = v (e x)) →
    ∃ d : EndHom Ω Y P, (∀ x, d (e x) = u x) ∧ (∀ y, a (d y) = v y)

private lemma power_extends {Ω X Y S : Type 0}
    [MulAction (Function.End Ω) X] [MulAction (Function.End Ω) Y]
    {e : EndHom Ω X Y} (he : WMap e) (f : EndHom Ω X (S → Ω)) :
    ∃! g : EndHom Ω Y (S → Ω), ∀ x, g (e x) = f x := by
  choose g hg using fun s : S ↦ he.2 (endComp (coordEval s) f)
  refine ⟨⟨fun y s ↦ g s y, fun m y ↦ funext fun s ↦ (g s).map_smul' m y⟩, ?_, ?_⟩
  · exact fun x ↦ funext fun s ↦ congrArg (fun h : EndHom Ω X Ω ↦ h x) (hg s)
  · intro k hk
    apply endHom_ext
    intro y
    funext s
    have eq : endComp (coordEval s) k = g s :=
      he.1 ((endHom_ext fun x ↦ congrFun (hk x) s).trans (hg s).symm)
    exact congrArg (fun h : EndHom Ω Y Ω ↦ h y) eq

section Pushout

variable {Ω X Y P : Type 0}
variable [MulAction (Function.End Ω) X] [MulAction (Function.End Ω) Y]
variable [MulAction (Function.End Ω) P]
variable (u : EndHom Ω X P) (e : EndHom Ω X Y)

private def pushRel (a b : P ⊕ Y) : Prop :=
  ∃ x, a = .inl (u x) ∧ b = .inr (e x)

private abbrev Push := Quot (pushRel u e)

private def pushLeft (p : P) : Push u e := Quot.mk _ (.inl p)
private def pushRight (y : Y) : Push u e := Quot.mk _ (.inr y)

private lemma push_eq (x : X) : pushLeft u e (u x) = pushRight u e (e x) :=
  Quot.sound ⟨x, rfl, rfl⟩

private instance pushAction : MulAction (Function.End Ω) (Push u e) where
  smul m := Quot.lift (Sum.elim (fun p ↦ pushLeft u e (m • p))
      (fun y ↦ pushRight u e (m • y))) (by
    rintro _ _ ⟨x, rfl, rfl⟩
    change pushLeft u e (m • u x) = pushRight u e (m • e x)
    rw [← u.map_smul', ← e.map_smul', push_eq])
  one_smul := by
    intro z
    refine Quot.inductionOn z ?_
    rintro (p | y)
    · change pushLeft u e (1 • p) = pushLeft u e p
      rw [one_smul]
    · change pushRight u e (1 • y) = pushRight u e y
      rw [one_smul]
  mul_smul m n z := by
    refine Quot.inductionOn z ?_
    rintro (p | y)
    · change pushLeft u e ((m * n) • p) = pushLeft u e (m • n • p)
      rw [mul_smul]
    · change pushRight u e ((m * n) • y) = pushRight u e (m • n • y)
      rw [mul_smul]

private abbrev pushInl : EndHom Ω P (Push u e) :=
  ⟨pushLeft u e, fun _ _ ↦ rfl⟩

private abbrev pushInr : EndHom Ω Y (Push u e) :=
  ⟨pushRight u e, fun _ _ ↦ rfl⟩

private abbrev pushDesc {L : Type 0} [MulAction (Function.End Ω) L]
    (a : EndHom Ω P L) (b : EndHom Ω Y L)
    (h : ∀ x, a (u x) = b (e x)) : EndHom Ω (Push u e) L where
  toFun := Quot.lift (Sum.elim a b) fun _ _ ⟨x, ha, hb⟩ ↦ by rw [ha, hb]; exact h x
  map_smul' m z := by
    refine Quot.inductionOn z ?_
    rintro (p | y)
    · exact a.map_smul' m p
    · exact b.map_smul' m y

private lemma pushInl_W (he : WMap e) : WMap (pushInl u e) := by
  constructor
  · intro f g h
    have hv : endComp f (pushInr u e) = endComp g (pushInr u e) := he.1 (by
      apply endHom_ext
      intro x
      change f (pushRight u e (e x)) = g (pushRight u e (e x))
      rw [← push_eq]
      exact congrArg (fun k : EndHom Ω P Ω ↦ k (u x)) h)
    apply endHom_ext
    intro z
    refine Quot.inductionOn z ?_
    rintro (p | y)
    · exact congrArg (fun k : EndHom Ω P Ω ↦ k p) h
    · exact congrArg (fun k : EndHom Ω Y Ω ↦ k y) hv
  · intro f
    obtain ⟨g, hg⟩ := he.2 (endComp f u)
    exact ⟨pushDesc u e f g fun x ↦
      (congrArg (fun h : EndHom Ω X Ω ↦ h x) hg).symm, endHom_ext fun _ ↦ rfl⟩

end Pushout

/-- Pushout along a map inverted by `Hom(-, Ω)` gives the lift of Lemma I.6.4. -/
private lemma firstMap_R {Ω S : Type 0} {T Z : FinSuppPair Ω}
    (r : T ⟶ objB Ω) (hr : UniversalAt r) (hZ : IsColocal Z)
    (a : Z ⟶ T) (i : EndHom Ω Z.Z1 (S → Ω)) (k : EndHom Ω (S → Ω) Z.Z1)
    (hi : ∀ z, k (i z) = z) : RMap a.f1 := by
  intro X Y xAct yAct e he u v h
  let j := pushInl u e
  have hj : WMap j := pushInl_W u e he
  obtain ⟨t', ht', _⟩ := power_extends hj i
  let t := endComp k t'
  have ht (z : Z.Z1) : t (j z) = z := by
    change k (t' (j z)) = z
    rw [ht', hi]
  let Z' : FinSuppPair Ω :=
    { Z0 := Z.Z0
      Z1 := Push u e
      p := endComp j Z.p
      q := endComp j Z.q
      finSupp := Z.finSupp }
  have hZ' : IsColocal Z' := (colocal_sigmaMap_iff Ω Z').2
    (((colocal_sigmaMap_iff Ω Z).1 hZ).comp hj)
  let w := pushDesc u e a.f1 v h
  let f : Z' ⟶ T := ⟨a.f0, w, a.comm_p, a.comm_q⟩
  let g : Z' ⟶ T :=
    ⟨a.f0, endComp a.f1 t, fun z ↦ by
      change a.f1 (t (j (Z.p z))) = T.p (a.f0 z)
      rw [ht, a.comm_p],
      fun z ↦ by
      change a.f1 (t (j (Z.q z))) = T.q (a.f0 z)
      rw [ht, a.comm_q]⟩
  have hfg : g = f := (hr Z' hZ').1 (pairHom_ext (fun _ ↦ rfl) (fun _ ↦ rfl))
  refine ⟨endComp t (pushInr u e), fun x ↦ ?_, fun y ↦ ?_⟩
  · change t (pushRight u e (e x)) = u x
    rw [← push_eq]
    exact ht (u x)
  · exact congrArg (fun k : Z' ⟶ T ↦ k.f1 (pushRight u e y)) hfg

private abbrev evalPower {Ω K : Type 0} [MulAction (Function.End Ω) K] :
    EndHom Ω K (EndHom Ω K Ω → Ω) :=
  ⟨fun x h ↦ h x, fun _ _ ↦ funext fun h ↦ h.map_smul' _ _⟩

private lemma evalPower_W {Ω K : Type 0} [MulAction (Function.End Ω) K]
    (hΩ : ℵ₀ ≤ Cardinal.mk Ω)
    (hn : ¬ ∃ κ : Cardinal.{0}, Cardinal.mk Ω < κ ∧ IsMeasurableCardinal κ) :
    WMap (evalPower (Ω := Ω) (K := K)) := by
  constructor
  · intro f g h
    obtain ⟨i, rfl, _⟩ := existsUnique_coordEval_of_no_measurable hΩ hn _ f
    obtain ⟨j, rfl, _⟩ := existsUnique_coordEval_of_no_measurable hΩ hn _ g
    have hij : i = j := endHom_ext (fun x ↦
      congrArg (fun k : EndHom Ω K Ω ↦ k x) h)
    rw [hij]
  · intro h
    exact ⟨coordEval h, endHom_ext fun _ ↦ rfl⟩

/-- The kernel of the map out of a power is equality on a subset of its coordinates. -/
private lemma power_kernel {Ω S L : Type 0} [Nontrivial Ω]
    [MulAction (Function.End Ω) L]
    (hΩ : ℵ₀ ≤ Cardinal.mk Ω)
    (hn : ¬ ∃ κ : Cardinal.{0}, Cardinal.mk Ω < κ ∧ IsMeasurableCardinal κ)
    (a : EndHom Ω (S → Ω) L) (ha : RMap a) :
    ∃ I : Set S, ∀ f g, a f = a g ↔ ∀ i ∈ I, f i = g i := by
  let K : Set ((S → Ω) × (S → Ω)) := {z | a z.1 = a z.2}
  let hK : ∀ (m : Function.End Ω) {z}, z ∈ K → m • z ∈ K := fun m z hz ↦ by
    change a (m • z.1) = a (m • z.2)
    change a z.1 = a z.2 at hz
    rw [a.map_smul', a.map_smul', hz]
  letI : MulAction (Function.End Ω) K := restrictAction K hK
  let π₁ : EndHom Ω K (S → Ω) := ⟨fun x ↦ x.1.1, fun _ _ ↦ rfl⟩
  let π₂ : EndHom Ω K (S → Ω) := ⟨fun x ↦ x.1.2, fun _ _ ↦ rfl⟩
  let e := evalPower (Ω := Ω) (K := K)
  have he : WMap e := evalPower_W hΩ hn
  obtain ⟨g, hg, _⟩ := power_extends he π₂
  obtain ⟨f, hf, hfg⟩ := ha e he π₁ (endComp a g) fun x ↦ by
    change a (π₁ x) = a (g (e x))
    rw [hg x]
    exact x.2
  choose i hi using fun s ↦ existsUnique_coordEval_of_no_measurable hΩ hn _
    (endComp (coordEval s) f)
  choose j hj using fun s ↦ existsUnique_coordEval_of_no_measurable hΩ hn _
    (endComp (coordEval s) g)
  have hfi (s : S) (t : EndHom Ω K Ω → Ω) : f t s = t (i s) :=
    congrArg (fun k : EndHom Ω (EndHom Ω K Ω → Ω) Ω ↦ k t) (hi s).1
  have hgj (s : S) (t : EndHom Ω K Ω → Ω) : g t s = t (j s) :=
    congrArg (fun k : EndHom Ω (EndHom Ω K Ω → Ω) Ω ↦ k t) (hj s).1
  let I : Set S := {s | i s = j s}
  refine ⟨I, fun u v ↦ ⟨?_, ?_⟩⟩
  · intro huv s hs
    let x : K := ⟨(u, v), huv⟩
    change i s = j s at hs
    have h := (hfi s (e x)).trans ((congrArg (e x) hs).trans (hgj s (e x)).symm)
    rw [hf x, hg x] at h
    exact h
  · classical
    intro huv
    have di (s : S) (w : S → Ω) :
        i s ⟨(w, w), rfl⟩ = w s :=
      (hfi s (e ⟨(w, w), rfl⟩)).symm.trans (congrFun (hf _) s)
    have dj (s : S) (w : S → Ω) :
        j s ⟨(w, w), rfl⟩ = w s :=
      (hgj s (e ⟨(w, w), rfl⟩)).symm.trans (congrFun (hg _) s)
    obtain ⟨a₀, a₁, hne⟩ := exists_pair_ne Ω
    have same (s t : S) (h : ∀ w : S → Ω, w s = w t) : s = t := by
      by_contra hst
      exact hne (by simpa [hst, Ne.symm hst] using h (fun x ↦ if x = s then a₀ else a₁))
    let w (k : EndHom Ω K Ω) : Ω :=
      if h : ∃ s, i s = k then u h.choose
      else if h' : ∃ s, j s = k then v h'.choose else a₀
    have hwi (s : S) : w (i s) = u s := by
      let h : ∃ t, i t = i s := ⟨s, rfl⟩
      simp only [w, dite_eq_left h]
      congr 1
      exact same _ _ fun t ↦ (di h.choose t).symm.trans
        ((congrArg (fun k : EndHom Ω K Ω ↦ k ⟨(t, t), rfl⟩) h.choose_spec).trans (di s t))
    have hwj (s : S) : w (j s) = v s := by
      by_cases h : ∃ t, i t = j s
      · simp only [w, dite_eq_left h]
        have ht := same h.choose s fun t ↦ (di h.choose t).symm.trans
          ((congrArg (fun k : EndHom Ω K Ω ↦ k ⟨(t, t), rfl⟩) h.choose_spec).trans (dj s t))
        have hs : s ∈ I := by change i s = j s; simpa only [ht] using h.choose_spec
        rw [ht]
        exact huv s hs
      · let h' : ∃ t, j t = j s := ⟨s, rfl⟩
        simp only [w, dite_eq_right h, dite_eq_left h']
        congr 1
        exact same _ _ fun t ↦ (dj h'.choose t).symm.trans
          ((congrArg (fun k : EndHom Ω K Ω ↦ k ⟨(t, t), rfl⟩) h'.choose_spec).trans (dj s t))
    rw [← show f w = u from funext fun s ↦ (hfi s w).trans (hwi s),
        ← show g w = v from funext fun s ↦ (hgj s w).trans (hwj s)]
    exact hfg w

section Stone

open Set Topology

private instance locallyConstantAction (Ω X : Type 0) [TopologicalSpace X] :
    MulAction (Function.End Ω) (LocallyConstant X Ω) where
  smul m := LocallyConstant.map m
  one_smul _ := LocallyConstant.ext fun _ ↦ rfl
  mul_smul _ _ _ := LocallyConstant.ext fun _ ↦ rfl

private lemma locallyConstant_finitelySupported {Ω X : Type 0} [TopologicalSpace X]
    [CompactSpace X] : FinitelySupported Ω (LocallyConstant X Ω) := by
  classical
  intro f
  refine ⟨f.range_finite.toFinset, fun m n h ↦ LocallyConstant.ext fun x ↦ ?_⟩
  exact h (f x) ((Set.Finite.mem_toFinset _).mpr ⟨x, rfl⟩)

private abbrev continuousEval {Ω X : Type 0} [TopologicalSpace X] (x : X) :
    EndHom Ω (LocallyConstant X Ω) Ω := ⟨fun f ↦ f x, fun _ _ ↦ rfl⟩

private lemma locallyConstant_functional {Ω X : Type 0} [Infinite Ω] [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] (h : EndHom Ω (LocallyConstant X Ω) Ω) :
    ∃ x : X, h = continuousEval x := by
  classical
  have hr (f : LocallyConstant X Ω) : h f ∈ range f := by
    by_contra hn
    obtain ⟨u, hu⟩ := exists_ne (h f)
    let m : Function.End Ω := fun x ↦ if x = h f then u else x
    have hm : m • f = f := LocallyConstant.ext fun x ↦
      ite_eq_right (fun hx ↦ hn ⟨x, hx⟩)
    have he := h.map_smul' m f
    rw [hm] at he
    change h f = m (h f) at he
    exact hu (by simpa [m] using he.symm)
  let T (f : LocallyConstant X Ω) : Set X := {x | f x = h f}
  have hclosed (f : LocallyConstant X Ω) : IsClosed (T f) :=
    (f.isLocallyConstant.isClopen_fiber (h f)).1
  have hfi (s : Finset (LocallyConstant X Ω)) : (⋂ f ∈ s, T f).Nonempty := by
    letI (f : s) : Finite (range (f.1 : X → Ω)) := f.1.range_finite
    let A := ∀ f : s, range (f.1 : X → Ω)
    let val : X → A := fun x f ↦ ⟨f.1 x, ⟨x, rfl⟩⟩
    have hl : IsLocallyConstant val := by
      intro V
      rw [isOpen_iff_mem_nhds]
      intro x hx
      have hopen : IsOpen (⋂ f : s, {y : X | f.1 y = f.1 x}) :=
        isOpen_iInter_of_finite fun f ↦ (f.1.isLocallyConstant.isClopen_fiber _).2
      refine Filter.mem_of_superset (hopen.mem_nhds (mem_iInter.mpr fun _ ↦ rfl)) ?_
      intro y hy
      have he : val y = val x :=
        funext fun f ↦ Subtype.ext (mem_iInter.mp hy f)
      change val y ∈ V
      rwa [he]
    letI := Fintype.ofFinite A
    let j : A ↪ Ω := (Fintype.equivFin A).toEmbedding.trans
      ((⟨Fin.val, Fin.val_injective⟩ : Fin (Fintype.card A) ↪ ℕ).trans (Infinite.natEmbedding Ω))
    let g : LocallyConstant X Ω := ⟨j ∘ val, hl.comp j⟩
    obtain ⟨x, hx⟩ := hr g
    refine ⟨x, mem_iInter.mpr fun f ↦ mem_iInter.mpr fun hf ↦ ?_⟩
    let proj : Function.End Ω := fun y ↦
      if hy : ∃ a, j a = y then (hy.choose ⟨f, hf⟩).1 else h f
    have hj (a : A) : proj (j a) = (a ⟨f, hf⟩).1 := by
      let hy : ∃ b, j b = j a := ⟨a, rfl⟩
      simp only [proj, dite_eq_left hy, j.injective hy.choose_spec]
    have hg : proj • g = f := LocallyConstant.ext fun y ↦ hj (val y)
    have he := h.map_smul' proj g
    rw [hg, ← hx] at he
    exact (hj (val x)).symm.trans he.symm
  obtain ⟨x, hx⟩ := CompactSpace.iInter_nonempty hclosed hfi
  exact ⟨x, endHom_ext fun f ↦ (mem_iInter.mp hx f : f x = h f).symm⟩

@[instance_reducible] private def functionalTopology {Ω X : Type 0} [TopologicalSpace Ω]
    [MulAction (Function.End Ω) X] : TopologicalSpace (EndHom Ω X Ω) :=
  TopologicalSpace.induced (fun h : EndHom Ω X Ω ↦ h.toFun) inferInstance

private lemma functional_compact {Ω X : Type 0} [TopologicalSpace Ω] [DiscreteTopology Ω]
    [Nontrivial Ω] [MulAction (Function.End Ω) X] (hX : FinitelySupported Ω X) :
    @CompactSpace (EndHom Ω X Ω) functionalTopology := by
  classical
  letI : TopologicalSpace (EndHom Ω X Ω) := functionalTopology
  choose E hE using hX
  let V : Set (X → Ω) := Set.pi univ fun x ↦ (E x : Set Ω)
  let W : Set (X → Ω) := {f | ∀ (m : Function.End Ω) x, f (m • x) = m (f x)}
  have hV : IsCompact V := isCompact_univ_pi fun x ↦ (E x).finite_toSet.isCompact
  have hW : IsClosed W := by
    have hw : W = (⋂ (m : Function.End Ω) (x : X),
        {f : X → Ω | f (m • x) = m (f x)}) := by ext f; simp [W]
    rw [hw]
    exact isClosed_iInter fun m ↦ isClosed_iInter fun x ↦
      isClosed_eq (continuous_apply (m • x))
        ((continuous_of_discreteTopology : Continuous m).comp (continuous_apply x))
  have hWV : W ⊆ V := by
    intro f hf x _
    change ∀ (m : Function.End Ω) x, f (m • x) = m (f x) at hf
    by_contra hx
    obtain ⟨y, hy⟩ := exists_ne (f x)
    let m : Function.End Ω := fun t ↦ if t = f x then y else t
    have hm : m • x = (1 : Function.End Ω) • x := hE x m 1 fun t ht ↦
      by
        change m t = t
        exact ite_eq_right (fun ht' : t = f x ↦ hx (ht' ▸ ht))
    rw [one_smul] at hm
    have hh := hf m x
    rw [hm] at hh
    exact hy (by simpa [m] using hh.symm)
  have hr : range (fun h : EndHom Ω X Ω ↦ h.toFun) = W := by
    ext f
    exact ⟨fun ⟨h, hh⟩ ↦ hh ▸ h.map_smul', fun h ↦ ⟨⟨f, h⟩, rfl⟩⟩
  have he : IsEmbedding (fun h : EndHom Ω X Ω ↦ h.toFun) :=
    ⟨⟨rfl⟩, fun _ _ h ↦ EndHom.ext h⟩
  refine ⟨he.isCompact_iff.2 ?_⟩
  rw [image_univ, hr, ← inter_eq_left.mpr hWV]
  exact hV.inter_left hW

private abbrev OrdinalInterval (κ : Ordinal.{0}) : Type 0 := (Order.succ κ).ToType

private def intervalEquiv (κ : Ordinal.{0}) : OrdinalInterval κ ≃o Iic κ :=
  Ordinal.ToType.mk.symm.trans
    (Set.orderIsoOfEq (Iio (Order.succ κ)) (Iic κ)
      (Set.ext fun x ↦ (Order.lt_succ_iff : x < Order.succ κ ↔ x ≤ κ)))

private instance intervalTopology (κ : Ordinal.{0}) : TopologicalSpace (OrdinalInterval κ) :=
  TopologicalSpace.induced (intervalEquiv κ) inferInstance

private def intervalHomeomorph (κ : Ordinal.{0}) : OrdinalInterval κ ≃ₜ Iic κ where
  toEquiv := (intervalEquiv κ).toEquiv
  continuous_toFun := continuous_induced_dom
  continuous_invFun := by
    apply continuous_induced_rng.mpr
    change Continuous ((intervalEquiv κ) ∘ (intervalEquiv κ).symm)
    rw [show (intervalEquiv κ) ∘ (intervalEquiv κ).symm = id from
      funext fun x ↦ (intervalEquiv κ).apply_symm_apply x]
    exact continuous_id

private instance intervalCompact (κ : Ordinal.{0}) : CompactSpace (OrdinalInterval κ) := by
  letI : CompactSpace (Iic κ) := isCompact_iff_compactSpace.mp (by
    simpa [← Icc_bot] using (isCompact_Icc (a := (⊥ : Ordinal.{0})) (b := κ)))
  exact (intervalHomeomorph κ).symm.surjective.compactSpace
    (intervalHomeomorph κ).symm.continuous

private abbrev ordVal {κ : Ordinal.{0}} (x : OrdinalInterval κ) : Ordinal.{0} :=
  (intervalEquiv κ x).1

private abbrev ordPoint (κ a : Ordinal.{0}) (h : a ≤ κ) : OrdinalInterval κ :=
  (intervalEquiv κ).symm ⟨a, h⟩

@[simp] private lemma ordVal_ordPoint (κ a : Ordinal.{0}) (h : a ≤ κ) :
    ordVal (ordPoint κ a h) = a :=
  congrArg Subtype.val ((intervalEquiv κ).apply_symm_apply ⟨a, h⟩)

private lemma ordVal_injective (κ : Ordinal.{0}) : Function.Injective (@ordVal κ) :=
  Subtype.val_injective.comp (intervalEquiv κ).injective

private lemma ordVal_continuous (κ : Ordinal.{0}) : Continuous (@ordVal κ) :=
  continuous_subtype_val.comp (intervalHomeomorph κ).continuous

private def cut {Ω : Type 0} {κ : Ordinal.{0}} (a b : Ω) (β : Ordinal.{0}) :
    LocallyConstant (OrdinalInterval κ) Ω := by
  classical
  let s : Set (OrdinalInterval κ) := {x | β < ordVal x}
  have hs : IsClopen s := ⟨by
    change IsClosed (ordVal ⁻¹' Ioi β)
    rw [← compl_Iic]
    exact SuccOrder.isOpen_Iic.isClosed_compl.preimage (ordVal_continuous κ),
    isOpen_Ioi.preimage (ordVal_continuous κ)⟩
  exact (LocallyConstant.ofIsClopen hs).map (fun n ↦ if n = 0 then b else a)

private lemma cut_apply {Ω : Type 0} {κ : Ordinal.{0}} (a b : Ω) (β : Ordinal.{0})
    (x : OrdinalInterval κ) : cut a b β x = if β < ordVal x then b else a := by
  classical
  by_cases hx : β < ordVal x <;> simp [cut, LocallyConstant.ofIsClopen, hx]

private lemma interval_eval_injective {Ω : Type 0} [Nontrivial Ω] (κ : Ordinal.{0}) :
    Function.Injective (fun x : OrdinalInterval κ ↦
      (continuousEval (Ω := Ω) x).toFun) := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne Ω
  intro x y h
  apply ordVal_injective
  apply le_antisymm
  · by_contra! hlt
    have he := congrFun h (cut a b (ordVal y))
    change cut a b (ordVal y) x = cut a b (ordVal y) y at he
    simp only [cut_apply, ite_eq_left hlt, lt_irrefl, ite_false] at he
    exact hab he.symm
  · by_contra! hlt
    have he := congrFun h (cut a b (ordVal x))
    change cut a b (ordVal x) x = cut a b (ordVal x) y at he
    simp only [cut_apply, ite_eq_left hlt, lt_irrefl, ite_false] at he
    exact hab he

end Stone

section SmallColimits

open CategoryTheory ConcreteCategory

private abbrev forgetPair0 (Ω : Type 0) : FinSuppPair Ω ⥤ Type 0 where
  obj Z := Z.Z0
  map f := ↾f.f0.toFun
  map_id _ := rfl
  map_comp _ _ := rfl

private abbrev forgetPair1 (Ω : Type 0) : FinSuppPair Ω ⥤ Type 0 where
  obj Z := Z.Z1
  map f := ↾f.f1.toFun
  map_id _ := rfl
  map_comp _ _ := rfl

variable {Ω J : Type 0} [SmallCategory J]

private abbrev diagramSmul (F : J ⥤ Type 0)
    (A : ∀ j, MulAction (Function.End Ω) (F.obj j))
    (j : J) (m : Function.End Ω) (x : F.obj j) : F.obj j :=
  letI := A j
  m • x

@[instance_reducible] private def colimitAction (F : J ⥤ Type 0)
    (A : ∀ j, MulAction (Function.End Ω) (F.obj j))
    (h : ∀ {j k} (f : j ⟶ k) m x,
      F.map f (diagramSmul F A j m x) = diagramSmul F A k m (F.map f x)) :
    MulAction (Function.End Ω) F.ColimitType where
  smul m := F.descColimitType
    { pt := F.ColimitType
      ι j x := F.ιColimitType j (diagramSmul F A j m x)
      ι_naturality f := by funext x; simp [← h f] }
  one_smul z := by
    obtain ⟨j, x, rfl⟩ := F.ιColimitType_jointly_surjective z
    letI := A j
    exact congrArg (F.ιColimitType j) (one_smul (Function.End Ω) x)
  mul_smul m n z := by
    obtain ⟨j, x, rfl⟩ := F.ιColimitType_jointly_surjective z
    letI := A j
    exact congrArg (F.ιColimitType j) (mul_smul m n x)

variable (K : J ⥤ FinSuppPair Ω)

private abbrev col0 := (K ⋙ forgetPair0 Ω).ColimitType
private abbrev col1 := (K ⋙ forgetPair1 Ω).ColimitType

private instance col0Action : MulAction (Function.End Ω) (col0 K) :=
  colimitAction (K ⋙ forgetPair0 Ω) (fun j ↦ (K.obj j).act0)
    (fun f m x ↦ (K.map f).f0.map_smul' m x)

private instance col1Action : MulAction (Function.End Ω) (col1 K) :=
  colimitAction (K ⋙ forgetPair1 Ω) (fun j ↦ (K.obj j).act1)
    (fun f m x ↦ (K.map f).f1.map_smul' m x)

private abbrev inj0 (j : J) (x : (K.obj j).Z0) : col0 K :=
  (K ⋙ forgetPair0 Ω).ιColimitType j x

private abbrev inj1 (j : J) (x : (K.obj j).Z1) : col1 K :=
  (K ⋙ forgetPair1 Ω).ιColimitType j x

private abbrev colimitPair : FinSuppPair Ω where
  Z0 := col0 K
  Z1 := col1 K
  p :=
    { toFun := (K ⋙ forgetPair0 Ω).descColimitType
        { pt := col1 K
          ι j x := inj1 K j ((K.obj j).p x)
          ι_naturality f := by
            funext x
            change inj1 K _ ((K.obj _).p ((K.map f).f0 x)) = inj1 K _ ((K.obj _).p x)
            rw [← (K.map f).comm_p]
            exact (K ⋙ forgetPair1 Ω).ιColimitType_map f _ }
      map_smul' m z := by
        obtain ⟨j, x, rfl⟩ := (K ⋙ forgetPair0 Ω).ιColimitType_jointly_surjective z
        exact congrArg (inj1 K j) ((K.obj j).p.map_smul' m x) }
  q :=
    { toFun := (K ⋙ forgetPair0 Ω).descColimitType
        { pt := col1 K
          ι j x := inj1 K j ((K.obj j).q x)
          ι_naturality f := by
            funext x
            change inj1 K _ ((K.obj _).q ((K.map f).f0 x)) = inj1 K _ ((K.obj _).q x)
            rw [← (K.map f).comm_q]
            exact (K ⋙ forgetPair1 Ω).ιColimitType_map f _ }
      map_smul' m z := by
        obtain ⟨j, x, rfl⟩ := (K ⋙ forgetPair0 Ω).ιColimitType_jointly_surjective z
        exact congrArg (inj1 K j) ((K.obj j).q.map_smul' m x) }
  finSupp z := by
    obtain ⟨j, x, rfl⟩ := (K ⋙ forgetPair0 Ω).ιColimitType_jointly_surjective z
    obtain ⟨E, hE⟩ := (K.obj j).finSupp x
    exact ⟨E, fun m n h ↦ congrArg (inj0 K j) (hE m n h)⟩

private abbrev pairCocone : Cocone K where
  pt := colimitPair K
  ι :=
    { app j := ⟨⟨inj0 K j, fun _ _ ↦ rfl⟩, ⟨inj1 K j, fun _ _ ↦ rfl⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
      naturality := fun {_ _} f ↦ pairHom_ext
        (fun x ↦ (K ⋙ forgetPair0 Ω).ιColimitType_map f x)
        (fun x ↦ (K ⋙ forgetPair1 Ω).ιColimitType_map f x) }

private def pairColimit : IsColimit (pairCocone K) where
  desc S :=
    { f0 :=
        { toFun := (K ⋙ forgetPair0 Ω).descColimitType
            { pt := S.pt.Z0
              ι j := (S.ι.app j).f0
              ι_naturality f := funext fun x ↦
                congrArg (fun g : K.obj _ ⟶ S.pt ↦ g.f0 x) (S.w f) }
          map_smul' m z := by
            obtain ⟨j, x, rfl⟩ := (K ⋙ forgetPair0 Ω).ιColimitType_jointly_surjective z
            exact (S.ι.app j).f0.map_smul' m x }
      f1 :=
        { toFun := (K ⋙ forgetPair1 Ω).descColimitType
            { pt := S.pt.Z1
              ι j := (S.ι.app j).f1
              ι_naturality f := funext fun x ↦
                congrArg (fun g : K.obj _ ⟶ S.pt ↦ g.f1 x) (S.w f) }
          map_smul' m z := by
            obtain ⟨j, x, rfl⟩ := (K ⋙ forgetPair1 Ω).ιColimitType_jointly_surjective z
            exact (S.ι.app j).f1.map_smul' m x }
      comm_p z := by
        obtain ⟨j, x, rfl⟩ := (K ⋙ forgetPair0 Ω).ιColimitType_jointly_surjective z
        exact (S.ι.app j).comm_p x
      comm_q z := by
        obtain ⟨j, x, rfl⟩ := (K ⋙ forgetPair0 Ω).ιColimitType_jointly_surjective z
        exact (S.ι.app j).comm_q x }
  fac _ _ := pairHom_ext (fun _ ↦ rfl) (fun _ ↦ rfl)
  uniq S f hf := by
    apply pairHom_ext
    · intro z
      obtain ⟨j, x, rfl⟩ := (K ⋙ forgetPair0 Ω).ιColimitType_jointly_surjective z
      exact congrArg (fun g : K.obj j ⟶ S.pt ↦ g.f0 x) (hf j)
    · intro z
      obtain ⟨j, x, rfl⟩ := (K ⋙ forgetPair1 Ω).ιColimitType_jointly_surjective z
      exact congrArg (fun g : K.obj j ⟶ S.pt ↦ g.f1 x) (hf j)

private instance hasSmallColimitsPair (Ω : Type 0) :
    HasColimitsOfSize.{0,0} (FinSuppPair Ω) where
  has_colimits_of_shape _ _ := ⟨fun K ↦ ⟨⟨pairCocone K, pairColimit K⟩⟩⟩

private instance forgetPair0_preserves (Ω : Type 0) :
    PreservesColimitsOfSize.{0,0} (forgetPair0 Ω) where
  preservesColimitsOfShape :=
    { preservesColimit := fun {K} ↦ preservesColimit_of_preserves_colimit_cocone (pairColimit K)
        (by exact Types.TypeMax.colimitCoconeIsColimit _) }

private instance forgetPair1_preserves (Ω : Type 0) :
    PreservesColimitsOfSize.{0,0} (forgetPair1 Ω) where
  preservesColimitsOfShape :=
    { preservesColimit := fun {K} ↦ preservesColimit_of_preserves_colimit_cocone (pairColimit K)
        (by exact Types.TypeMax.colimitCoconeIsColimit _) }

end SmallColimits

section Generators

open CategoryTheory ConcreteCategory Opposite

private instance regularAction (Ω : Type 0) :
    MulAction (Function.End Ω) (Function.End Ω) where
  smul := (· * ·)
  one_smul := one_mul
  mul_smul := mul_assoc

private instance sumAction (Ω X Y : Type 0)
    [MulAction (Function.End Ω) X] [MulAction (Function.End Ω) Y] :
    MulAction (Function.End Ω) (X ⊕ Y) where
  smul m := Sum.map (m • ·) (m • ·)
  one_smul x := by
    cases x with
    | inl x => exact congrArg Sum.inl (one_smul _ x)
    | inr x => exact congrArg Sum.inr (one_smul _ x)
  mul_smul m n x := by
    cases x with
    | inl x => exact congrArg Sum.inl (mul_smul m n x)
    | inr x => exact congrArg Sum.inr (mul_smul m n x)

private abbrev objQ (Ω : Type 0) := emptyPair Ω (Function.End Ω)

private abbrev objP {Ω : Type 0} (E : Finset Ω) : FinSuppPair Ω where
  Z0 := E → Ω
  Z1 := (E → Ω) ⊕ (E → Ω)
  p := ⟨Sum.inl, fun _ _ ↦ rfl⟩
  q := ⟨Sum.inr, fun _ _ ↦ rfl⟩
  finSupp x := by
    classical
    refine ⟨Finset.univ.image x, fun m n h ↦ funext fun i ↦ ?_⟩
    exact h (x i) (Finset.mem_image_of_mem x (Finset.mem_univ i))

private lemma supp_mono {Ω X : Type 0} [MulAction (Function.End Ω) X]
    {E E' : Finset Ω} {x : X} (hE : E ⊆ E') (h : Supported E x) :
    Supported E' x := fun m n h' ↦ h m n fun t ht ↦ h' t (hE ht)

private lemma exists_nonempty_support {Ω : Type 0} [Nonempty Ω]
    {Z : FinSuppPair Ω} (z : Z.Z0) : ∃ E : Finset Ω, E.Nonempty ∧ Supported E z := by
  classical
  obtain ⟨E, hE⟩ := Z.finSupp z
  let u := Classical.choice (inferInstance : Nonempty Ω)
  exact ⟨insert u E, Finset.insert_nonempty _ _, supp_mono (Finset.subset_insert _ _) hE⟩

private def retractFinset {Ω : Type 0} (E : Finset Ω) (hE : E.Nonempty) : Function.End Ω := by
  classical
  exact fun x ↦ if x ∈ E then x else hE.choose

private lemma retractFinset_mem {Ω : Type 0} {E : Finset Ω} (hE : E.Nonempty) (x : Ω) :
    retractFinset E hE x ∈ E := by
  classical
  by_cases hx : x ∈ E <;> simp [retractFinset, hx, hE.choose_spec]

private lemma retractFinset_eq {Ω : Type 0} {E : Finset Ω} (hE : E.Nonempty)
    {x : Ω} (hx : x ∈ E) : retractFinset E hE x = x := by
  classical
  simp [retractFinset, hx]

private lemma supported_iff_fixed {Ω X : Type 0} [MulAction (Function.End Ω) X]
    {E : Finset Ω} (hE : E.Nonempty) (z : X) :
    Supported E z ↔ retractFinset E hE • z = z := by
  constructor
  · intro h
    exact (h (retractFinset E hE) 1 (fun _ ↦ retractFinset_eq hE)).trans (one_smul _ _)
  · intro h m n he
    have hm : m * retractFinset E hE = n * retractFinset E hE :=
      funext fun x ↦ he _ (retractFinset_mem hE x)
    rw [← h, ← mul_smul, ← mul_smul, hm]

private def extendFinset {Ω : Type 0} {E : Finset Ω} (hE : E.Nonempty)
    (f : E → Ω) : Function.End Ω := by
  classical
  exact fun x ↦ if h : x ∈ E then f ⟨x, h⟩ else hE.choose

private lemma extendFinset_apply {Ω : Type 0} {E : Finset Ω} (hE : E.Nonempty)
    (f : E → Ω) (x : E) : extendFinset hE f x = f x := by
  classical
  simp [extendFinset, x.2]

private def fromP {Ω : Type 0} {E : Finset Ω} (hE : E.Nonempty)
    {Z : FinSuppPair Ω} (z : Z.Z0) (hz : Supported E z) : objP E ⟶ Z where
  f0 :=
    ⟨fun f ↦ extendFinset hE f • z, fun m f ↦ by
      change extendFinset hE (m • f) • z = m • (extendFinset hE f • z)
      rw [← mul_smul]
      apply hz
      intro x hx
      exact (extendFinset_apply hE (m • f) ⟨x, hx⟩).trans
        (congrArg m (extendFinset_apply hE f ⟨x, hx⟩)).symm⟩
  f1 :=
    ⟨Sum.elim (fun f ↦ Z.p (extendFinset hE f • z)) (fun f ↦ Z.q (extendFinset hE f • z)),
      fun m f ↦ by
        cases f with
        | inl f =>
          change Z.p (extendFinset hE (m • f) • z) = m • Z.p (extendFinset hE f • z)
          rw [← Z.p.map_smul', ← mul_smul]
          apply congrArg Z.p
          exact hz _ _ fun x hx ↦ (extendFinset_apply hE (m • f) ⟨x, hx⟩).trans
            (congrArg m (extendFinset_apply hE f ⟨x, hx⟩)).symm
        | inr f =>
          change Z.q (extendFinset hE (m • f) • z) = m • Z.q (extendFinset hE f • z)
          rw [← Z.q.map_smul', ← mul_smul]
          apply congrArg Z.q
          exact hz _ _ fun x hx ↦ (extendFinset_apply hE (m • f) ⟨x, hx⟩).trans
            (congrArg m (extendFinset_apply hE f ⟨x, hx⟩)).symm⟩
  comm_p _ := rfl
  comm_q _ := rfl

private lemma fromP_eval {Ω : Type 0} {E : Finset Ω} (hE : E.Nonempty)
    {Z : FinSuppPair Ω} (z : Z.Z0) (hz : Supported E z) :
    (fromP hE z hz).f0 Subtype.val = z :=
  (hz _ 1 (fun x hx ↦ extendFinset_apply hE Subtype.val ⟨x, hx⟩)).trans (one_smul _ _)

private lemma fromP_ext {Ω : Type 0} {E : Finset Ω} (hE : E.Nonempty)
    {Z : FinSuppPair Ω} {f g : objP E ⟶ Z}
    (h : f.f0 Subtype.val = g.f0 Subtype.val) : f = g := by
  have h₀ (t : E → Ω) : f.f0 t = g.f0 t := by
    have ht : extendFinset hE t • (Subtype.val : E → Ω) = t :=
      funext (extendFinset_apply hE t)
    rw [← ht, f.f0.map_smul', g.f0.map_smul', h]
  apply pairHom_ext h₀
  rintro (t | t)
  · exact (f.comm_p t).trans ((congrArg Z.p (h₀ t)).trans (g.comm_p t).symm)
  · exact (f.comm_q t).trans ((congrArg Z.q (h₀ t)).trans (g.comm_q t).symm)

private lemma eval_supported {Ω : Type 0} {E : Finset Ω}
    {Z : FinSuppPair Ω} (f : objP E ⟶ Z) : Supported E (f.f0 Subtype.val) := by
  intro m n h
  rw [← f.f0.map_smul', ← f.f0.map_smul']
  exact congrArg f.f0 (funext fun x ↦ h x x.2)

private abbrev qEquiv {Ω : Type 0} (Z : FinSuppPair Ω) : (objQ Ω ⟶ Z) ≃ Z.Z1 where
  toFun f := f.f1 1
  invFun x := emptyHom ⟨fun m ↦ m • x, fun m n ↦ mul_smul m n x⟩
  left_inv f := pairHom_ext (fun x ↦ x.elim) (fun m ↦ by
    have h := f.f1.map_smul' m 1
    change f.f1 (m * 1) = m • f.f1 1 at h
    change m • f.f1 1 = f.f1 m
    simpa only [mul_one] using h.symm)
  right_inv x := one_smul _ x

private abbrev GeneratorIndex (Ω : Type 0) := {E : Finset Ω // E.Nonempty} ⊕ PUnit

private def generatorObj (Ω : Type 0) : GeneratorIndex Ω → FinSuppPair Ω
  | .inl E => objP E.1
  | .inr _ => objQ Ω

private abbrev Generators (Ω : Type 0) := InducedCategory (FinSuppPair Ω) (generatorObj Ω)

private abbrev generators (Ω : Type 0) : Generators Ω ⥤ FinSuppPair Ω :=
  inducedFunctor (generatorObj Ω)

private def pEval {Ω : Type 0} {E : Finset Ω} :
    coyoneda.obj (op (objP E)) ⟶ forgetPair0 Ω where
  app _ := ↾fun f ↦ f.f0 Subtype.val
  naturality _ _ _ := rfl

private lemma retract_supported {Ω X : Type 0} [MulAction (Function.End Ω) X]
    {E : Finset Ω} (hE : E.Nonempty) (z : X) : Supported E (retractFinset E hE • z) := by
  apply (supported_iff_fixed hE _).2
  rw [← mul_smul]
  have h : retractFinset E hE * retractFinset E hE = retractFinset E hE :=
    funext fun x ↦ retractFinset_eq hE (retractFinset_mem hE x)
  rw [h]

private def pExtend {Ω : Type 0} {E : Finset Ω} (hE : E.Nonempty) :
    forgetPair0 Ω ⟶ coyoneda.obj (op (objP E)) where
  app Z := ↾fun z ↦ fromP hE (retractFinset E hE • z) (retract_supported hE z)
  naturality {Z W} f := by
    ext z
    apply fromP_ext hE
    change (fromP hE (retractFinset E hE • f.f0 z) (retract_supported hE (f.f0 z))).f0
      Subtype.val = f.f0 ((fromP hE (retractFinset E hE • z) (retract_supported hE z)).f0 Subtype.val)
    rw [fromP_eval, fromP_eval, f.f0.map_smul']

private lemma pRetract {Ω : Type 0} {E : Finset Ω} (hE : E.Nonempty) :
    pEval (Ω := Ω) (E := E) ≫ pExtend hE = 𝟙 _ := by
  ext Z f
  apply fromP_ext hE
  change (fromP hE (retractFinset E hE • f.f0 Subtype.val)
    (retract_supported hE (f.f0 Subtype.val))).f0 Subtype.val =
    f.f0 Subtype.val
  rw [fromP_eval]
  exact (supported_iff_fixed hE _).mp (eval_supported f)

private lemma preserves_of_retract {K J : Type*} [Category K] [Category J]
    {H F : K ⥤ Type 0} (i : H ⟶ F) (p : F ⟶ H) (hp : i ≫ p = 𝟙 H)
    (G : J ⥤ K) [PreservesColimit G F] : PreservesColimit G H where
  preserves {c} hc := by
    let hc' := isColimitOfPreserves F hc
    let S (s : Cocone (G ⋙ H)) : Cocone (G ⋙ F) :=
      ⟨s.pt, Functor.whiskerLeft G p ≫ s.ι⟩
    have h (X : K) : i.app X ≫ p.app X = 𝟙 _ := NatTrans.congr_app hp X
    refine ⟨{ desc s := i.app c.pt ≫ hc'.desc (S s)
              fac s j := ?_
              uniq s f hf := ?_ }⟩
    · change H.map (c.ι.app j) ≫ i.app c.pt ≫ _ = _
      have hi : H.map (c.ι.app j) ≫ i.app c.pt =
          i.app (G.obj j) ≫ F.map (c.ι.app j) := i.naturality (c.ι.app j)
      rw [← Category.assoc, hi, Category.assoc]
      erw [hc'.fac (S s) j]
      change i.app (G.obj j) ≫ p.app (G.obj j) ≫ s.ι.app j = _
      rw [← Category.assoc, h, Category.id_comp]
    · have he : p.app c.pt ≫ f = hc'.desc (S s) := hc'.uniq (S s) (p.app c.pt ≫ f) fun j ↦ by
        change F.map (c.ι.app j) ≫ p.app c.pt ≫ f = _
        have hp' : F.map (c.ι.app j) ≫ p.app c.pt =
            p.app (G.obj j) ≫ H.map (c.ι.app j) := p.naturality (c.ι.app j)
        rw [← Category.assoc, hp', Category.assoc]
        exact congrArg (p.app (G.obj j) ≫ ·) (hf j)
      rw [← he, ← Category.assoc, h]
      simp

private lemma generator_preserves (Ω : Type 0) (d : Generators Ω) :
    PreservesColimitsOfSize.{0,0} (coyoneda.obj (op ((generators Ω).obj d))) := by
  change GeneratorIndex Ω at d
  cases d with
  | inl E =>
    change PreservesColimitsOfSize (coyoneda.obj (op (objP E.1)))
    exact ⟨⟨fun {G} ↦ preserves_of_retract pEval (pExtend E.2) (pRetract E.2) G⟩⟩
  | inr u =>
    change PreservesColimitsOfSize (coyoneda.obj (op (objQ Ω)))
    let e : coyoneda.obj (op (objQ Ω)) ≅ forgetPair1 Ω :=
      NatIso.ofComponents (fun Z ↦ (qEquiv Z).toIso) (fun f ↦ by ext x; rfl)
    exact preservesColimits_of_natIso e.symm

private def inverseEnd {Ω X Y : Type 0} [MulAction (Function.End Ω) X]
    [MulAction (Function.End Ω) Y] (f : EndHom Ω X Y) (hf : Function.Bijective f) :
    EndHom Ω Y X where
  toFun := (Equiv.ofBijective f hf).symm
  map_smul' m y := by
    let e := Equiv.ofBijective f hf
    change e.symm (m • y) = m • e.symm y
    apply e.injective
    rw [e.apply_symm_apply]
    change m • y = f (m • e.symm y)
    rw [f.map_smul']
    exact congrArg (m • ·) (e.apply_symm_apply y).symm

private lemma pair_isIso {Ω : Type 0} {Z W : FinSuppPair Ω} (f : Z ⟶ W)
    (h₀ : Function.Bijective f.f0) (h₁ : Function.Bijective f.f1) : IsIso f := by
  let g₀ := inverseEnd f.f0 h₀
  let g₁ := inverseEnd f.f1 h₁
  have h₀' (x : W.Z0) : f.f0 (g₀ x) = x := (Equiv.ofBijective _ h₀).apply_symm_apply x
  have h₁' (x : W.Z1) : f.f1 (g₁ x) = x := (Equiv.ofBijective _ h₁).apply_symm_apply x
  let g : W ⟶ Z := ⟨g₀, g₁,
    fun x ↦ h₁.1 ((h₁' _).trans (by rw [f.comm_p, h₀'])),
    fun x ↦ h₁.1 ((h₁' _).trans (by rw [f.comm_q, h₀']))⟩
  exact ⟨⟨g, pairHom_ext
    (fun x ↦ (Equiv.ofBijective _ h₀).symm_apply_apply x)
    (fun x ↦ (Equiv.ofBijective _ h₁).symm_apply_apply x),
    pairHom_ext h₀' h₁'⟩⟩

private lemma generators_reflect {Ω : Type 0} [Nonempty Ω] {Z W : FinSuppPair Ω}
    (f : Z ⟶ W) (h : ∀ d : Generators Ω, Function.Bijective
      (fun k : (generators Ω).obj d ⟶ Z ↦ k ≫ f)) : IsIso f := by
  apply pair_isIso f
  · constructor
    · intro x y hxy
      obtain ⟨E, hE, hx⟩ := exists_nonempty_support x
      obtain ⟨F, hF, hy⟩ := exists_nonempty_support y
      classical
      let S := E ∪ F
      have hS : S.Nonempty := hE.mono Finset.subset_union_left
      let a := fromP hS x (supp_mono Finset.subset_union_left hx)
      let b := fromP hS y (supp_mono Finset.subset_union_right hy)
      have hf : a ≫ f = b ≫ f := fromP_ext hS (by
        change f.f0 (a.f0 Subtype.val) = f.f0 (b.f0 Subtype.val)
        simpa only [a, b, fromP_eval] using hxy)
      have he : a = b := (h (Sum.inl ⟨S, hS⟩)).1 hf
      simpa only [a, b, fromP_eval] using
        congrArg (fun k : objP S ⟶ Z ↦ k.f0 Subtype.val) he
    · intro x
      obtain ⟨E, hE, hx⟩ := exists_nonempty_support x
      obtain ⟨k, hk⟩ := (h (Sum.inl ⟨E, hE⟩)).2 (fromP hE x hx)
      exact ⟨k.f0 Subtype.val, (congrArg (fun a : objP E ⟶ W ↦ a.f0 Subtype.val) hk).trans
        (fromP_eval hE x hx)⟩
  · let a := qEquiv Z
    let b := qEquiv W
    have he : (fun x : Z.Z1 ↦ f.f1 x) =
        b ∘ (fun k : objQ Ω ⟶ Z ↦ k ≫ f) ∘ a.symm := by
      funext x
      change f.f1 x = f.f1 (a (a.symm x))
      rw [a.apply_symm_apply]
    change Function.Bijective (fun x : Z.Z1 ↦ f.f1 x)
    rw [he]
    exact b.bijective.comp ((h (Sum.inr PUnit.unit)).comp a.symm.bijective)

end Generators

open Opposite ConcreteCategory Presheaf in
/-- The restricted Yoneda equivalence of Lemma I.6.2. Its left adjoint extends the inclusion
of the generators along Yoneda. The unit is invertible on representables, hence on their
colimits. Reflection of isomorphisms then gives invertibility of the counit. -/
private lemma exists_presheaf_equiv (Ω : Type 0) (hΩ : ℵ₀ ≤ Cardinal.mk Ω) :
    ∃ (D : Type 0) (_ : SmallCategory D), Nonempty (FinSuppPair Ω ≌ (D ⥤ Type 0)) := by
  letI : Infinite Ω := aleph0_le_mk_iff.mp hΩ
  let D := Generators Ω
  let G := generators Ω
  let N := restrictedYoneda G
  let N' := restrictedShrinkYoneda.{0} G
  let eN : N ≅ N' := restrictedYonedaIso G
  letI : PreservesColimitsOfSize.{0,0} N := preservesColimits_of_evaluation N fun d ↦ by
    change PreservesColimitsOfSize.{0,0} (coyoneda.obj (op (G.obj d.unop)))
    exact generator_preserves Ω d.unop
  letI : N.ReflectsIsomorphisms :=
    ⟨fun {_ _} f _ ↦ generators_reflect f fun d ↦
      (CategoryTheory.isIso_iff_bijective ((N.map f).app (op d))).1 inferInstance⟩
  letI : PreservesColimitsOfSize.{0,0} N' := preservesColimits_of_natIso eN
  letI : N'.ReflectsIsomorphisms := CategoryTheory.reflectsIsomorphisms_of_iso eN
  let y := shrinkYoneda.{0} (C := D)
  let L := y.leftKanExtension G
  let α := y.leftKanExtensionUnit G
  let adj : L ⊣ N' := restrictedShrinkYonedaAdjunction α
  letI : PreservesColimitsOfSize.{0,0} L := adj.leftAdjoint_preservesColimits
  letI : IsIso (Functor.whiskerLeft y adj.unit) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro d
    rw [NatTrans.isIso_iff_isIso_app]
    intro b
    apply (CategoryTheory.isIso_iff_bijective _).mpr
    let b₁ : (y.obj d).obj b ≃ (b.unop ⟶ d) := shrinkYonedaObjObjEquiv
    let b₂ : (b.unop ⟶ d) ≃ (G.obj b.unop ⟶ G.obj d) :=
      (fullyFaithfulInducedFunctor (generatorObj Ω)).homEquiv
    let b₃ : (G.obj b.unop ⟶ G.obj d) ≃ (G.obj b.unop ⟶ L.obj (y.obj d)) :=
      { toFun := fun f ↦ f ≫ α.app d
        invFun := fun f ↦ f ≫ inv (α.app d)
        left_inv := fun f ↦ by
          change (f ≫ α.app d) ≫ inv (α.app d) = f
          rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
        right_inv := fun f ↦ by
          change (f ≫ inv (α.app d)) ≫ α.app d = f
          rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id] }
    let b₄ : (G.obj b.unop ⟶ L.obj (y.obj d)) ≃ (N'.obj (L.obj (y.obj d))).obj b :=
      shrinkYonedaObjObjEquiv.symm
    let bAll := b₁.trans (b₂.trans (b₃.trans b₄))
    suffices he : bAll.toFun = ((adj.unit.app (y.obj d)).app b : (y.obj d).obj b → _) by
      change Function.Bijective ((adj.unit.app (y.obj d)).app b : (y.obj d).obj b → _)
      rw [← he]
      exact bAll.bijective
    funext x
    change b₄ (G.map (b₁ x) ≫ α.app d) = (adj.unit.app (y.obj d)).app b x
    rw [restrictedShrinkYonedaAdjunction_unit_app_app α]
    have hx : shrinkYonedaEquiv.symm x = y.map (b₁ x) := by
      apply shrinkYonedaEquiv.injective
      rw [Equiv.apply_symm_apply, shrinkYonedaEquiv_shrinkYoneda_map]
      exact (b₁.symm_apply_apply x).symm
    rw [hx]
    exact congrArg b₄ (α.naturality (b₁ x))
  letI hUnit (P : Dᵒᵖ ⥤ Type 0) : IsIso (adj.unit.app P) := by
    let t := (Functor.denseAtEquiv y P) (denseAtShrinkYoneda P)
    letI : IsIso (Functor.whiskerLeft
        (CostructuredArrow.proj y P ⋙ y) adj.unit) := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro j
      exact NatIso.isIso_app_of_isIso (Functor.whiskerLeft y adj.unit) j.left
    exact isIso_app_coconePt_of_preservesColimit _ adj.unit _ t
  letI hCounit (Z : FinSuppPair Ω) : IsIso (adj.counit.app Z) := by
    have h : N'.map (adj.counit.app Z) = inv (adj.unit.app (N'.obj Z)) :=
      IsIso.eq_inv_of_hom_inv_id (adj.right_triangle_components Z)
    have : IsIso (N'.map (adj.counit.app Z)) := h ▸ inferInstanceAs
      (IsIso (inv (adj.unit.app (N'.obj Z))))
    exact isIso_of_reflects_iso _ N'
  letI : N'.IsEquivalence := adj.toEquivalence.isEquivalence_inverse
  letI : N.IsEquivalence := Functor.isEquivalence_of_iso eN.symm
  exact ⟨Dᵒᵖ, inferInstance, ⟨N.asEquivalence⟩⟩

/-! The ordinal interval test in Theorem I.6.1. -/

section OrdinalTest

open Set Topology

private lemma ordVal_le {κ : Ordinal.{0}} (x : OrdinalInterval κ) : ordVal x ≤ κ :=
  (intervalEquiv κ x).2

private abbrev intervalZero (κ : Ordinal.{0}) : OrdinalInterval κ := ordPoint κ 0 (by exact bot_le)
private abbrev intervalTop (κ : Ordinal.{0}) : OrdinalInterval κ := ordPoint κ κ le_rfl

private def step {κ : Ordinal.{0}} (x : OrdinalInterval κ) : OrdinalInterval κ :=
  ordPoint κ (min (ordVal x + 1) κ) (min_le_right _ _)

private def shift {κ : Ordinal.{0}} (β x : OrdinalInterval κ) : OrdinalInterval κ :=
  ordPoint κ (min (ordVal β + ordVal x) κ) (min_le_right _ _)

@[simp] private lemma ordVal_step {κ : Ordinal.{0}} (x : OrdinalInterval κ) :
    ordVal (step x) = min (ordVal x + 1) κ := ordVal_ordPoint ..

@[simp] private lemma ordVal_shift {κ : Ordinal.{0}} (β x : OrdinalInterval κ) :
    ordVal (shift β x) = min (ordVal β + ordVal x) κ := ordVal_ordPoint ..

private lemma ordinal_add_continuous (a : Ordinal.{0}) :
    Continuous (fun b : Ordinal.{0} ↦ a + b) := by
  apply Continuous.of_ordContinuous (Ordinal.isNormal_add_right a).leftOrdContinuous
  intro s x hs hx
  obtain ⟨m, hm, hmin⟩ := (Ordinal.lt_wf : WellFounded ((· < ·) :
    Ordinal.{0} → Ordinal.{0} → Prop)).has_min s hs
  have hleast : IsLeast s m := ⟨hm, fun b hb ↦ le_of_not_gt (hmin b hb)⟩
  rw [hx.unique hleast.isGLB]
  exact (show IsLeast ((fun b : Ordinal.{0} ↦ a + b) '' s) (a + m) from
    ⟨⟨m, hm, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact add_le_add_right (hleast.2 hb) a⟩).isGLB

private lemma shift_continuous {κ : Ordinal.{0}} (β : OrdinalInterval κ) :
    Continuous (shift β) := by
  apply continuous_induced_rng.mpr
  have he : (intervalEquiv κ) ∘ shift β =
      (fun x ↦ (⟨min (ordVal β + ordVal x) κ, min_le_right (ordVal β + ordVal x) κ⟩ : Iic κ)) :=
    funext fun x ↦ Subtype.ext (ordVal_shift β x)
  rw [he]
  exact (((ordinal_add_continuous (ordVal β)).comp (ordVal_continuous κ)).min
    continuous_const).subtype_mk _

private lemma shift_zero {κ : Ordinal.{0}} (β : OrdinalInterval κ) :
    shift β (intervalZero κ) = β := by
  apply ordVal_injective
  rw [ordVal_shift, ordVal_ordPoint, add_zero, min_eq_left (ordVal_le β)]

private lemma shift_step {c : Cardinal.{0}} (hc : ℵ₀ ≤ c)
    (β x : OrdinalInterval c.ord) : shift β (step x) = step (shift β x) := by
  apply ordVal_injective
  simp only [ordVal_shift, ordVal_step]
  have hlim := Cardinal.isSuccLimit_ord hc
  by_cases hx : ordVal x = c.ord
  · have h : c.ord ≤ ordVal β + c.ord := by
      have h' : (0 : Ordinal.{0}) + c.ord ≤ ordVal β + c.ord := add_le_add_left bot_le _
      rwa [zero_add] at h'
    rw [hx, min_eq_right (le_self_add : c.ord ≤ c.ord + 1), min_eq_right h,
      min_eq_right (le_self_add : c.ord ≤ c.ord + 1)]
  by_cases hb : ordVal β = c.ord
  · rw [hb, min_eq_right (le_self_add : c.ord ≤ c.ord + _),
      min_eq_right (le_self_add : c.ord ≤ c.ord + _),
      min_eq_right (le_self_add : c.ord ≤ c.ord + 1)]
  have hx' := lt_of_le_of_ne (ordVal_le x) hx
  have hb' := lt_of_le_of_ne (ordVal_le β) hb
  have hs : ordVal x + 1 < c.ord := by
    rw [← Order.succ_eq_add_one]
    exact hlim.succ_lt hx'
  have ha : ordVal β + ordVal x < c.ord := Ordinal.isPrincipal_add_ord hc hb' hx'
  rw [min_eq_left hs.le, min_eq_left ha.le, add_assoc]

private abbrev intervalTest (Ω : Type 0) (κ : Ordinal.{0}) : FinSuppPair Ω where
  Z0 := LocallyConstant (OrdinalInterval κ) Ω
  Z1 := OrdinalInterval κ → Ω
  p := ⟨fun f ↦ f, fun _ _ ↦ rfl⟩
  q := ⟨fun f ↦ f ∘ step, fun _ _ ↦ rfl⟩
  finSupp := locallyConstant_finitelySupported

private lemma intervalTest_colocal {Ω : Type 0} [Infinite Ω] (κ : Ordinal.{0})
    (hΩ : ℵ₀ ≤ Cardinal.mk Ω)
    (hn : ¬ ∃ k : Cardinal.{0}, Cardinal.mk Ω < k ∧ IsMeasurableCardinal k) :
    IsColocal (intervalTest Ω κ) := by
  letI : Nonempty (OrdinalInterval κ) := ⟨intervalZero κ⟩
  apply (colocal_sigmaMap_iff Ω _).2
  change Function.Bijective (fun h : EndHom Ω (OrdinalInterval κ → Ω) Ω ↦
    endComp h (intervalTest Ω κ).p)
  constructor
  · intro f g hfg
    obtain ⟨i, rfl, _⟩ := existsUnique_coordEval_of_no_measurable hΩ hn _ f
    obtain ⟨j, rfl, _⟩ := existsUnique_coordEval_of_no_measurable hΩ hn _ g
    have h : i = j := interval_eval_injective (Ω := Ω) κ (congrArg EndHom.toFun hfg)
    rw [h]
  · intro h
    obtain ⟨i, rfl⟩ := locallyConstant_functional h
    exact ⟨coordEval i, endHom_ext fun _ ↦ rfl⟩

private def intervalTestShift {Ω : Type 0} {c : Cardinal.{0}} (hc : ℵ₀ ≤ c)
    (β : OrdinalInterval c.ord) : intervalTest Ω c.ord ⟶ intervalTest Ω c.ord where
  f0 := ⟨fun f ↦ f.comap ⟨shift β, shift_continuous β⟩, fun _ _ ↦ LocallyConstant.ext fun _ ↦ rfl⟩
  f1 := ⟨fun f ↦ f ∘ shift β, fun _ _ ↦ rfl⟩
  comm_p _ := rfl
  comm_q f := funext fun x ↦ congrArg f (shift_step hc β x).symm

private lemma ordinal_endpoints {V : Type 0} {c : Cardinal.{0}} (hc : c.IsRegular)
    (hV : Cardinal.mk V < c) (F : V → OrdinalInterval c.ord)
    (hclosed : IsClosed (Set.range (ordVal ∘ F)))
    (hshift : ∀ u v : V, ∃ w : V, F w = shift (F u) (F v)) :
    ∀ v : V, ordVal (F v) = 0 ∨ ordVal (F v) = c.ord := by
  intro v
  by_contra! hv
  let I := {x : V // ordVal (F x) < c.ord}
  have hi : Cardinal.mk I < c := (Cardinal.mk_subtype_le _).trans_lt hV
  have hv' : ordVal (F v) < c.ord := lt_of_le_of_ne (ordVal_le _) hv.2
  let i : I := ⟨v, hv'⟩
  let g (x : I) := ordVal (F x.1)
  have hb : (⨆ x, g x) < c.ord :=
    Ordinal.iSup_lt_of_lt_cof (by rwa [hc.cof_ord]) (fun x ↦ x.2)
  have hle (x : I) : g x ≤ ⨆ j, g j := le_ciSup ⟨c.ord, by rintro _ ⟨j, rfl⟩; exact (j.2).le⟩ x
  have hpos : 0 < (⨆ x, g x) :=
    (pos_iff_ne_zero.mpr hv.1).trans_le (hle i)
  have hin : (⨆ x, g x) ∈ Set.range (ordVal ∘ F) := by
    rw [← sSup_range]
    have hsubset : Set.range g ⊆ Set.range (ordVal ∘ F) := by
      rintro _ ⟨j, rfl⟩
      exact ⟨j.1, rfl⟩
    exact closure_minimal hsubset hclosed (csSup_mem_closure ⟨g i, ⟨i, rfl⟩⟩
      ⟨c.ord, by rintro _ ⟨j, rfl⟩; exact j.2.le⟩)
  obtain ⟨u, hu⟩ := hin
  change ordVal (F u) = _ at hu
  obtain ⟨w, hw⟩ := hshift u u
  have hu' : ordVal (F u) < c.ord := hu.trans_lt hb
  have ha : ordVal (F u) + ordVal (F u) < c.ord :=
    Ordinal.isPrincipal_add_ord hc.aleph0_le hu' hu'
  have hw' : ordVal (F w) = ordVal (F u) + ordVal (F u) := by
    rw [hw, ordVal_shift, min_eq_left ha.le]
  have hle' := hle ⟨w, hw'.trans_lt ha⟩
  change ordVal (F w) ≤ _ at hle'
  rw [hw', hu] at hle'
  exact (lt_add_of_pos_right _ hpos).not_ge hle'

private lemma coreflection_isIso {Ω : Type 0} (hΩ : ℵ₀ ≤ Cardinal.mk Ω)
    (hn : ¬ ∃ κ : Cardinal.{0}, Cardinal.mk Ω < κ ∧ IsMeasurableCardinal κ)
    {T : FinSuppPair Ω} (r : T ⟶ objB Ω) (hr : UniversalAt r)
    (hself : Function.Bijective (fun f : T ⟶ T ↦ f ≫ r)) : IsIso r := by
  classical
  letI : Infinite Ω := aleph0_le_mk_iff.mp hΩ
  by_contra hni
  obtain ⟨a₀, a₁, hne⟩ := exists_pair_ne Ω
  obtain ⟨i₀, i₁, hi₀, hip, hji, hui, hdiag⟩ := roots_and_diag r hr hself.1 hni
  obtain ⟨ell⟩ := exists_functional hr hΩ hn i₁ hui hji
  let H := EndHom Ω T.Z0 Ω
  let μ := max (Cardinal.mk Ω) (max (Cardinal.mk H) (Cardinal.mk T.Z1))
  let c := Order.succ μ
  let κ := c.ord
  let X := OrdinalInterval κ
  have hμ : ℵ₀ ≤ μ := hΩ.trans (le_max_left ..)
  have hc : c.IsRegular := Cardinal.isRegular_succ hμ
  have hH : Cardinal.mk H < c := (le_max_left _ _).trans (le_max_right _ _) |>.trans_lt (Order.lt_succ μ)
  have hT : Cardinal.mk T.Z1 < c := (le_max_right _ _).trans (le_max_right _ _) |>.trans_lt (Order.lt_succ μ)
  have hκ : 1 < κ := by
    apply (Cardinal.lt_ord).2
    simpa using Cardinal.one_lt_aleph0.trans_le hc.aleph0_le
  let zero := intervalZero κ
  let top := intervalTop κ
  letI : Nonempty X := ⟨zero⟩
  let Y := intervalTest Ω κ
  have hY : IsColocal Y := intervalTest_colocal κ hΩ hn
  obtain ⟨a, ha⟩ := (hr Y hY).2 (toB (continuousEval zero))
  have ha₀ (f : Y.Z0) : r.f0 (a.f0 f) = f zero :=
    congrArg (fun g : Y ⟶ objB Ω ↦ g.f0 f) ha
  let F (x : H) : X := (locallyConstant_functional (endComp x a.f0)).choose
  have hF (x : H) : endComp x a.f0 = continuousEval (F x) :=
    (locallyConstant_functional (endComp x a.f0)).choose_spec
  have hF_unique (x : H) (y : X) (hy : ∀ f : Y.Z0, x (a.f0 f) = f y) : F x = y :=
    interval_eval_injective (Ω := Ω) κ (funext fun f ↦
      (congrArg (fun g : EndHom Ω Y.Z0 Ω ↦ g f) (hF x)).symm.trans (hy f))
  have hclosed : IsClosed (Set.range (ordVal ∘ F)) := by
    letI : TopologicalSpace Ω := ⊥
    letI : DiscreteTopology Ω := ⟨rfl⟩
    letI : TopologicalSpace H := functionalTopology
    letI : CompactSpace H := functional_compact T.finSupp
    let ev (x : X) : Y.Z0 → Ω := (continuousEval x).toFun
    have hev : IsClosedEmbedding ev :=
      (continuous_pi fun f : Y.Z0 ↦ f.isLocallyConstant.continuous).isClosedEmbedding
        (interval_eval_injective (Ω := Ω) κ)
    have hpre : Continuous (fun x : H ↦ fun f : Y.Z0 ↦ x (a.f0 f)) :=
      continuous_pi fun f ↦ (continuous_apply (a.f0 f)).comp continuous_induced_dom
    have hcomp : Continuous (ev ∘ F) := by
      have he : ev ∘ F = fun x : H ↦ fun f : Y.Z0 ↦ x (a.f0 f) :=
        funext fun x ↦ (congrArg EndHom.toFun (hF x)).symm
      rwa [he]
    exact (isCompact_range ((ordVal_continuous κ).comp
      (hev.isEmbedding.isInducing.continuous_iff.mpr hcomp))).isClosed
  have hshift (u v : H) : ∃ w : H, F w = shift (F u) (F v) := by
    obtain ⟨e, he⟩ := hself.2 (toB u)
    let s := intervalTestShift (Ω := Ω) hc.aleph0_le (F u)
    have h : a ≫ e = s ≫ a := (hr Y hY).1 (pairHom_ext (fun f ↦ by
      have h₀ := congrArg (fun k : T ⟶ objB Ω ↦ k.f0 (a.f0 f)) he
      change r.f0 (e.f0 (a.f0 f)) = u (a.f0 f) at h₀
      change r.f0 (e.f0 (a.f0 f)) = r.f0 (a.f0 (s.f0 f))
      rw [h₀, ha₀]
      exact (congrArg (fun g : EndHom Ω Y.Z0 Ω ↦ g f) (hF u)).trans
        (congrArg f (shift_zero (F u)).symm)) (fun _ ↦ rfl))
    refine ⟨endComp v e.f0, hF_unique _ _ fun f ↦ ?_⟩
    have hf := congrArg (fun k : Y ⟶ T ↦ v (k.f0 f)) h
    exact hf.trans (congrArg (fun g : EndHom Ω Y.Z0 Ω ↦ g (s.f0 f)) (hF v))
  have hend := ordinal_endpoints hc hH F hclosed hshift
  have hell (l : EndHom Ω T.Z1 Ω) (f : X → Ω) : l (a.f1 f) = f top := by
    obtain ⟨ξ, hξ, _⟩ := existsUnique_coordEval_of_no_measurable hΩ hn X (endComp l a.f1)
    have he (g : X → Ω) : l (a.f1 g) = g ξ :=
      congrArg (fun k : EndHom Ω (X → Ω) Ω ↦ k g) hξ
    have hp : F (endComp l T.p) = ξ := hF_unique _ _ fun g ↦
      (congrArg l (a.comm_p g)).symm.trans (he g)
    have hq : F (endComp l T.q) = step ξ := hF_unique _ _ fun g ↦
      (congrArg l (a.comm_q g)).symm.trans (he (g ∘ step))
    have hval : ordVal ξ = κ := by
      have h := hend (endComp l T.p)
      rw [hp] at h
      rcases h with h | h
      · have h' := hend (endComp l T.q)
        rw [hq, ordVal_step, h, zero_add, min_eq_left hκ.le] at h'
        exact (h'.elim one_ne_zero (ne_of_lt hκ)).elim
      · exact h
    rw [he]
    exact congrArg f (ordVal_injective κ (hval.trans (ordVal_ordPoint ..).symm))
  have hR : RMap a.f1 := firstMap_R r hr hY a (EndHom.ident Ω (X → Ω))
    (EndHom.ident Ω (X → Ω)) (fun _ ↦ rfl)
  obtain ⟨I, hI⟩ := power_kernel hΩ hn a.f1 hR
  have hfull (β : X) : β ∈ I := by
    by_contra hβ
    by_cases htop : ordVal β = κ
    · have ht : β = top := ordVal_injective κ (htop.trans (ordVal_ordPoint ..).symm)
      let g (x : X) := if x = top then a₁ else a₀
      have he := (hI (fun _ ↦ a₀) g).2 (fun x hx ↦ by
        have hxt : x ≠ top := fun h ↦ hβ (ht.symm ▸ h ▸ hx)
        simp [g, hxt])
      have h := congrArg ell he
      rw [hell, hell] at h
      exact hne (by simpa [g] using h)
    · have hlt := lt_of_le_of_ne (ordVal_le β) htop
      let f : LocallyConstant X Ω := cut a₀ a₁ (ordVal β)
      have eqFor (x : X) (hx : x ≠ β) : f x = f (step x) := by
        have hv : ordVal x ≠ ordVal β := fun h ↦ hx (ordVal_injective κ h)
        have hlt' : ordVal β < ordVal (step x) ↔ ordVal β ≤ ordVal x := by
          rw [ordVal_step, lt_min_iff, and_iff_left hlt, ← Order.succ_eq_add_one, Order.lt_succ_iff]
        rw [cut_apply, cut_apply]
        by_cases h : ordVal β ≤ ordVal x
        · rw [ite_eq_left (lt_of_le_of_ne h (Ne.symm hv)), ite_eq_left (hlt'.mpr h)]
        · rw [ite_eq_right (fun h' ↦ h h'.le), ite_eq_right (fun h' ↦ h (hlt'.mp h'))]
      have he := (hI (fun x ↦ f x) (f ∘ step)).2 fun x hx ↦ eqFor x (fun h ↦ hβ (h ▸ hx))
      have hpq : T.p (a.f0 f) = T.q (a.f0 f) :=
        (a.comm_p f).symm.trans (he.trans (a.comm_q f))
      have h := congrArg T.p (hdiag (a.f0 f) hpq)
      rw [ha₀, hip, ← a.comm_p] at h
      have hh := congrArg ell h
      change ell (a.f1 (fun x ↦ f x)) = ell (i₁ (f zero)) at hh
      rw [hell] at hh
      have hℓ : ell (i₁ (f zero)) = f zero := endHom_self (endComp ell i₁) _
      rw [hℓ, cut_apply, cut_apply] at hh
      exact hne (by simpa [top, zero, hlt] using hh.symm)
  have hinj : Function.Injective a.f1 := fun f g he ↦
    funext fun x ↦ (hI f g).1 he x (hfull x)
  let embed : X → X → Ω := fun x y ↦ if y = x then a₁ else a₀
  have hembed : Function.Injective embed := by
    intro x y h
    by_contra hxy
    have he := congrFun h x
    exact hne (by simpa [embed, hxy] using he.symm)
  have hcard : c ≤ Cardinal.mk X := by
    rw [Cardinal.mk_toType, ← Cardinal.card_ord c]
    exact Ordinal.card_le_card (Order.le_succ _)
  exact hT.not_ge (hcard.trans (Cardinal.mk_le_of_injective (hinj.comp hembed)))

end OrdinalTest

/-- Theorem I.6.1 inside `FinSuppPair Ω`.
Assuming no measurable cardinal exceeds `#Ω`, every full replete coreflective subcategory of
`FinSuppPair Ω` containing `⊥{σ}` also contains `objB Ω`.
Follows `Lemmas I.6.3–I.6.6` and Steps 1–3 of `Theorem I.6.1` in `latex/chapters/01.tex`. -/
private lemma objB_mem_of_coreflective (Ω : Type 0) (hΩ : ℵ₀ ≤ Cardinal.mk Ω)
    (hNoMeas : ¬ ∃ κ : Cardinal.{0}, Cardinal.mk Ω < κ ∧ IsMeasurableCardinal κ)
    (C : ObjectProperty (FinSuppPair Ω))
    (hIso : C.IsClosedUnderIsomorphisms)
    (hCoref : C.ι.IsLeftAdjoint)
    (hSub : (fun Z ↦ Function.Bijective (fun (f : Z ⟶ objU Ω) ↦ f ≫ sigmaMap Ω)) ≤ C) :
    C (objB Ω) := by
  letI := hCoref
  letI := hIso
  let adj := Adjunction.ofIsLeftAdjoint C.ι
  let T := C.ι.rightAdjoint.obj (objB Ω)
  let r := adj.counit.app (objB Ω)
  have h (Z : FinSuppPair Ω) (hZ : C Z) :
      Function.Bijective (fun f : Z ⟶ T.obj ↦ f ≫ r) := by
    let X : C.FullSubcategory := ⟨Z, hZ⟩
    let a := C.fullyFaithfulι.homEquiv (X := X) (Y := T)
    let b := (adj.homEquiv X (objB Ω)).symm
    have he : (fun f : Z ⟶ T.obj ↦ f ≫ r) = b ∘ a.symm := by
      funext f
      rw [Function.comp_apply, Adjunction.homEquiv_counit]
      change f ≫ r = a (a.symm f) ≫ r
      rw [a.apply_symm_apply]
    rw [he]
    exact b.bijective.comp a.symm.bijective
  haveI : IsIso r := coreflection_isIso hΩ hNoMeas r (fun Z hZ ↦ h Z (hSub Z hZ))
    (h T.obj T.property)
  exact C.prop_of_iso (asIso r) T.property

/-- Main theorem matching `LPAC.Challenges.Problem01_02.problem01_02_counterexample`. -/
theorem problem01_02_counterexample :
    ∀ (ρ : Cardinal.{0}), ℵ₀ ≤ ρ →
    (¬ ∃ κ : Cardinal.{0}, ρ < κ ∧ IsMeasurableCardinal κ) →
    ∃ (D : Type 0) (_ : SmallCategory D)
      (U B : D ⥤ Type 0) (σ : U ⟶ B),
      IsRegularEpi σ ∧
      let A : ObjectProperty (D ⥤ Type 0) :=
        fun Z ↦ Function.Bijective (fun (f : Z ⟶ U) ↦ f ≫ σ)
      ¬ A B ∧
      ∀ (C : ObjectProperty (D ⥤ Type 0)),
        C.IsClosedUnderIsomorphisms →
        C.ι.IsLeftAdjoint →
        A ≤ C →
        C B := by
  intro ρ hρ hNoMeas
  let Ω := ρ.out
  have hcard : Cardinal.mk Ω = ρ := Cardinal.mk_out ρ
  have hΩ : ℵ₀ ≤ Cardinal.mk Ω := hcard.symm ▸ hρ
  obtain ⟨D, catD, ⟨e⟩⟩ := exists_presheaf_equiv Ω hΩ
  letI : SmallCategory D := catD
  let U := e.functor.obj (objU Ω)
  let B := e.functor.obj (objB Ω)
  let σ := e.functor.map (sigmaMap Ω)
  have hreg : IsRegularEpi σ := by
    obtain ⟨⟨t⟩⟩ := isRegularEpi_sigmaMap Ω hΩ
    exact ⟨⟨⟨e.functor.obj t.W, e.functor.map t.left, e.functor.map t.right,
      by rw [← e.functor.map_comp, ← e.functor.map_comp, t.w],
      isColimitCoforkMapOfIsColimit e.functor t.w t.isColimit⟩⟩⟩
  let A : ObjectProperty (D ⥤ Type 0) :=
    fun Z ↦ Function.Bijective (fun (f : Z ⟶ U) ↦ f ≫ σ)
  have hA (Z : FinSuppPair Ω) : IsColocal Z ↔ A (e.functor.obj Z) := by
    let a := e.fullyFaithfulFunctor.homEquiv (X := Z) (Y := objU Ω)
    let b := e.fullyFaithfulFunctor.homEquiv (X := Z) (Y := objB Ω)
    change Function.Bijective (fun (f : Z ⟶ objU Ω) ↦ f ≫ sigmaMap Ω) ↔
      Function.Bijective (fun (f : e.functor.obj Z ⟶ U) ↦ f ≫ σ)
    have he (f : Z ⟶ objU Ω) : b (f ≫ sigmaMap Ω) = a f ≫ σ :=
      e.functor.map_comp _ _
    constructor
    · intro h
      have h' := b.bijective.comp (h.comp a.symm.bijective)
      simpa only [Function.comp_def, he, Equiv.apply_symm_apply] using h'
    · intro h
      have h' := b.symm.bijective.comp (h.comp a.bijective)
      simpa only [Function.comp_def, ← he, Equiv.symm_apply_apply] using h'
  refine ⟨D, catD, U, B, σ, hreg, fun hb ↦ not_colocal_objB Ω hΩ ((hA _).mpr hb), ?_⟩
  intro C hIso hCoref hSub
  letI := hIso
  letI := hCoref
  let C' : ObjectProperty (FinSuppPair Ω) := fun Z ↦ C (e.functor.obj Z)
  have hIso' : C'.IsClosedUnderIsomorphisms :=
    ⟨fun i h ↦ C.prop_of_iso (e.functor.mapIso i) h⟩
  let L := C.lift (C'.ι ⋙ e.functor) (fun X ↦ X.property)
  letI : L.EssSurj := ⟨fun X ↦
    ⟨⟨e.inverse.obj X.obj, C.prop_of_iso (e.counitIso.app X.obj).symm X.property⟩,
      ⟨C.isoMk (e.counitIso.app X.obj)⟩⟩⟩
  letI : L.IsEquivalence := { }
  have hcomp : (C'.ι ⋙ e.functor).IsLeftAdjoint :=
    (inferInstance : (L ⋙ C.ι).IsLeftAdjoint)
  have hCoref' := (Functor.isLeftAdjoint_comp_iff_left C'.ι e.functor).mp hcomp
  exact objB_mem_of_coreflective Ω hΩ (by simpa only [hcard] using hNoMeas)
    C' hIso' hCoref' (fun Z h ↦ hSub _ ((hA Z).mp h))

end

#print axioms problem01_02_counterexample

end LPAC.Problem01_02
