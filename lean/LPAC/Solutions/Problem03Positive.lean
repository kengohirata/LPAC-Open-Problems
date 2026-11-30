import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Generator.StrongGenerator
import Mathlib.CategoryTheory.Limits.Shapes.StrongEpi
import Mathlib.CategoryTheory.ObjectProperty.Local
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Functor.EpiMono
import Mathlib.CategoryTheory.Yoneda
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
import Mathlib.CategoryTheory.Subobject.Limits
import Mathlib.CategoryTheory.Presentable.OrthogonalReflection
import Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda
import Mathlib.CategoryTheory.Functor.KanExtension.DenseIff
import Mathlib.CategoryTheory.Monad.Limits
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.CategoryTheory.RestrictedYoneda
import Mathlib.CategoryTheory.Presentable.Directed
import Mathlib.CategoryTheory.Presentable.Type
import LPAC.Defs.GeneratedObject
import LPAC.Defs.InfinitaryLogic

open CategoryTheory CategoryTheory.Limits CategoryTheory.Presheaf Opposite Cardinal LPAC.Defs

namespace LPAC.Problem03Positive

/-!
# Problem III positive results

* Lemma III.4.1 identifies the essential image of a reflection by its units.
* Lemma III.5.1 and Corollary III.5.2 bound strong quotient models by elementary
  substructures. Small codes for sentences handle arbitrary theories in the
  larger syntax universe. The witness closure adapts the construction in
  `Problem13Main.lean` and includes rules for the operations.
* Proposition III.5.3 uses directed presentations by images of small coproducts
  of generators. For (1), the wide pushouts of strong quotients and the binary
  pushouts comparing them give a small family of reflection units, following
  Di Liberti and Rosický, *Enriched Locally Generated Categories*, Theorem 2.18.
  For (2), completeness and well-poweredness give image factorizations, and a
  strong quotient is determined up to isomorphism by a diagram of bounded images.
* Corollary III.5.5 transports the model quotient bound along an equivalence.
-/

theorem problem03_units_orthogonality.{v, u}
    {P K : Type u} [Category.{v} P] [Category.{v} K]
    {L : P ⥤ K} {J : K ⥤ P} (adj : L ⊣ J) [J.Full] [J.Faithful] :
    (∀ X : P, (∃ A : K, Nonempty (J.obj A ≅ X)) ↔
      ∀ Y : P, Function.Bijective (fun f : J.obj (L.obj Y) ⟶ X ↦ adj.unit.app Y ≫ f)) ∧
    (∀ (S : MorphismProperty K) (X : P),
      (∃ A : K, S.isLocal A ∧ Nonempty (J.obj A ≅ X)) ↔
        (∀ Y : P, Function.Bijective (fun f : J.obj (L.obj Y) ⟶ X ↦ adj.unit.app Y ≫ f)) ∧
        (∀ ⦃U V : K⦄ (s : U ⟶ V), S s →
          Function.Bijective (fun f : J.obj V ⟶ X ↦ J.map s ≫ f))) := by
  let ff := Functor.FullyFaithful.ofFullyFaithful J
  have image (A : K) (Y : P) :
      Function.Bijective (fun f : J.obj (L.obj Y) ⟶ J.obj A ↦ adj.unit.app Y ≫ f) := by
    let e := (ff.homEquiv (X := L.obj Y) (Y := A)).symm.trans
      (adj.homEquiv Y A)
    have h : (fun f : J.obj (L.obj Y) ⟶ J.obj A ↦ adj.unit.app Y ≫ f) =
        (e : _ → _) := by
      funext f
      simp [e, Adjunction.homEquiv_unit]
    rw [h]
    exact e.bijective
  have transport {U V X X' : P} (f : U ⟶ V) (i : X ≅ X') :
      Function.Bijective (fun g : V ⟶ X ↦ f ≫ g) ↔
        Function.Bijective (fun g : V ⟶ X' ↦ f ≫ g) := by
    constructor <;> intro h
    · constructor
      · intro g k hk
        apply (cancel_mono i.inv).mp
        apply h.1
        simpa only [Category.assoc] using congrArg (· ≫ i.inv) hk
      · intro g
        obtain ⟨k, hk⟩ := h.2 (g ≫ i.inv)
        exact ⟨k ≫ i.hom, by
          change f ≫ k = _ at hk
          exact (Category.assoc _ _ _).symm.trans (by rw [hk]; simp)⟩
    · constructor
      · intro g k hk
        apply (cancel_mono i.hom).mp
        apply h.1
        simpa only [Category.assoc] using congrArg (· ≫ i.hom) hk
      · intro g
        obtain ⟨k, hk⟩ := h.2 (g ≫ i.hom)
        exact ⟨k ≫ i.inv, by
          change f ≫ k = _ at hk
          exact (Category.assoc _ _ _).symm.trans (by rw [hk]; simp)⟩
  have units (X : P) : (∃ A : K, Nonempty (J.obj A ≅ X)) ↔
      ∀ Y : P, Function.Bijective (fun f : J.obj (L.obj Y) ⟶ X ↦ adj.unit.app Y ≫ f) := by
    constructor
    · rintro ⟨A, ⟨i⟩⟩ Y
      exact (transport _ i).mp (image A Y)
    · intro h
      obtain ⟨g, hg⟩ := (h X).2 (𝟙 X)
      have hg' : g ≫ adj.unit.app X = 𝟙 _ := (image (L.obj X) X).1 (by
        simp [← Category.assoc, hg])
      exact ⟨L.obj X, ⟨⟨g, adj.unit.app X, hg', hg⟩⟩⟩
  refine ⟨units, fun S X ↦ ?_⟩
  have local_iff (A : K) (i : J.obj A ≅ X) :
      S.isLocal A ↔ ∀ ⦃U V : K⦄ (s : U ⟶ V), S s →
        Function.Bijective (fun f : J.obj V ⟶ X ↦ J.map s ≫ f) := by
    rw [MorphismProperty.isLocal_iff]
    apply forall_congr'
    intro U
    apply forall_congr'
    intro V
    apply forall_congr'
    intro s
    apply imp_congr_right
    intro _
    rw [← transport _ i]
    have eq : (fun f : J.obj V ⟶ J.obj A ↦ J.map s ≫ f) =
        J.map ∘ (fun f : V ⟶ A ↦ s ≫ f) ∘ (ff.homEquiv (X := V) (Y := A)).symm := by
      funext f
      simp [Function.comp_def]
    rw [eq, (ff.map_bijective U A).of_comp_iff', Function.Bijective.of_comp_iff _
      (ff.homEquiv (X := V) (Y := A)).symm.bijective]
  constructor
  · rintro ⟨A, hA, ⟨i⟩⟩
    exact ⟨(units X).mp ⟨A, ⟨i⟩⟩, (local_iff A i).mp hA⟩
  · rintro ⟨h, hS⟩
    obtain ⟨A, ⟨i⟩⟩ := (units X).mpr h
    exact ⟨A, (local_iff A i).mpr hS, ⟨i⟩⟩

noncomputable section

section ElementarySubstructures

variable {Sig : MultiSignature.{0}} {χ : Cardinal.{0}}

/-- Codes for contexts use subsets of a fixed small type for all bound blocks. -/
private abbrev ContextCode (Sig : MultiSignature.{0}) (χ : Cardinal.{0}) :=
  List (Σ W : Set χ.out, W → Sig.SortIdx)

private def context (Sig : MultiSignature.{0}) (χ : Cardinal.{0}) :
    ContextCode Sig χ → SortedCtx Sig
  | [] => SortedCtx.empty Sig
  | ⟨W, ws⟩ :: rest => (context Sig χ rest).extend W ws

private inductive TermCode (Sig : MultiSignature.{0}) (Γ : SortedCtx Sig) :
    Sig.SortIdx → Type
  | var (v : Γ.Var) : TermCode Sig Γ (Γ.sortOf v)
  | app (f : Sig.Op) (args : ∀ i : Sig.opArity f, TermCode Sig Γ (Sig.opArgSort f i)) :
      TermCode Sig Γ (Sig.opResSort f)

private def TermCode.decode {Γ : SortedCtx Sig} {s : Sig.SortIdx} :
    TermCode Sig Γ s → MultiTerm Sig Γ s
  | .var v => .var v
  | .app f args => .app f (fun i ↦ (args i).decode)

private inductive FormulaCode (Sig : MultiSignature.{0}) (χ : Cardinal.{0}) :
    ContextCode Sig χ → Type
  | eq {c s} (t u : TermCode Sig (context Sig χ c) s) : FormulaCode Sig χ c
  | rel {c} (r : Sig.Rel)
      (args : ∀ i, TermCode Sig (context Sig χ c) (Sig.relArgSort r i)) : FormulaCode Sig χ c
  | not {c} (φ : FormulaCode Sig χ c) : FormulaCode Sig χ c
  | or {c} {I : Set χ.out} (hI : #I < χ) (φ : I → FormulaCode Sig χ c) : FormulaCode Sig χ c
  | exists' {c} {W : Set χ.out} (hW : #W < χ) (ws : W → Sig.SortIdx)
      (φ : FormulaCode Sig χ (⟨W, ws⟩ :: c)) : FormulaCode Sig χ c

private def FormulaCode.decode {c : ContextCode Sig χ} :
    FormulaCode Sig χ c → InfFormula Sig χ (context Sig χ c)
  | .eq t u => .eq t.decode u.decode
  | .rel r args => .rel r (fun i ↦ (args i).decode)
  | .not φ => .not φ.decode
  | .or h φ => .or h (fun i ↦ (φ i).decode)
  | .exists' h ws φ => .exists' h ws φ.decode

private structure ContextEquiv (Γ Δ : SortedCtx Sig) where
  vars : Γ.Var ≃ Δ.Var
  sorts (v : Γ.Var) : Δ.sortOf (vars v) = Γ.sortOf v

private def ContextEquiv.pull {Γ Δ : SortedCtx Sig} (e : ContextEquiv Γ Δ)
    {B : MultiStruc Sig} (a : Assignment Δ B) : Assignment Γ B :=
  fun v ↦ cast (congrArg B.carrier (e.sorts v)) (a (e.vars v))

private def TermCode.encode {Γ Δ : SortedCtx Sig} (e : ContextEquiv Γ Δ)
    {s : Sig.SortIdx} : MultiTerm Sig Γ s → TermCode Sig Δ s
  | .var v => e.sorts v ▸ .var (e.vars v)
  | .app f args => .app f (fun i ↦ encode e (args i))

private theorem TermCode.eval_encode {Γ Δ : SortedCtx Sig} (e : ContextEquiv Γ Δ)
    {B : MultiStruc Sig} (a : Assignment Δ B) {s : Sig.SortIdx} (t : MultiTerm Sig Γ s) :
    (TermCode.encode e t).decode.eval a = t.eval (e.pull a) := by
  induction t with
  | var v =>
      have h {s₁ s₂ : Sig.SortIdx} (hs : s₁ = s₂) (t : TermCode Sig Δ s₁) :
          (hs ▸ t : TermCode Sig Δ s₂).decode.eval a =
            cast (congrArg B.carrier hs) (t.decode.eval a) := by cases hs; rfl
      exact h (e.sorts v) (.var (e.vars v))
  | app f args ih =>
      exact congrArg (B.interpOp f) (funext ih)

private def blockEmbedding {W : Type} (h : #W < χ) : W ↪ χ.out :=
  ((Cardinal.le_def _ _).mp (by simpa only [Cardinal.mk_out] using h.le)).some

private abbrev blockEquiv {W : Type} (h : #W < χ) :
    W ≃ Set.range (blockEmbedding h) :=
  Equiv.ofInjective (blockEmbedding h) (blockEmbedding h).injective

private theorem block_small {W : Type} (h : #W < χ) : #(Set.range (blockEmbedding h)) < χ :=
  (Cardinal.mk_congr (blockEquiv h)) ▸ h

private def ContextEquiv.extend {Γ Δ : SortedCtx Sig} (e : ContextEquiv Γ Δ)
    {W W' : Type} (b : W ≃ W') (ws : W → Sig.SortIdx) :
    ContextEquiv (Γ.extend W ws) (Δ.extend W' (ws ∘ b.symm)) where
  vars := Equiv.sumCongr e.vars b
  sorts v := by
    cases v with
    | inl v => exact e.sorts v
    | inr w => exact congrArg ws (b.symm_apply_apply w)

private def FormulaCode.encode {Γ : SortedCtx Sig} {c : ContextCode Sig χ}
    (e : ContextEquiv Γ (context Sig χ c)) (φ : InfFormula Sig χ Γ) : FormulaCode Sig χ c := by
  induction φ generalizing c with
  | eq t u => exact .eq (TermCode.encode e t) (TermCode.encode e u)
  | rel r args => exact .rel r (fun i ↦ TermCode.encode e (args i))
  | not φ ih => exact .not (ih e)
  | or h φ ih => exact .or (block_small h) (fun i ↦ ih ((blockEquiv h).symm i) e)
  | exists' h ws φ ih =>
      let b := blockEquiv h
      exact .exists' (block_small h) (ws ∘ b.symm)
        (ih (c := ⟨_, ws ∘ b.symm⟩ :: c) (e.extend b ws))

variable [Fact χ.IsRegular]

/-- Occurrences of subformulas, including the root, indexed in `Type 0`. -/
private def SubIdx {Γ : SortedCtx Sig} (φ : InfFormula Sig χ Γ) : Type := by
  induction φ with
  | eq | rel => exact PUnit
  | not _ child => exact Option child
  | or _ _ children => exact Option (Σ i, children i)
  | exists' _ _ _ child => exact Option child

private def subformula {Γ : SortedCtx Sig} (φ : InfFormula Sig χ Γ) :
    SubIdx φ → Σ Δ : SortedCtx Sig, InfFormula Sig χ Δ := by
  induction φ with
  | eq t u => exact fun _ ↦ ⟨_, .eq t u⟩
  | rel r args => exact fun _ ↦ ⟨_, .rel r args⟩
  | not ψ child =>
      exact fun k ↦ match k with | none => ⟨_, .not ψ⟩ | some j => child j
  | or h ψ children =>
      exact fun k ↦ match k with | none => ⟨_, .or h ψ⟩ | some ⟨i, j⟩ => children i j
  | exists' h ws ψ child =>
      exact fun k ↦ match k with | none => ⟨_, .exists' h ws ψ⟩ | some j => child j

private theorem extend_small {Γ : SortedCtx Sig} {W : Type} {ws : W → Sig.SortIdx}
    (hΓ : #Γ.Var < χ) (hW : #W < χ) : #(Γ.extend W ws).Var < χ := by
  change #(Γ.Var ⊕ W) < χ
  rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
  exact Cardinal.add_lt_of_lt (Fact.out : χ.IsRegular).aleph0_le hΓ hW

private theorem subformula_small {Γ : SortedCtx Sig} (φ : InfFormula Sig χ Γ) (hΓ : #Γ.Var < χ)
    (k : SubIdx φ) : #(subformula φ k).1.Var < χ := by
  induction φ with
  | eq | rel => exact hΓ
  | not ψ ih =>
      cases k with
      | none => exact hΓ
      | some k => exact ih hΓ k
  | or h ψ ih =>
      cases k with
      | none => exact hΓ
      | some k => exact ih k.1 hΓ k.2
  | exists' h ws ψ ih =>
      cases k with
      | none => exact hΓ
      | some k => exact ih (extend_small hΓ h) k

private abbrev Carrier (B : MultiStruc Sig) := ∀ g : Sig.SortIdx, Set (B.carrier g)
private abbrev Tuple (B : MultiStruc Sig) (Γ : SortedCtx Sig) := Assignment Γ B
private abbrev Subtuple {B : MultiStruc Sig} (M : Carrier B) (Γ : SortedCtx Sig) :=
  ∀ x : Γ.Var, M (Γ.sortOf x)

private abbrev appendTuple {B : MultiStruc Sig} {Γ : SortedCtx Sig} {W : Type} {ws : W → Sig.SortIdx}
    (a : Tuple B Γ) (b : ∀ w, B.carrier (ws w)) :
    Tuple B (Γ.extend W ws) :=
  fun x ↦ match x with | .inl v => a v | .inr w => b w

omit [Fact χ.IsRegular] in
private theorem realize_exists {B : MultiStruc Sig} {Γ : SortedCtx Sig} {W : Type} {ws : W → Sig.SortIdx}
    (h : #W < χ) (ψ : InfFormula Sig χ (Γ.extend W ws)) (a : Tuple B Γ) :
    (InfFormula.exists' h ws ψ).Realize a ↔
      ∃ b : ∀ w, B.carrier (ws w), ψ.Realize (appendTuple a b) := by
  rw [InfFormula.Realize.eq_5 Γ a W h ws ψ]
  refine exists_congr fun b ↦ Iff.of_eq ?_
  apply congrArg (fun v ↦ ψ.Realize v)
  funext x
  cases x <;> rfl

private def blockTupleEquiv {B : MultiStruc Sig} {W W' : Type} (b : W ≃ W')
    (ws : W → Sig.SortIdx) :
    (∀ i : W', B.carrier (ws (b.symm i))) ≃ (∀ w : W, B.carrier (ws w)) :=
  ((b.piCongr fun w ↦ Equiv.cast (congrArg B.carrier
    (congrArg ws (b.symm_apply_apply w).symm)))).symm

private theorem blockTupleEquiv_apply {B : MultiStruc Sig} {W W' : Type} (b : W ≃ W')
    (ws : W → Sig.SortIdx) (a : ∀ i : W', B.carrier (ws (b.symm i))) (w : W) :
    blockTupleEquiv (B := B) b ws a w =
      cast (congrArg B.carrier (congrArg ws (b.symm_apply_apply w))) (a (b w)) := by
  rw [blockTupleEquiv, Equiv.piCongr_symm_apply]
  rfl

omit [Fact χ.IsRegular] in
private theorem FormulaCode.realize_encode {B : MultiStruc Sig} {Γ : SortedCtx Sig}
    (φ : InfFormula Sig χ Γ) {c : ContextCode Sig χ}
    (e : ContextEquiv Γ (context Sig χ c)) (a : Assignment (context Sig χ c) B) :
    (FormulaCode.encode e φ).decode.Realize a ↔ φ.Realize (e.pull a) := by
  induction φ generalizing c with
  | eq t u =>
      change (TermCode.encode e t).decode.eval a = (TermCode.encode e u).decode.eval a ↔ _
      simp only [TermCode.eval_encode, InfFormula.Realize]
  | rel r args =>
      change B.interpRel r (fun i ↦ (TermCode.encode e (args i)).decode.eval a) ↔ _
      simp only [TermCode.eval_encode, InfFormula.Realize]
  | not φ ih => exact (ih e a).not
  | or h φ ih =>
      let b := blockEquiv h
      change (∃ j, (FormulaCode.encode e (φ (b.symm j))).decode.Realize a) ↔
        ∃ i, (φ i).Realize (e.pull a)
      exact (exists_congr fun j ↦ ih (b.symm j) e a).trans (b.symm.exists_congr fun _ ↦ Iff.rfl)
  | @exists' Γ W h ws φ ih =>
      let b := blockEquiv h
      let e' := e.extend b ws
      let ψ := (FormulaCode.encode (c := ⟨_, ws ∘ b.symm⟩ :: c) e' φ).decode
      change (InfFormula.exists' (block_small h) (ws ∘ b.symm) ψ).Realize a ↔ _
      refine (realize_exists (block_small h) ψ a).trans
        (Iff.trans ?_ (realize_exists h φ (e.pull a)).symm)
      refine (exists_congr fun t ↦ ?_).trans
        ((blockTupleEquiv (B := B) b ws).exists_congr fun _ ↦ Iff.rfl)
      have heq : e'.pull (appendTuple (ws := ws ∘ b.symm) a t) =
          appendTuple (ws := ws) (e.pull a) (blockTupleEquiv (B := B) b ws t) := by
        funext v
        cases v with
        | inl v => rfl
        | inr w => exact (blockTupleEquiv_apply b ws t w).symm
      exact (ih (c := ⟨_, ws ∘ b.symm⟩ :: c) e' (appendTuple (ws := ws ∘ b.symm) a t)).trans (Iff.of_eq (congrArg (φ.Realize (A := B)) heq))

private def sentenceCode (φ : InfSentence Sig χ) : FormulaCode Sig χ [] :=
  FormulaCode.encode ⟨Equiv.refl _, fun _ ↦ rfl⟩ φ

omit [Fact χ.IsRegular] in
private theorem sentenceCode_models (B : MultiStruc Sig) (φ : InfSentence Sig χ) :
    InfSentence.Models B (sentenceCode φ).decode ↔ φ.Models B := by
  apply (FormulaCode.realize_encode φ _ _).trans
  have h : (ContextEquiv.pull (Γ := SortedCtx.empty Sig) (Δ := context Sig χ [])
      ⟨Equiv.refl _, fun _ ↦ rfl⟩ (B := B) (fun v ↦ PEmpty.elim v)) =
      (fun v ↦ PEmpty.elim v) := funext fun v ↦ PEmpty.elim v
  exact Iff.of_eq (congrArg φ.Realize h)

/-- A possibly partial operation with a tuple of outputs. A Skolem rule is defined
exactly when its existential formula has a witness in the ambient structure. -/
private structure ClosureRule (B : MultiStruc Sig) where
  input : SortedCtx Sig
  output : SortedCtx Sig
  domain : Tuple B input → Prop
  value : ∀ a, domain a → Tuple B output

private def ClosedUnder {B : MultiStruc Sig} (M : Carrier B) (r : ClosureRule B) : Prop :=
  ∀ (a : Subtuple M r.input) (h : r.domain (fun x ↦ (a x).1)) (w : r.output.Var),
    r.value (fun x ↦ (a x).1) h w ∈ M (r.output.sortOf w)

private noncomputable def skolemRule (B : MultiStruc Sig) {Γ : SortedCtx Sig}
    (φ : InfFormula Sig χ Γ) : ClosureRule B :=
  match φ with
  | .exists' _ ws ψ =>
      ⟨Γ, ⟨_, ws⟩, fun a ↦ ∃ b, ψ.Realize (appendTuple a b), fun _ h ↦ h.choose⟩
  | _ => ⟨Γ, SortedCtx.empty _, fun _ ↦ True, fun _ _ x ↦ PEmpty.elim x⟩

omit [Fact χ.IsRegular] in
private theorem skolemRule_input (B : MultiStruc Sig) {Γ : SortedCtx Sig} (φ : InfFormula Sig χ Γ) :
    (skolemRule B φ).input = Γ := by
  cases φ <;> rfl

private theorem skolemRule_output_small (B : MultiStruc Sig) {Γ : SortedCtx Sig} (φ : InfFormula Sig χ Γ) :
    #(skolemRule B φ).output.Var < χ := by
  have h : #PEmpty.{1} < χ := by
    rw [Cardinal.mk_pempty]
    exact Cardinal.aleph0_pos.trans_le (Fact.out : χ.IsRegular).aleph0_le
  cases φ <;> assumption

private def opRule (B : MultiStruc Sig) (f : Sig.Op) : ClosureRule B where
  input := ⟨Sig.opArity f, Sig.opArgSort f⟩
  output := ⟨PUnit, fun _ ↦ Sig.opResSort f⟩
  domain _ := True
  value a _ _ := B.interpOp f a

private def inducedSub {B : MultiStruc Sig} (M : Carrier B)
    (hOp : ∀ f, ClosedUnder M (opRule B f)) : MultiStruc Sig where
  carrier s := M s
  interpOp f a := ⟨B.interpOp f (fun i ↦ (a i).1), hOp f a trivial PUnit.unit⟩
  interpRel r a := B.interpRel r (fun i ↦ (a i).1)

private def inducedInclusion {B : MultiStruc Sig} {M : Carrier B}
    (hOp : ∀ f, ClosedUnder M (opRule B f)) : MultiHom (inducedSub M hOp) B where
  toFun _ := Subtype.val
  map_op _ _ := rfl
  map_rel _ _ := id

private theorem eval_induced {B : MultiStruc Sig} {M : Carrier B}
    (hOp : ∀ f, ClosedUnder M (opRule B f)) {Γ : SortedCtx Sig}
    (a : Subtuple M Γ) {g : Sig.SortIdx} (t : MultiTerm Sig Γ g) :
    ((t.eval (A := inducedSub M hOp) a : M g)).1 =
      t.eval (A := B) (fun x ↦ (a x).1) := by
  induction t with
  | var => rfl
  | app f _ ih => exact congrArg (B.interpOp f) (funext ih)

omit [Fact χ.IsRegular] in
private theorem realize_induced {B : MultiStruc Sig} {M : Carrier B}
    (hOp : ∀ f, ClosedUnder M (opRule B f)) {Γ : SortedCtx Sig} (φ : InfFormula Sig χ Γ)
    (hφ : ∀ k : SubIdx φ, ClosedUnder M (skolemRule B (subformula φ k).2))
    (a : Subtuple M Γ) :
    φ.Realize (A := inducedSub M hOp) a ↔
      φ.Realize (A := B) (fun x ↦ (a x).1) := by
  induction φ with
  | eq t u =>
      change t.eval (A := inducedSub M hOp) a =
          u.eval (A := inducedSub M hOp) a ↔
        t.eval (A := B) (fun x ↦ (a x).1) =
          u.eval (A := B) (fun x ↦ (a x).1)
      exact Subtype.val_injective.eq_iff.symm.trans
        (Iff.of_eq (congrArg₂ Eq (eval_induced hOp a t) (eval_induced hOp a u)))
  | rel r args =>
      change B.interpRel r (fun i ↦ ((args i).eval (A := inducedSub M hOp) a).1) ↔
        B.interpRel r (fun i ↦ (args i).eval (A := B) (fun x ↦ (a x).1))
      exact Iff.of_eq (congrArg (B.interpRel r) (funext fun i ↦ eval_induced hOp a (args i)))
  | not ψ ih => exact (ih (fun k ↦ hφ (some k)) a).not
  | or h ψ ih => exact exists_congr fun i ↦ ih i (fun k ↦ hφ (some ⟨i, k⟩)) a
  | @exists' Γ W hW ws ψ ih =>
      refine (realize_exists (B := inducedSub M hOp) hW ψ a).trans
        (Iff.trans ?_ (realize_exists (B := B) hW ψ (fun x ↦ (a x).1)).symm)
      have body := fun (b : ∀ w, M (ws w)) ↦
        ih (fun k ↦ hφ (some k)) (appendTuple (B := inducedSub M hOp) (ws := ws) a b)
      have append_coe (b : ∀ w, M (ws w)) :
          (fun x ↦ (appendTuple (B := inducedSub M hOp) (ws := ws) a b x).1) =
            appendTuple (B := B) (fun x ↦ (a x).1) (fun w ↦ (b w).1) := by
        funext x
        cases x <;> rfl
      constructor
      · rintro ⟨b, hb⟩
        exact ⟨fun w ↦ (b w).1, append_coe b ▸ (body b).mp hb⟩
      · intro hex
        let b : ∀ w, M (ws w) := fun w ↦ ⟨hex.choose w, hφ none a hex w⟩
        exact ⟨b, (body b).mpr (append_coe b ▸ hex.choose_spec)⟩

private theorem empty_small : #(SortedCtx.empty Sig).Var < χ := by
  change #PEmpty.{1} < χ
  rw [Cardinal.mk_pempty]
  exact Cardinal.aleph0_pos.trans_le (Fact.out : χ.IsRegular).aleph0_le

private theorem card_sigma_le {I : Type} {X : I → Type} {μ : Cardinal}
    (hμ : ℵ₀ ≤ μ) (hI : #I ≤ μ) (hX : ∀ i, #(X i) ≤ μ) : #(Σ i, X i) ≤ μ := by
  rw [Cardinal.mk_sigma]
  calc
    Cardinal.sum (fun i ↦ #(X i)) ≤ #I * ⨆ i, #(X i) := Cardinal.sum_le_mk_mul_iSup _
    _ ≤ μ * μ := mul_le_mul' hI (ciSup_le' hX)
    _ = μ := Cardinal.mul_eq_self hμ

private theorem card_union_le {I X : Type} {μ : Cardinal}
    (hμ : ℵ₀ ≤ μ) (hI : #I ≤ μ) (s : I → Set X) (hs : ∀ i, #(s i) ≤ μ) :
    #(⋃ i, s i) ≤ μ :=
  (Cardinal.mk_iUnion_le_sum_mk (f := s)).trans
    (by simpa only [Cardinal.mk_sigma] using card_sigma_le hμ hI hs)

/-- For infinite `ν`, exponentiation of `2 ^ ν` by any arity at most `ν`
gives at most `2 ^ ν`. -/
private theorem card_tuple_le {W : Type} {X : W → Type} {ν : Cardinal}
    (hν : ℵ₀ ≤ ν) (hW : #W ≤ ν) (hX : ∀ w, #(X w) ≤ 2 ^ ν) :
    #(∀ w, X w) ≤ 2 ^ ν := by
  calc
    #(∀ w, X w) = Cardinal.prod (fun w ↦ #(X w)) := Cardinal.mk_pi _
    _ ≤ Cardinal.prod (fun _ : W ↦ 2 ^ ν) := Cardinal.prod_le_prod _ _ hX
    _ = (2 ^ ν) ^ #W := Cardinal.prod_const' _ _
    _ ≤ (2 ^ ν) ^ ν := Cardinal.power_le_power_left
      (ne_of_gt (Cardinal.aleph0_pos.trans_le hν |>.trans (Cardinal.cantor ν))) hW
    _ = 2 ^ ν := by rw [← Cardinal.power_mul, Cardinal.mul_eq_self hν]

variable {B : MultiStruc Sig} {R : Type}

private abbrev Application (rules : R → ClosureRule B) (M : Carrier B) :=
  Σ r, Σ _a : {a : Subtuple M (rules r).input // (rules r).domain (fun x ↦ (a x).1)},
    (rules r).output.Var

private def ruleOutput (rules : R → ClosureRule B) (M : Carrier B)
    (p : Application rules M) : Σ g, B.carrier g :=
  ⟨(rules p.1).output.sortOf p.2.2,
    (rules p.1).value (fun x ↦ (p.2.1.1 x).1) p.2.1.2 p.2.2⟩

private def closureStep (rules : R → ClosureRule B) (M : Carrier B) : Carrier B :=
  fun g ↦ M g ∪ ((fun x : B.carrier g ↦
    (⟨g, x⟩ : Σ g, B.carrier g)) ⁻¹' Set.range (ruleOutput rules M))

private theorem subset_closureStep (rules : R → ClosureRule B) (M : Carrier B) (g : Sig.SortIdx) :
    M g ⊆ closureStep rules M g := Set.subset_union_left

private theorem card_closureStep (rules : R → ClosureRule B) {ν : Cardinal}
    (hν : ℵ₀ ≤ ν) (hR : #R ≤ ν)
    (hin : ∀ r, #(rules r).input.Var ≤ ν) (hout : ∀ r, #(rules r).output.Var ≤ ν)
    {M : Carrier B} (hM : ∀ g, #(M g) ≤ 2 ^ ν) (g : Sig.SortIdx) :
    #(closureStep rules M g) ≤ 2 ^ ν := by
  have hμ : ℵ₀ ≤ 2 ^ ν := hν.trans (Cardinal.cantor ν).le
  have happ : #(Application rules M) ≤ 2 ^ ν :=
    card_sigma_le hμ (hR.trans (Cardinal.cantor ν).le) fun r ↦
      card_sigma_le hμ ((Cardinal.mk_subtype_le _).trans
        (card_tuple_le hν (hin r) (fun x ↦ hM ((rules r).input.sortOf x)))) fun _ ↦
          (hout r).trans (Cardinal.cantor ν).le
  have hnew : #(Sigma.mk g ⁻¹' Set.range (ruleOutput rules M)) ≤ 2 ^ ν :=
    (Cardinal.mk_le_of_injective
      (f := fun x : (Sigma.mk g ⁻¹' Set.range (ruleOutput rules M)) ↦
        (⟨Sigma.mk g x.1, x.2⟩ : Set.range (ruleOutput rules M)))
      (fun _ _ h ↦ Subtype.ext (Sigma.mk.inj_iff.mp (congrArg Subtype.val h)).2.eq)).trans
      (Cardinal.mk_range_le.trans happ)
  exact (Cardinal.mk_union_le _ _).trans
    ((add_le_add (hM g) hnew).trans_eq (Cardinal.add_eq_self hμ))

private noncomputable def closureStages (rules : R → ClosureRule B) (seed : Carrier B)
    (o : Ordinal.{0}) : Carrier B :=
  o.limitRecOn seed (fun _ M ↦ closureStep rules M)
    (fun limit _ earlier g ↦ ⋃ i : limit.ToType, earlier i (Ordinal.ToType.toOrd i).2 g)

private theorem closureStages_zero (rules : R → ClosureRule B) (seed : Carrier B) :
    closureStages rules seed 0 = seed := by
  simp only [closureStages, Ordinal.limitRecOn_zero]

private theorem closureStages_succ (rules : R → ClosureRule B) (seed : Carrier B)
    (o : Ordinal.{0}) :
    closureStages rules seed (o + 1) = closureStep rules (closureStages rules seed o) := by
  simp only [closureStages, Ordinal.limitRecOn_add_one]

private theorem closureStages_limit (rules : R → ClosureRule B) (seed : Carrier B)
    {o : Ordinal.{0}} (ho : Order.IsSuccLimit o) (g : Sig.SortIdx) :
    closureStages rules seed o g = ⋃ i : o.ToType, closureStages rules seed i g := by
  simp only [closureStages, Ordinal.limitRecOn_limit _ _ _ _ ho]

private theorem stages_mono (rules : R → ClosureRule B) (seed : Carrier B)
    (g : Sig.SortIdx) {a b : Ordinal.{0}} (hab : a ≤ b) :
    closureStages rules seed a g ⊆ closureStages rules seed b g := by
  induction b using Ordinal.limitRecOn generalizing a with
  | zero =>
      obtain rfl : a = 0 := le_antisymm hab bot_le
      exact Set.Subset.rfl
  | add_one b ih =>
      rcases hab.eq_or_lt with rfl | hab
      · exact Set.Subset.rfl
      · have h : a ≤ b := by simpa [← Order.succ_eq_add_one] using hab
        rw [closureStages_succ]
        exact (ih h).trans (subset_closureStep rules _ g)
  | limit b hb _ =>
      rcases hab.eq_or_lt with rfl | hab
      · exact Set.Subset.rfl
      · rw [closureStages_limit rules seed hb]
        let i : b.ToType := Ordinal.ToType.mk ⟨a, hab⟩
        have hi : (i : Ordinal.{0}) = a := congrArg Subtype.val
          (Ordinal.ToType.mk.symm_apply_apply (⟨a, hab⟩ : Set.Iio b))
        exact hi ▸ Set.subset_iUnion (fun i : b.ToType ↦ closureStages rules seed i g) i

omit [Fact χ.IsRegular] in
private theorem stages_small (rules : R → ClosureRule B) (seed : Carrier B)
    {ν : Cardinal} (hν : ℵ₀ ≤ ν) (hχ : χ ≤ ν) (hR : #R ≤ ν)
    (hin : ∀ r, #(rules r).input.Var < χ) (hout : ∀ r, #(rules r).output.Var < χ)
    (hseed : ∀ g, #(seed g) ≤ 2 ^ ν) (o : Ordinal.{0}) (ho : o ≤ χ.ord) :
    ∀ g, #(closureStages rules seed o g) ≤ 2 ^ ν := by
  induction o using Ordinal.limitRecOn with
  | zero => simpa only [closureStages_zero] using hseed
  | add_one o ih =>
      rw [closureStages_succ]
      have hle : o ≤ o + 1 := by simpa [← Order.succ_eq_add_one] using Order.le_succ o
      exact card_closureStep rules hν hR (fun r ↦ (hin r).le.trans hχ)
        (fun r ↦ (hout r).le.trans hχ)
        (ih (hle.trans ho))
  | limit o hl ih =>
      intro g
      rw [closureStages_limit rules seed hl]
      refine card_union_le (hν.trans (Cardinal.cantor ν).le) ?_ _ fun i ↦
        ih i (Ordinal.ToType.toOrd i).2 ((Ordinal.ToType.toOrd i).2.le.trans ho) g
      rw [Cardinal.mk_toType]
      exact (Ordinal.card_le_card ho).trans (by simpa using hχ.trans (Cardinal.cantor ν).le)

private theorem closureStages_closed (rules : R → ClosureRule B) (seed : Carrier B)
    (hin : ∀ r, #(rules r).input.Var < χ) (r : R) :
    ClosedUnder (closureStages rules seed χ.ord) (rules r) := by
  classical
  intro a ha w
  let stage (o : Ordinal.{0}) := closureStages rules seed o
  have hlim := Cardinal.isSuccLimit_ord (Fact.out : χ.IsRegular).aleph0_le
  have hmem (g : Sig.SortIdx) (x : B.carrier g) :
      x ∈ stage χ.ord g ↔ ∃ i : χ.ord.ToType, x ∈ stage i g := by
    unfold stage
    rw [closureStages_limit rules seed hlim, Set.mem_iUnion]
  -- Regularity bounds the stages of all inputs by a single stage below `χ.ord`.
  choose i hi using fun x ↦ (hmem _ _).mp (a x).2
  let o : Ordinal.{0} := ⨆ x, (i x : Ordinal.{0})
  have ho : o < χ.ord := Ordinal.iSup_lt_of_lt_cof
    ((Fact.out : χ.IsRegular).cof_ord.symm ▸ hin r)
    (fun x ↦ (Ordinal.ToType.toOrd (i x)).2)
  have hio (x : (rules r).input.Var) : (i x : Ordinal.{0}) ≤ o :=
    le_ciSup (⟨χ.ord, Set.forall_mem_range.mpr
      (fun y ↦ (Ordinal.ToType.toOrd (i y)).2.le)⟩) x
  let a' : Subtuple (stage o) (rules r).input := fun x ↦
    ⟨(a x).1, stages_mono rules seed _ (hio x) (hi x)⟩
  have hnext : o + 1 < χ.ord := by
    rw [← Order.succ_eq_add_one]
    exact hlim.succ_lt ho
  let next : χ.ord.ToType := Ordinal.ToType.mk ⟨o + 1, hnext⟩
  have hnext_eq : (next : Ordinal.{0}) = o + 1 := congrArg Subtype.val
    (Ordinal.ToType.mk.symm_apply_apply (⟨o + 1, hnext⟩ : Set.Iio χ.ord))
  let g : Sig.SortIdx := (rules r).output.sortOf w
  let value : B.carrier g := (rules r).value (fun x ↦ (a x).1) ha w
  have hvalue : value ∈ closureStep rules (stage o) g :=
    Or.inr ⟨⟨r, ⟨a', ha⟩, w⟩, rfl⟩
  have hvalue' : value ∈ stage (o + 1) g :=
    (congrArg (fun M : Carrier B ↦ value ∈ M g) (closureStages_succ rules seed o)).mpr hvalue
  exact (hmem g value).mpr ⟨next, hnext_eq.symm ▸ hvalue'⟩

private abbrev FragmentIdx {ι : Type} {Γ : ι → SortedCtx Sig}
    (T : ∀ i, InfFormula Sig χ (Γ i)) :=
  Σ i, SubIdx (T i)

private def closureBase {ι : Type} {Γ : ι → SortedCtx Sig}
    (T : ∀ i, InfFormula Sig χ (Γ i)) (seedSize : Cardinal) :=
  max χ (max seedSize (max #Sig.SortIdx (max #Sig.Rel #(Sig.Op ⊕ FragmentIdx T))))

/-- Downward Löwenheim–Skolem for a small fragment of infinitary formulas.
The closure includes the operation rules and the witness rules for every subformula. -/
private theorem elementarySubstructure {ι : Type} {Γ : ι → SortedCtx Sig}
    (T : ∀ i, InfFormula Sig χ (Γ i)) (hΓ : ∀ i, #(Γ i).Var < χ) (hχ₀ : ℵ₀ ≤ χ)
    (hOp : ∀ f : Sig.Op, #(Sig.opArity f) < χ) (seed : Carrier B) {seedSize : Cardinal}
    (hseed : ∀ s, #(seed s) ≤ seedSize) :
    ∃ (M : Carrier B) (hc : ∀ f, ClosedUnder M (opRule B f)),
      (∀ s, seed s ⊆ M s) ∧
      #(Σ s, M s) ≤ 2 ^ closureBase T seedSize ∧
      ∀ i (a : Subtuple M (Γ i)),
        (T i).Realize (A := inducedSub M hc) a ↔ (T i).Realize (A := B) (fun x ↦ (a x).1) := by
  let ν := closureBase T seedSize
  have hχ : χ ≤ ν := le_max_left _ _
  have hν := hχ₀.trans hχ
  have hR : #(Sig.Op ⊕ FragmentIdx T) ≤ ν := by simp [ν, closureBase, le_max_iff]
  have hsort : #Sig.SortIdx ≤ ν := by simp [ν, closureBase, le_max_iff]
  have hSize : seedSize ≤ ν := by simp [ν, closureBase, le_max_iff]
  let rules : Sig.Op ⊕ FragmentIdx T → ClosureRule B :=
    Sum.elim (opRule B) (fun r ↦ skolemRule B (subformula (T r.1) r.2).2)
  have hin (r : Sig.Op ⊕ FragmentIdx T) : #(rules r).input.Var < χ := by
    cases r with
    | inl f => exact hOp f
    | inr r =>
      change #(skolemRule B (subformula (T r.1) r.2).2).input.Var < χ
      rw [skolemRule_input]
      exact subformula_small (T r.1) (hΓ r.1) r.2
  have hout (r : Sig.Op ⊕ FragmentIdx T) : #(rules r).output.Var < χ := by
    cases r with
    | inl f =>
      change #PUnit.{1} < χ
      simpa using Cardinal.one_lt_aleph0.trans_le (Fact.out : χ.IsRegular).aleph0_le
    | inr r => exact skolemRule_output_small _ _
  let M := closureStages rules seed χ.ord
  have hM (r) : ClosedUnder M (rules r) := closureStages_closed rules seed hin r
  let hc (f : Sig.Op) : ClosedUnder M (opRule B f) := hM (.inl f)
  refine ⟨M, hc, fun s ↦ ?_, ?_, fun i a ↦ ?_⟩
  · change seed s ⊆ closureStages rules seed χ.ord s
    simpa only [closureStages_zero] using stages_mono rules seed s (a := 0) (b := χ.ord) bot_le
  · exact card_sigma_le (hν.trans (Cardinal.cantor ν).le)
      (hsort.trans (Cardinal.cantor ν).le)
      (stages_small rules seed hν hχ hR hin hout
        (fun s ↦ (hseed s).trans (hSize.trans (Cardinal.cantor ν).le)) _ le_rfl)
  · exact realize_induced hc (T i) (fun k ↦ hM (.inr ⟨i, k⟩)) a

/-- Structures whose carriers are subsets of a fixed small type form a small type. -/
private structure StructureCode (Sig : MultiSignature.{0}) (U : Type) where
  carrier : Sig.SortIdx → Set U
  op : ∀ f : Sig.Op, (∀ i : Sig.opArity f, carrier (Sig.opArgSort f i)) → carrier (Sig.opResSort f)
  rel : ∀ r : Sig.Rel, (∀ i : Sig.relArity r, carrier (Sig.relArgSort r i)) → Prop

private abbrev StructureCode.decode {U : Type} (C : StructureCode Sig U) : MultiStruc Sig :=
  ⟨fun s ↦ C.carrier s, C.op, C.rel⟩

omit [Fact χ.IsRegular] in
private theorem realize_equiv (A B : MultiStruc Sig)
    (e : ∀ s, A.carrier s ≃ B.carrier s)
    (ho : ∀ f a, B.interpOp f (fun i ↦ e (Sig.opArgSort f i) (a i)) =
      e (Sig.opResSort f) (A.interpOp f a))
    (he : ∀ r a, B.interpRel r (fun i ↦ e (Sig.relArgSort r i) (a i)) ↔ A.interpRel r a)
    {Γ : SortedCtx Sig} (φ : InfFormula Sig χ Γ) (a : Assignment Γ A) :
    φ.Realize (A := B) (fun v ↦ e (Γ.sortOf v) (a v)) ↔ φ.Realize (A := A) a := by
  have eval {Δ : SortedCtx Sig} (b : Assignment Δ A) {s} (t : MultiTerm Sig Δ s) :
      t.eval (A := B) (fun v ↦ e (Δ.sortOf v) (b v)) = e s (t.eval b) := by
    induction t with
    | var => rfl
    | app f args ih =>
      exact (congrArg (B.interpOp f) (funext ih)).trans (ho f _)
  induction φ with
  | eq t u =>
      simp only [InfFormula.Realize, eval, Equiv.apply_eq_iff_eq]
  | rel r args =>
      simpa only [InfFormula.Realize, eval] using he r (fun i ↦ (args i).eval a)
  | not φ ih => exact (ih a).not
  | or _ φ ih => exact exists_congr fun i ↦ ih i a
  | @exists' Γ W hW ws ψ ih =>
      simp only [realize_exists]
      have body (b : ∀ w, A.carrier (ws w)) :
          ψ.Realize (appendTuple (B := B) (fun v ↦ e (Γ.sortOf v) (a v))
            (fun w ↦ e (ws w) (b w))) ↔ ψ.Realize (appendTuple (B := A) a b) := by
        have eq : appendTuple (B := B) (fun v ↦ e (Γ.sortOf v) (a v))
            (fun w ↦ e (ws w) (b w)) =
            (fun v ↦ e ((Γ.extend W ws).sortOf v) (appendTuple (B := A) a b v)) := by
          funext v
          cases v <;> rfl
        rw [eq]
        exact ih (appendTuple (B := A) a b)
      constructor
      · rintro ⟨b, hb⟩
        refine ⟨fun w ↦ (e (ws w)).symm (b w), (body _).mp ?_⟩
        have eq : (fun w ↦ e (ws w) ((e (ws w)).symm (b w))) = b :=
          funext fun w ↦ Equiv.apply_symm_apply _ _
        rw [eq]
        exact hb
      · rintro ⟨b, hb⟩
        exact ⟨_, (body b).mpr hb⟩

omit [Fact χ.IsRegular] in
private theorem exists_structureCode_iso {U : Type} (A : MultiStruc Sig)
    (hA : ∀ s, #(A.carrier s) ≤ #U) :
    ∃ C : StructureCode Sig U, ∃ _ : C.decode ≅ A,
      ∀ φ : InfSentence Sig χ, InfSentence.Models C.decode φ ↔ InfSentence.Models A φ := by
  let emb (s : Sig.SortIdx) := ((Cardinal.le_def _ _).mp (hA s)).some
  let e (s : Sig.SortIdx) := Equiv.ofInjective (emb s) (emb s).injective
  let C : StructureCode Sig U :=
    ⟨fun s ↦ Set.range (emb s),
      fun f a ↦ e _ (A.interpOp f (fun i ↦ (e _).symm (a i))),
      fun r a ↦ A.interpRel r (fun i ↦ (e _).symm (a i))⟩
  have ho (f : Sig.Op) (a : ∀ i, A.carrier (Sig.opArgSort f i)) :
      C.decode.interpOp f (fun i ↦ e _ (a i)) = e _ (A.interpOp f a) := by
    change e _ (A.interpOp f (fun i ↦ (e _).symm (e _ (a i)))) = _
    simp
  have he (r : Sig.Rel) (a : ∀ i, A.carrier (Sig.relArgSort r i)) :
      C.decode.interpRel r (fun i ↦ e _ (a i)) ↔ A.interpRel r a := by
    change A.interpRel r (fun i ↦ (e _).symm (e _ (a i))) ↔ _
    simp
  let toCode : MultiHom A C.decode :=
    ⟨fun s ↦ e s, fun f a ↦ (ho f a).symm, fun r a ↦ (he r a).mpr⟩
  let fromCode : MultiHom C.decode A :=
    ⟨fun s ↦ (e s).symm, by
        intro f a
        change (e _).symm (e _ (A.interpOp f (fun i ↦ (e _).symm (a i)))) = _
        simp,
      fun _ _ h ↦ h⟩
  refine ⟨C, ⟨fromCode, toCode, ?_, ?_⟩, fun φ ↦ ?_⟩
  · apply MultiHom.ext
    funext s x
    exact (e s).apply_symm_apply x
  · apply MultiHom.ext
    funext s x
    exact (e s).symm_apply_apply x
  have h := realize_equiv A C.decode e ho he φ (fun v ↦ PEmpty.elim v)
  have hEmpty : (fun v : (SortedCtx.empty Sig).Var ↦
      e ((SortedCtx.empty Sig).sortOf v) (PEmpty.elim v)) =
      (fun v ↦ PEmpty.elim v) := funext fun v ↦ PEmpty.elim v
  exact (Iff.of_eq (congrArg (φ.Realize (A := C.decode)) hEmpty)).symm.trans h

private theorem range_card_le {X Y : Type} (f : X → Y) : #(Set.range f) ≤ #X :=
  Cardinal.mk_range_le

end ElementarySubstructures

-- The arity of a relation does not enter the witness closure. Its interpretation
-- is restricted to the smaller carriers.
set_option linter.unusedVariables false in
theorem problem03_strong_quotients_mod
    (χ : Cardinal.{0}) [Fact χ.IsRegular] (hχ : ℵ₀ ≤ χ)
    (Sig : MultiSignature.{0})
    (hOp : ∀ f : Sig.Op, Cardinal.mk (Sig.opArity f) < χ)
    (hRel : ∀ r : Sig.Rel, Cardinal.mk (Sig.relArity r) < χ)
    (T : Set (InfSentence Sig χ))
    (ModT : ObjectProperty (MultiStruc Sig))
    (hModT : ∀ M : MultiStruc Sig, ModT M ↔ ∀ φ ∈ T, φ.Models M)
    (A : ModT.FullSubcategory) :
    ∃ (ι : Type 0) (B : ι → ModT.FullSubcategory) (q : ∀ i, A ⟶ B i),
      (∀ i, StrongEpi (q i)) ∧
      ∀ {Y : ModT.FullSubcategory} (e : A ⟶ Y), StrongEpi e →
        ∃ (i : ι) (iso : B i ≅ Y), q i ≫ iso.hom = e := by
  classical
  let codes := Set.range (fun φ : T ↦ sentenceCode φ.1)
  let sentences (c : codes) : InfSentence Sig χ := c.1.decode
  let size := #(Σ s, A.obj.carrier s)
  let μ : Cardinal := 2 ^ closureBase sentences size
  have small (Y : ModT.FullSubcategory) (e : A ⟶ Y) [StrongEpi e] :
      ∀ s, #(Y.obj.carrier s) ≤ μ := by
    let seed (s : Sig.SortIdx) := Set.range (e.hom.toFun s)
    have hs : ∀ s, #(seed s) ≤ size := fun s ↦
      (range_card_le _).trans (Cardinal.mk_le_of_injective
        (f := Sigma.mk s) (fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2))
    obtain ⟨M, hc, hseed, hsize, hrealize⟩ :=
      elementarySubstructure sentences (fun _ ↦ empty_small) hχ hOp seed hs
    have hmodels (c : codes) :
        InfSentence.Models (inducedSub M hc) (sentences c) ↔ InfSentence.Models Y.obj (sentences c) := by
      have h := hrealize c (fun x ↦ PEmpty.elim x)
      have heq : (fun x : (SortedCtx.empty Sig).Var ↦
          ((PEmpty.elim x : M ((SortedCtx.empty Sig).sortOf x))).1) =
          (fun x ↦ PEmpty.elim x) := funext fun x ↦ PEmpty.elim x
      exact h.trans (Iff.of_eq (congrArg ((sentences c).Realize (A := Y.obj)) heq))
    let N : ModT.FullSubcategory := ⟨inducedSub M hc, (hModT _).mpr (fun φ hφ ↦ by
      let c : codes := ⟨sentenceCode φ, ⟨⟨φ, hφ⟩, rfl⟩⟩
      exact (sentenceCode_models _ φ).mp
        ((hmodels c).mpr ((sentenceCode_models _ φ).mpr ((hModT _).mp Y.property φ hφ))))⟩
    let m : N ⟶ Y := ObjectProperty.homMk (inducedInclusion hc)
    have hm : Mono m := ⟨fun {Z} f g h ↦ by
      apply InducedCategory.hom_ext
      apply MultiHom.ext
      funext s x
      exact Subtype.ext (congrFun (congrFun (congrArg
        (fun k : Z ⟶ Y ↦ k.hom.toFun) h) s) x)⟩
    let f : A ⟶ N := ObjectProperty.homMk (show MultiHom A.obj N.obj from
      ⟨fun s x ↦ ⟨e.hom.toFun s x, hseed s ⟨x, rfl⟩⟩,
       fun op a ↦ Subtype.ext (e.hom.map_op op a),
       fun r a ↦ e.hom.map_rel r a⟩)
    have hfac : f ≫ m = e := rfl
    have hep : StrongEpi (f ≫ m) := hfac.symm ▸ ‹StrongEpi e›
    have hsm : StrongEpi m := strongEpi_of_strongEpi f m
    have hi : IsIso m := isIso_of_mono_of_strongEpi m
    intro s
    have hsurj : Function.Surjective (fun x : M s ↦ x.val) := fun x ↦
      ⟨(inv m).hom.toFun s x, congrFun (congrFun (congrArg
        (fun k : Y ⟶ Y ↦ k.hom.toFun) (IsIso.inv_hom_id m)) s) x⟩
    exact (Cardinal.mk_le_of_surjective hsurj).trans
      ((Cardinal.mk_le_of_injective (f := Sigma.mk s) (fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2)).trans hsize)
  let Models := {C : StructureCode Sig μ.out // ModT C.decode}
  let B (C : Models) : ModT.FullSubcategory := ⟨C.1.decode, C.2⟩
  let I := Σ C : Models, {q : A ⟶ B C // StrongEpi q}
  refine ⟨I, fun i ↦ B i.1, fun i ↦ i.2.1, fun i ↦ i.2.2, ?_⟩
  intro Y e he
  obtain ⟨C, iso, hC⟩ := exists_structureCode_iso (χ := χ) (U := μ.out) Y.obj
    (fun s ↦ by simpa only [Cardinal.mk_out] using small Y e s)
  let c : Models := ⟨C, (hModT _).mpr fun φ hφ ↦ (hC φ).mpr ((hModT _).mp Y.property φ hφ)⟩
  let i : B c ≅ Y := (ModT.fullyFaithfulι).preimageIso iso
  let f := e ≫ i.inv
  have hf : StrongEpi f := by dsimp [f]; infer_instance
  exact ⟨⟨c, f, hf⟩, i, by change (e ≫ i.inv) ≫ i.hom = e; simp⟩

section Criterion

set_option backward.isDefEq.respectTransparency false

variable {K : Type 1} [Category.{0, 1} K]

private def HasQuotientReps (A : K) : Prop :=
  ∃ (ι : Type) (B : ι → K) (q : ∀ i, A ⟶ B i),
    (∀ i, StrongEpi (q i)) ∧
    ∀ {Y : K} (e : A ⟶ Y), StrongEpi e →
      ∃ (i : ι) (iso : B i ≅ Y), q i ≫ iso.hom = e

private structure QuotientReps (A : K) where
  index : Type
  obj : index → K
  hom : ∀ i, A ⟶ obj i
  strongEpi (i) : StrongEpi (hom i)
  represents {Y : K} (e : A ⟶ Y) (he : StrongEpi e) :
    ∃ (i : index) (iso : obj i ≅ Y), hom i ≫ iso.hom = e

private def HasQuotientReps.choose {A : K} (h : HasQuotientReps A) : QuotientReps A :=
  Classical.choice (by
    obtain ⟨ι, B, q, hq, hrep⟩ := h
    exact ⟨⟨ι, B, q, hq, @hrep⟩⟩)

private theorem QuotientReps.exists_fac {A Y : K} (Q : QuotientReps A)
    (e : A ⟶ Y) [StrongEpi e] : ∃ (i : Q.index) (f : Q.obj i ⟶ Y), Q.hom i ≫ f = e := by
  obtain ⟨i, iso, h⟩ := Q.represents e inferInstance
  exact ⟨i, iso.hom, h⟩

private theorem widePushout_head_strongEpi [HasColimits K] {A : K} {ι : Type}
    [Nonempty ι] {B : ι → K} (q : ∀ i, A ⟶ B i) (hq : ∀ i, StrongEpi (q i)) :
    StrongEpi (WidePushout.head q) := by
  classical
  have : ∀ i, StrongEpi (q i) := hq
  have ep : Epi (WidePushout.head q) := ⟨fun {X} f g h ↦ by
    apply colimit.hom_ext
    intro i
    cases i with
    | none => exact h
    | some i =>
      apply (cancel_epi (q i)).mp
      simpa only [WidePushout.arrow_ι_assoc] using h⟩
  apply StrongEpi.mk'
  intro X Y m hm u v sq
  have hs (i : ι) : CommSq u (q i) m (WidePushout.ι q i ≫ v) := ⟨by simpa using sq.w⟩
  let d (i : ι) := (hs i).lift
  have hd (i : ι) : q i ≫ d i = u := (hs i).fac_left
  refine CommSq.HasLift.mk' ⟨WidePushout.desc u d hd, ?_, ?_⟩
  · exact WidePushout.head_desc q _ _ _
  · apply colimit.hom_ext
    intro i
    cases i with
    | none =>
      change WidePushout.head q ≫ WidePushout.desc u d hd ≫ m = _
      rw [WidePushout.head_desc_assoc]
      exact sq.w
    | some i =>
      change WidePushout.ι q i ≫ WidePushout.desc u d hd ≫ m = _
      rw [← Category.assoc, WidePushout.ι_desc]
      exact (hs i).fac_right

/-- The wide pushout of all strong quotients through which a map factors is its image. -/
private theorem strongFactorisations_of_quotients [HasColimits K]
    (hQ : ∀ A : K, HasQuotientReps A) : HasStrongEpiMonoFactorisations K := by
  classical
  apply HasStrongEpiMonoFactorisations.mk
  intro A B f
  let Q := (hQ A).choose
  let I := {i : Q.index // ∃ g : Q.obj i ⟶ B, Q.hom i ≫ g = f}
  let q (i : I) := Q.hom i.1
  have : Nonempty I := by
    obtain ⟨i, g, hg⟩ := Q.exists_fac (𝟙 A)
    exact ⟨⟨i, g ≫ f, by simp [← Category.assoc, hg]⟩⟩
  let e := WidePushout.head q
  let m := WidePushout.desc f (fun i : I ↦ i.2.choose) (fun i ↦ i.2.choose_spec)
  have he : StrongEpi e := widePushout_head_strongEpi q (fun i ↦ Q.strongEpi i.1)
  have fac : e ≫ m = f := WidePushout.head_desc q _ _ _
  have hm : Mono m := ⟨fun {X} u v huv ↦ by
    let a := coequalizer.π u v
    have ha : StrongEpi a := inferInstance
    let b := coequalizer.desc m huv
    have hb : a ≫ b = m := coequalizer.π_desc _ _
    obtain ⟨k, iso, hk⟩ := Q.represents (e ≫ a) inferInstance
    let l : I := ⟨k, iso.hom ≫ b, by rw [← Category.assoc, hk, Category.assoc, hb, fac]⟩
    have hl : a ≫ (iso.inv ≫ WidePushout.ι q l) = 𝟙 _ := by
      apply (cancel_epi e).mp
      rw [← Category.assoc, ← hk]
      change (q l ≫ iso.hom) ≫ iso.inv ≫ WidePushout.ι q l = e ≫ 𝟙 _
      simp [e]
    have huv' := congrArg (· ≫ (iso.inv ≫ WidePushout.ι q l)) (coequalizer.condition u v)
    simp only [Category.assoc] at huv'
    change u ≫ a ≫ _ = v ≫ a ≫ _ at huv'
    simpa only [hl, Category.comp_id] using huv'⟩
  exact { I := _, m := m, e := e, fac := fac }

private abbrev GeneratedAt (lam : Cardinal.{0}) [Fact lam.IsRegular] (g : K) : Prop :=
  ∀ (I : Type) [PartialOrder I] [IsCardinalFiltered I lam]
    (D : I ⥤ K), IsMonoDiagram D → PreservesColimit D (coyoneda.obj (op g))

variable {lam : Cardinal.{0}} [Fact lam.IsRegular] [HasColimits K]
variable {G : ObjectProperty K}

private theorem mono_colimit_comparison (hStrong : G.IsStrongGenerator)
    (hGen : ∀ g, G g → GeneratedAt lam g)
    {I : Type} [PartialOrder I] [IsCardinalFiltered I lam]
    {D : I ⥤ K} (c : Cocone D) (hm : ∀ i, Mono (c.ι.app i)) :
    Mono (colimit.desc D c) := by
  have hD : IsMonoDiagram D := fun {i j} f ↦ by
    have : Mono (D.map f ≫ c.ι.app j) := (c.w f).symm ▸ hm i
    exact mono_of_mono _ (c.ι.app j)
  have : IsFiltered I := isFiltered_of_isCardinalFiltered I lam
  rw [hStrong.isSeparating.mono_iff]
  intro g hg f₁ f₂ h
  have : PreservesColimit D (coyoneda.obj (op g)) := hGen g hg I D hD
  obtain ⟨i, u, v, rfl, rfl⟩ :=
    exists_hom₂_of_preservesColimit_coyoneda (colimit.isColimit D) f₁ f₂
  have huv : u = v := (cancel_mono (c.ι.app i)).mp (by simpa using h)
  rw [huv]

private theorem mono_colimit_ι (hStrong : G.IsStrongGenerator)
    (hGen : ∀ g, G g → GeneratedAt lam g)
    {I : Type} [PartialOrder I] [IsCardinalFiltered I lam]
    (D : I ⥤ K) (hD : IsMonoDiagram D) (i : I) :
    Mono (colimit.ι D i) := by
  have : IsFiltered I := isFiltered_of_isCardinalFiltered I lam
  rw [hStrong.isSeparating.mono_iff]
  intro g hg f₁ f₂ h
  have : PreservesColimit D (coyoneda.obj (op g)) := hGen g hg I D hD
  obtain ⟨j, u, hu⟩ :=
    exists_eq_of_preservesColimit_coyoneda_self (colimit.isColimit D) f₁ f₂ h
  have : Mono (D.map u) := hD u
  exact (cancel_mono (D.map u)).mp hu

private theorem generated_of_factorisation {I : Type} [PartialOrder I]
    [IsCardinalFiltered I lam] (D : I ⥤ K) (g : K)
    (hm : ∀ i, Mono (colimit.ι D i))
    (hf : ∀ (f : g ⟶ colimit D), ∃ (i : I) (u : g ⟶ D.obj i), u ≫ colimit.ι D i = f) :
    PreservesColimit D (coyoneda.obj (op g)) := by
  have : IsFiltered I := isFiltered_of_isCardinalFiltered I lam
  apply preservesColimit_of_preserves_colimit_cocone (colimit.isColimit D)
  apply Classical.choice
  rw [Types.isColimit_iff_coconeTypesIsColimit]
  refine ⟨?_, ?_⟩
  · intro x₁ x₂ hx
    obtain ⟨i₁, f₁, rfl⟩ := Functor.ιColimitType_jointly_surjective _ x₁
    obtain ⟨i₂, f₂, rfl⟩ := Functor.ιColimitType_jointly_surjective _ x₂
    let i := IsFiltered.max i₁ i₂
    let a : i₁ ⟶ i := IsFiltered.leftToMax _ _
    let b : i₂ ⟶ i := IsFiltered.rightToMax _ _
    apply Functor.ιColimitType_eq_of_map_eq_map _ _ _ a b
    change f₁ ≫ D.map a = f₂ ≫ D.map b
    apply (cancel_mono (colimit.ι D i)).mp
    change f₁ ≫ colimit.ι D i₁ = f₂ ≫ colimit.ι D i₂ at hx
    simpa using hx
  · intro f
    obtain ⟨i, u, rfl⟩ := hf f
    exact ⟨Functor.ιColimitType _ i u, rfl⟩

private theorem generated_coproduct (hStrong : G.IsStrongGenerator)
    (hGen : ∀ g, G g → GeneratedAt lam g)
    {α : Type} (hα : #α < lam) (g : α → K) (hg : ∀ a, G (g a)) :
    GeneratedAt lam (∐ g) := by
  intro I _ _ D hD
  apply generated_of_factorisation (lam := lam) D _ (mono_colimit_ι hStrong hGen D hD)
  intro f
  have factor (a : α) : ∃ (i : I) (u : g a ⟶ D.obj i), u ≫ colimit.ι D i = Sigma.ι g a ≫ f := by
    have : PreservesColimit D (coyoneda.obj (op (g a))) := hGen _ (hg a) I D hD
    exact exists_hom_of_preservesColimit_coyoneda (colimit.isColimit D) _
  choose i u hu using factor
  have hsmall : HasCardinalLT α lam := by rwa [hasCardinalLT_iff_cardinal_mk_lt]
  let j := IsCardinalFiltered.max i hsmall
  let maps (a : α) := u a ≫ D.map (IsCardinalFiltered.toMax i hsmall a)
  refine ⟨j, Sigma.desc maps, Sigma.hom_ext _ _ (fun a ↦ ?_)⟩
  rw [Sigma.ι_comp_desc_assoc]
  dsimp [maps, j]
  rw [Category.assoc, colimit.w]
  exact hu a

private theorem generated_quotient (hStrong : G.IsStrongGenerator)
    (hGen : ∀ g, G g → GeneratedAt lam g) {A B : K} (e : A ⟶ B) [StrongEpi e]
    (hA : GeneratedAt lam A) : GeneratedAt lam B := by
  intro I _ _ D hD
  have hι := mono_colimit_ι hStrong hGen D hD
  apply generated_of_factorisation (lam := lam) D _ hι
  intro f
  have : PreservesColimit D (coyoneda.obj (op A)) := hA I D hD
  obtain ⟨i, u, hu⟩ := exists_hom_of_preservesColimit_coyoneda (colimit.isColimit D) (e ≫ f)
  let sq : CommSq u e (colimit.ι D i) f := ⟨hu⟩
  exact ⟨i, sq.lift, sq.fac_right⟩

private abbrev CoproductCode (lam : Cardinal.{0}) (γ : Type) : Type :=
  Σ o : lam.ord.ToType, (o : Ordinal.{0}).ToType → γ

private abbrev coproductOfCode {γ : Type} (g : γ → K) (a : CoproductCode lam γ) : K :=
  ∐ (g ∘ a.2)

omit [Fact lam.IsRegular] in
private theorem code_card_lt (o : lam.ord.ToType) : #((o : Ordinal.{0}).ToType) < lam := by
  rw [Cardinal.mk_toType, ← Cardinal.lt_ord]
  exact (Ordinal.ToType.toOrd o).2

omit [Fact lam.IsRegular] in
private theorem repr_coproduct {γ α : Type} (g : γ → K) (f : α → γ)
    (hα : #α < lam) :
    ∃ a : CoproductCode lam γ, Nonempty (coproductOfCode g a ≅ ∐ (g ∘ f)) := by
  let o : Set.Iio lam.ord := ⟨(#α).ord, Cardinal.ord_strictMono hα⟩
  let j : lam.ord.ToType := Ordinal.ToType.mk o
  have hj : (j : Ordinal.{0}) = (#α).ord :=
    congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply o)
  have he : #((j : Ordinal.{0}).ToType) = #α := by simp [hj]
  let e : (j : Ordinal.{0}).ToType ≃ α :=
    Classical.choice (Cardinal.lift_mk_eq'.mp (by simpa using he))
  exact ⟨⟨j, f ∘ e⟩, ⟨Sigma.reindex e (g ∘ f)⟩⟩

private abbrev RawImageIndex {γ : Type} (g : γ → K) (X : K) : Type :=
  Σ a : CoproductCode lam γ, coproductOfCode g a ⟶ X

private def rawImage {γ : Type} (g : γ → K) [HasStrongEpiMonoFactorisations K]
    (X : K) (a : RawImageIndex (lam := lam) g X) : Subobject X :=
  imageSubobject a.2

private abbrev ImageIndex {γ : Type} (g : γ → K) [HasStrongEpiMonoFactorisations K] (X : K) : Type :=
  Shrink.{0} (Set.range (rawImage (lam := lam) g X))

private instance {γ : Type} (g : γ → K) [HasStrongEpiMonoFactorisations K] (X : K) :
    Small.{0} (Set.range (rawImage (lam := lam) g X)) :=
  small_of_surjective (Set.rangeFactorization_surjective (f := rawImage (lam := lam) g X))

private def imageAt {γ : Type} (g : γ → K) [HasStrongEpiMonoFactorisations K]
    (X : K) (i : ImageIndex (lam := lam) g X) : Subobject X :=
  ((equivShrink (Set.range (rawImage (lam := lam) g X))).symm i).1

private instance {γ : Type} (g : γ → K) [HasStrongEpiMonoFactorisations K] (X : K) :
    PartialOrder (ImageIndex (lam := lam) g X) :=
  PartialOrder.lift (imageAt g X) (Subtype.val_injective.comp (equivShrink _).symm.injective)

private def indexOfImage {γ : Type} (g : γ → K) [HasStrongEpiMonoFactorisations K]
    (X : K) (a : RawImageIndex (lam := lam) g X) : ImageIndex (lam := lam) g X :=
  equivShrink _ ⟨rawImage g X a, ⟨a, rfl⟩⟩

omit [Fact lam.IsRegular] in
private theorem imageAt_indexOfImage {γ : Type} (g : γ → K) [HasStrongEpiMonoFactorisations K]
    (X : K) (a : RawImageIndex (lam := lam) g X) :
    imageAt g X (indexOfImage g X a) = rawImage g X a :=
  congrArg Subtype.val ((equivShrink _).symm_apply_apply _)

omit [Fact lam.IsRegular] in
private theorem imageAt_exists {γ : Type} (g : γ → K) [HasStrongEpiMonoFactorisations K]
    (X : K) (i : ImageIndex (lam := lam) g X) :
    ∃ (a : RawImageIndex (lam := lam) g X), rawImage g X a = imageAt g X i :=
  ((equivShrink (Set.range (rawImage (lam := lam) g X))).symm i).2

private theorem imageIndex_filtered {γ : Type} (g : γ → K) [HasStrongEpiMonoFactorisations K]
    (X : K) : IsCardinalFiltered (ImageIndex (lam := lam) g X) lam := by
  apply isCardinalFiltered_preorder
  intro α i hα
  choose a ha using fun j ↦ imageAt_exists g X (i j)
  let dom (j : α) := ((a j).1.1 : Ordinal.{0}).ToType
  let family (x : Σ j, dom j) := (a x.1).1.2 x.2
  have hdom : #(Σ j, dom j) < lam := by
    rw [Cardinal.mk_sigma]
    refine Cardinal.sum_lt_of_isRegular (Fact.out : lam.IsRegular) hα fun j ↦ ?_
    exact code_card_lt (a j).1.1
  obtain ⟨b, ⟨iso⟩⟩ := repr_coproduct g family hdom
  let incl (j : α) : coproductOfCode g (a j).1 ⟶ ∐ (g ∘ family) :=
    Sigma.desc (fun k : dom j ↦ Sigma.ι (g ∘ family) ⟨j, k⟩)
  let f : (∐ (g ∘ family)) ⟶ X :=
    Sigma.desc (fun x : Σ j, dom j ↦ Sigma.ι (g ∘ (a x.1).1.2) x.2 ≫ (a x.1).2)
  have hfac (j : α) : incl j ≫ f = (a j).2 := by
    apply Sigma.hom_ext
    intro k
    simp [incl, f]
  let p : RawImageIndex (lam := lam) g X := ⟨b, iso.hom ≫ f⟩
  refine ⟨indexOfImage g X p, fun j ↦ ?_⟩
  change imageAt g X (i j) ≤ imageAt g X (indexOfImage g X p)
  rw [← ha, imageAt_indexOfImage]
  change imageSubobject (a j).2 ≤ imageSubobject p.2
  refine imageSubobject_le _ ((incl j ≫ iso.inv) ≫ factorThruImageSubobject p.2) ?_
  rw [Category.assoc, imageSubobject_arrow_comp]
  change (incl j ≫ iso.inv) ≫ iso.hom ≫ f = _
  simp [hfac]

private def imageDiagram {γ : Type} (g : γ → K) [HasStrongEpiMonoFactorisations K] (X : K) :
    ImageIndex (lam := lam) g X ⥤ K where
  obj i := (imageAt g X i : K)
  map {i j} f := by
    have h : i ≤ j := leOfHom f
    exact Subobject.ofLE _ _ h
  map_id _ := by simp
  map_comp _ _ := (Subobject.ofLE_comp_ofLE _ _ _ _ _).symm

private def imageCocone {γ : Type} (g : γ → K) [HasStrongEpiMonoFactorisations K] (X : K) :
    Cocone (imageDiagram (lam := lam) g X) where
  pt := X
  ι.app i := (imageAt g X i).arrow
  ι.naturality i j f := by
    change Subobject.ofLE _ _ _ ≫ (imageAt g X j).arrow = (imageAt g X i).arrow ≫ 𝟙 X
    rw [Category.comp_id, Subobject.ofLE_arrow]

private def imageIsColimit {γ : Type} (g : γ → K)
    (hg : ∀ X, G X → ∃ a, Nonempty (g a ≅ X))
    (hStrong : G.IsStrongGenerator) (hGen : ∀ g, G g → GeneratedAt lam g)
    [HasStrongEpiMonoFactorisations K] (X : K) :
    IsColimit (imageCocone (lam := lam) g X) := by
  have := imageIndex_filtered (lam := lam) g X
  let c := imageCocone (lam := lam) g X
  have : Mono (colimit.desc _ c) := mono_colimit_comparison hStrong hGen c (fun i ↦ by
    change Mono (imageAt g X i).arrow
    infer_instance)
  have : IsIso (colimit.desc _ c) := hStrong.isIso_of_mono _ (fun A hA f ↦ by
    change A ⟶ X at f
    obtain ⟨a, ⟨iso⟩⟩ := hg A hA
    have hunit : #PUnit.{1} < lam := by
      simpa using Cardinal.one_lt_aleph0.trans_le (Fact.out : lam.IsRegular).aleph0_le
    obtain ⟨b, ⟨w⟩⟩ := repr_coproduct g (fun _ : PUnit ↦ a) hunit
    let u : RawImageIndex (lam := lam) g X :=
      ⟨b, w.hom ≫ Sigma.desc (fun _ : PUnit ↦ iso.hom ≫ f)⟩
    let i := indexOfImage g X u
    have hi : imageAt g X i = imageSubobject u.2 := imageAt_indexOfImage g X u
    have hf : (imageAt g X i).Factors f := by
      rw [hi]
      let t : A ⟶ (imageSubobject u.2 : K) :=
        iso.inv ≫ Sigma.ι (g ∘ fun _ : PUnit ↦ a) PUnit.unit ≫ w.inv ≫
          factorThruImageSubobject u.2
      have ht : t ≫ (imageSubobject u.2).arrow = f := by
        dsimp only [t]
        rw [Category.assoc, Category.assoc, Category.assoc, imageSubobject_arrow_comp]
        simp [u]
      exact Eq.mp (congrArg (imageSubobject u.2).Factors ht) (Subobject.factors_comp_arrow t)
    exact ⟨(imageAt g X i).factorThru f hf ≫ colimit.ι (imageDiagram g X) i, by
      dsimp only
      rw [Category.assoc, colimit.ι_desc]
      exact Subobject.factorThru_arrow _ _ _⟩)
  exact IsColimit.ofIsoColimit (colimit.isColimit _) (Cocone.ext (asIso (colimit.desc _ c)))

omit [HasColimits K] in
private theorem hasQuotientReps_of_objects {A : K} {ι : Type} (B : ι → K)
    (h : ∀ {Y : K} (e : A ⟶ Y), StrongEpi e → ∃ i, Nonempty (B i ≅ Y)) :
    HasQuotientReps A := by
  let I := Σ i : ι, {q : A ⟶ B i // StrongEpi q}
  refine ⟨I, fun i ↦ B i.1, fun i ↦ i.2.1, fun i ↦ i.2.2, ?_⟩
  intro Y e he
  obtain ⟨i, ⟨iso⟩⟩ := h e he
  refine ⟨⟨i, e ≫ iso.inv, inferInstance⟩, iso, by simp⟩

private abbrev QuotientIndex {γ : Type} (g : γ → K)
    (Q : ∀ a : CoproductCode lam γ, QuotientReps (coproductOfCode g a)) : Type :=
  Σ a : CoproductCode lam γ, (Q a).index

private abbrev quotientObject {γ : Type} (g : γ → K)
    (Q : ∀ a : CoproductCode lam γ, QuotientReps (coproductOfCode g a))
    (i : QuotientIndex g Q) : K :=
  (Q i.1).obj i.2

omit [HasColimits K] in
private theorem strongEpi_factorThruImageSubobject [HasStrongEpiMonoFactorisations K]
    {A B : K} (f : A ⟶ B) : StrongEpi (factorThruImageSubobject f) := by
  unfold factorThruImageSubobject
  infer_instance

omit [Fact lam.IsRegular] in
private theorem image_mono_diagram {γ : Type} (g : γ → K) [HasStrongEpiMonoFactorisations K]
    (X : K) : IsMonoDiagram (imageDiagram (lam := lam) g X) := by
  intro i j f
  have eq := (imageCocone (lam := lam) g X).w f
  have : Mono ((imageDiagram g X).map f ≫ (imageAt g X j).arrow) := eq.symm ▸
    (inferInstance : Mono (imageAt g X i).arrow)
  exact mono_of_mono _ (imageAt g X j).arrow

omit [Fact lam.IsRegular] in
private theorem image_quotient {γ : Type} (g : γ → K) [HasStrongEpiMonoFactorisations K]
    (X : K) (i : ImageIndex (lam := lam) g X) :
    ∃ (a : CoproductCode lam γ) (q : coproductOfCode g a ⟶ (imageDiagram g X).obj i),
      StrongEpi q := by
  obtain ⟨b, hb⟩ := imageAt_exists g X i
  refine ⟨b.1, ?_⟩
  change ∃ q : coproductOfCode g b.1 ⟶ (imageAt g X i : K), StrongEpi q
  rw [← hb]
  exact ⟨factorThruImageSubobject b.2, strongEpi_factorThruImageSubobject b.2⟩

/-- A strong quotient is a colimit of bounded image objects over the fixed image index. -/
private theorem all_quotients_of_coproduct_quotients {γ : Type} (g : γ → K)
    (hg : ∀ X, G X → ∃ a, Nonempty (g a ≅ X))
    (hStrong : G.IsStrongGenerator) (hGen : ∀ g, G g → GeneratedAt lam g)
    [HasStrongEpiMonoFactorisations K]
    (Q : ∀ a : CoproductCode lam γ, QuotientReps (coproductOfCode g a)) (X : K) :
    HasQuotientReps X := by
  classical
  let I := ImageIndex (lam := lam) g X
  have : IsCardinalFiltered I lam := imageIndex_filtered g X
  let F := inducedFunctor (quotientObject g Q)
  apply hasQuotientReps_of_objects (fun D : I ⥤ InducedCategory K (quotientObject g Q) ↦
    colimit (D ⋙ F))
  intro Y e he
  let c := imageCocone (lam := lam) g X
  let hc := imageIsColimit g hg hStrong hGen X
  let f (i : I) := c.ι.app i ≫ e
  let a (i : I) : (imageDiagram g X).obj i ⟶ (imageSubobject (f i) : K) :=
    factorThruImageSubobject (f i)
  let m (i : I) := (imageSubobject (f i)).arrow
  have hm (i : I) : Mono (m i) := inferInstance
  have hf (i : I) : a i ≫ m i = f i := imageSubobject_arrow_comp _
  have le (i j : I) (u : i ⟶ j) : imageSubobject (f i) ≤ imageSubobject (f j) :=
    imageSubobject_le _ ((imageDiagram g X).map u ≫ a j) (by
      rw [Category.assoc, hf]
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ e) (c.w u)))
  let J : I ⥤ K :=
    { obj := fun i ↦ (imageSubobject (f i) : K)
      map := fun {i j} u ↦ Subobject.ofLE _ _ (le i j u)
      map_id := by simp
      map_comp := by simp }
  let d : Cocone J :=
    { pt := Y
      ι.app := m
      ι.naturality := by
        intro i j u
        change Subobject.ofLE _ _ (le i j u) ≫ m j = m i ≫ 𝟙 Y
        simp [m] }
  let lift : Cocone (imageDiagram g X) :=
    { pt := colimit J
      ι.app i := a i ≫ colimit.ι J i
      ι.naturality := by
        intro i j u
        change _ ≫ a j ≫ colimit.ι J j = (a i ≫ colimit.ι J i) ≫ 𝟙 _
        rw [Category.comp_id, ← colimit.w J u, ← Category.assoc, ← Category.assoc]
        have h : (imageDiagram g X).map u ≫ a j = a i ≫ J.map u := by
          apply (cancel_mono (m j)).mp
          simp only [Category.assoc, hf]
          change _ ≫ f j = a i ≫ Subobject.ofLE _ _ (le i j u) ≫ m j
          rw [Subobject.ofLE_arrow, hf]
          exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ e) (c.w u))
        rw [h] }
  have mono : Mono (colimit.desc J d) := mono_colimit_comparison hStrong hGen d hm
  have fac : hc.desc lift ≫ colimit.desc J d = e := by
    apply hc.hom_ext
    intro i
    rw [IsColimit.fac_assoc]
    change (a i ≫ colimit.ι J i) ≫ colimit.desc J d = f i
    rw [Category.assoc, colimit.ι_desc]
    exact hf i
  have strong : StrongEpi (hc.desc lift ≫ colimit.desc J d) := fac.symm ▸ he
  have : StrongEpi (colimit.desc J d) := strongEpi_of_strongEpi (hc.desc lift) _
  have : IsIso (colimit.desc J d) := isIso_of_mono_of_strongEpi _
  have hj (i : I) : ∃ k : QuotientIndex g Q, Nonempty (quotientObject g Q k ≅ J.obj i) := by
    obtain ⟨b, p, hp⟩ := image_quotient g X i
    have hq : StrongEpi (a i) := strongEpi_factorThruImageSubobject _
    obtain ⟨k, iso, _⟩ := (Q b).represents (p ≫ a i) inferInstance
    exact ⟨⟨b, k⟩, ⟨iso⟩⟩
  choose k hk using hj
  let w (i : I) := (hk i).some
  let T : I ⥤ InducedCategory K (quotientObject g Q) :=
    { obj := k
      map := fun {i j} u ↦ InducedCategory.homMk ((w i).hom ≫ J.map u ≫ (w j).inv)
      map_id := by intro i; apply InducedCategory.hom_ext; simp
      map_comp := by intro i j l u v; apply InducedCategory.hom_ext; simp }
  let iso : T ⋙ F ≅ J := NatIso.ofComponents w (by
    intro i j u
    change ((w i).hom ≫ J.map u ≫ (w j).inv) ≫ (w j).hom = _
    simp)
  exact ⟨T, ⟨HasColimit.isoOfNatIso iso ≪≫ asIso (colimit.desc J d)⟩⟩

omit [HasColimits K] in
private theorem strongFactorisations_of_wellPowered [HasLimits K] [WellPowered.{0} K] :
    HasStrongEpiMonoFactorisations K := by
  classical
  apply HasStrongEpiMonoFactorisations.mk
  intro A B f
  let U : Set (Subobject B) := {s | s.Factors f}
  let I := Shrink.{0} U
  let s (i : I) : Subobject B := ((equivShrink U).symm i).1
  let arr (i : I) := (s i).arrow
  let P := widePullback B (fun i ↦ (s i : K)) arr
  let m : P ⟶ B := WidePullback.base arr
  have hm : Mono m := ⟨fun {Z} u v h ↦ by
    apply limit.hom_ext
    intro i
    cases i with
    | none => exact h
    | some i =>
      apply (cancel_mono (arr i)).mp
      change (u ≫ WidePullback.π arr i) ≫ arr i = (v ≫ WidePullback.π arr i) ≫ arr i
      simpa using h⟩
  let factors (i : I) := (s i).factorThru f ((equivShrink U).symm i).2
  let e : A ⟶ P := WidePullback.lift f factors (fun i ↦ Subobject.factorThru_arrow _ _ _)
  have he : e ≫ m = f := WidePullback.lift_base arr _ _ _
  have universal {Z : K} (j : Z ⟶ B) [Mono j] (u : A ⟶ Z) (hu : u ≫ j = f) :
      ∃ p : P ⟶ Z, p ≫ j = m := by
    let i : I := equivShrink U ⟨Subobject.mk j, (Subobject.mk_factors_iff j f).mpr ⟨u, hu⟩⟩
    have hs : s i = Subobject.mk j := congrArg Subtype.val ((equivShrink U).symm_apply_apply _)
    have hle : Subobject.mk m ≤ Subobject.mk j :=
      hs ▸ Subobject.mk_le_of_comm (WidePullback.π arr i) (WidePullback.π_arrow arr i)
    exact ⟨(Subobject.underlyingIso m).inv ≫ Subobject.ofLEMk _ _ hle, by simp⟩
  have hep : Epi e := ⟨fun {Z} u v h ↦ by
    let j := equalizer.ι u v
    let t := equalizer.lift e h
    obtain ⟨p, hp⟩ := universal (j ≫ m) t (by simp [j, t, he])
    have hret : p ≫ j = 𝟙 _ := (cancel_mono m).mp (by simpa using hp)
    have eq := congrArg (p ≫ ·) (equalizer.condition u v)
    simpa [← Category.assoc, ← show j = equalizer.ι u v from rfl, hret] using eq⟩
  have hex : ExtremalEpi e := {
    toEpi := hep
    isIso {Z} u j hu hj := by
      obtain ⟨p, hp⟩ := universal (j ≫ m) u (by simp [← Category.assoc, hu, he])
      have hj' : p ≫ j = 𝟙 _ := (cancel_mono m).mp (by simpa using hp)
      exact ⟨⟨p, (cancel_mono j).mp (by simp [hj']), hj'⟩⟩ }
  have hse : StrongEpi e := (extremalEpi_iff_strongEpi_of_hasPullbacks e).mp hex
  exact { I := P, m := m, e := e, fac := he }

omit [HasColimits K] in
private theorem strongGenerator_isDetecting (hStrong : G.IsStrongGenerator) : G.IsDetecting := by
  intro X Y f hf
  have : Mono f := hStrong.isSeparating.mono_iff f |>.mpr (fun g hg u v h ↦
    (hf g hg _).unique rfl h.symm)
  exact hStrong.isIso_of_mono f (fun g hg u ↦ (hf g hg u).exists)

/-- The image presentation is final in the canonical diagram for restricted Yoneda. -/
private theorem dense_quotient_family {γ τ : Type} (g : γ → K) (B : τ → K)
    (hg : ∀ X, G X → ∃ a, Nonempty (g a ≅ X))
    (hStrong : G.IsStrongGenerator) (hGen : ∀ g, G g → GeneratedAt lam g)
    [HasStrongEpiMonoFactorisations K]
    (hB : ∀ b, GeneratedAt lam (B b))
    (hrep : ∀ (X : K) (i : ImageIndex (lam := lam) g X),
      ∃ b, Nonempty (B b ≅ (imageDiagram g X).obj i)) :
    (inducedFunctor B).IsDense := by
  classical
  let S := InducedCategory K B
  let F : S ⥤ K := inducedFunctor B
  constructor
  intro X
  let I := ImageIndex (lam := lam) g X
  have : IsCardinalFiltered I lam := imageIndex_filtered g X
  let D := imageDiagram (lam := lam) g X
  let c := imageCocone (lam := lam) g X
  let hc := imageIsColimit g hg hStrong hGen X
  choose b hb using hrep X
  let w (i : I) := (hb i).some
  let b' (i : I) : S := b i
  let legs (i : I) : F.obj (b' i) ⟶ X := (w i).hom ≫ c.ι.app i
  let T : I ⥤ CostructuredArrow F X :=
    { obj := fun i ↦ CostructuredArrow.mk (S := F) (Y := b' i) (legs i)
      map := fun {i j} u ↦ CostructuredArrow.homMk
        (InducedCategory.homMk ((w i).hom ≫ D.map u ≫ (w j).inv)) (by
          change ((w i).hom ≫ D.map u ≫ (w j).inv) ≫ (w j).hom ≫ c.ι.app j =
            (w i).hom ≫ c.ι.app i
          simp)
      map_id := by
        intro i
        apply CostructuredArrow.hom_ext
        apply InducedCategory.hom_ext
        change (w i).hom ≫ D.map (𝟙 i) ≫ (w i).inv = 𝟙 _
        rw [D.map_id, Category.id_comp, Iso.hom_inv_id]
      map_comp := by
        intro i j k u v
        apply CostructuredArrow.hom_ext
        apply InducedCategory.hom_ext
        change (w i).hom ≫ D.map (u ≫ v) ≫ (w k).inv =
          ((w i).hom ≫ D.map u ≫ (w j).inv) ≫ (w j).hom ≫ D.map v ≫ (w k).inv
        simp }
  have : IsFiltered I := isFiltered_of_isCardinalFiltered I lam
  have : T.Final := by
    rw [Functor.final_iff_of_isFiltered]
    refine ⟨fun d ↦ ?_, fun {d i} u v ↦ ?_⟩
    · have : PreservesColimit (imageDiagram g X) (coyoneda.obj (op (F.obj d.left))) :=
        hB d.left I D (image_mono_diagram g X)
      obtain ⟨i, k, hk⟩ := exists_hom_of_preservesColimit_coyoneda hc d.hom
      exact ⟨i, ⟨CostructuredArrow.homMk (InducedCategory.homMk (k ≫ (w i).inv))
        (by change (k ≫ (w i).inv) ≫ (w i).hom ≫ c.ι.app i = _; simpa)⟩⟩
    · refine ⟨i, 𝟙 _, ?_⟩
      rw [T.map_id, Category.comp_id, Category.comp_id]
      apply CostructuredArrow.hom_ext
      apply InducedCategory.hom_ext
      have mon : Mono ((T.obj i).hom) := by
        change Mono ((w i).hom ≫ (imageAt g X i).arrow)
        infer_instance
      exact (cancel_mono ((T.obj i).hom)).mp
        ((CostructuredArrow.w u).trans (CostructuredArrow.w v).symm)
  let C := (Functor.LeftExtension.mk (𝟭 K) F.rightUnitor.inv).coconeAt X
  refine ⟨(Functor.Final.isColimitWhiskerEquiv T C) ?_⟩
  let e : T ⋙ (CostructuredArrow.proj F X ⋙ F) ≅ D := NatIso.ofComponents w (by
    intro i j u
    change ((w i).hom ≫ D.map u ≫ (w j).inv) ≫ (w j).hom = _
    simp)
  exact (IsColimit.equivOfNatIsoOfIso e (C.whisker T) c
    (Cocone.ext (Iso.refl _))).symm hc

omit [HasColimits K] in
private theorem restrictedYoneda_preserves_mono_colimit {τ : Type} (B : τ → K)
    (hB : ∀ b, GeneratedAt lam (B b))
    {I : Type} [PartialOrder I] [IsCardinalFiltered I lam] (D : I ⥤ K)
    (hD : IsMonoDiagram D) :
    PreservesColimit D (restrictedYoneda (inducedFunctor B)) := by
  apply preservesColimit_of_evaluation
  intro b
  exact hB b.unop I D hD

section SmallReflection

variable {P : Type 1} [Category.{0, 1} P] [HasColimits P]
variable {L : P ⥤ K} {N : K ⥤ P} (adj : L ⊣ N) [N.Full] [N.Faithful]

private abbrev ExtendsUnit (X Y : P) : Prop :=
  Function.Surjective (fun f : N.obj (L.obj Y) ⟶ X ↦ adj.unit.app Y ≫ f)

omit [HasColimits K] in
/-- Orthogonality to the unit at a colimit of nerves gives extension along the
corresponding colimit in the reflective category. -/
private theorem extend_colimit {J : Type} [SmallCategory J] {D : J ⥤ K}
    {c : Cocone D} (hc : IsColimit c) (s : Cocone (D ⋙ N))
    (hs : ExtendsUnit adj s.pt (colimit (D ⋙ N))) :
    ∃ h : N.obj c.pt ⟶ s.pt, ∀ j, N.map (c.ι.app j) ≫ h = s.ι.app j := by
  let B := colimit (D ⋙ N)
  let d : Cocone D :=
    { pt := L.obj B
      ι.app j := (asIso adj.counit).inv.app (D.obj j) ≫ L.map (colimit.ι (D ⋙ N) j)
      ι.naturality := by
        intro i j f
        change D.map f ≫ _ ≫ _ = _ ≫ 𝟙 _
        have h := (asIso adj.counit).inv.naturality (D.map f)
        change D.map f ≫ _ = _ ≫ L.map (N.map (D.map f)) at h
        rw [Category.comp_id, ← Category.assoc, h]
        change (_ ≫ L.map (N.map (D.map f))) ≫ _ = _
        rw [Category.assoc, ← L.map_comp]
        exact congrArg (fun z ↦ (asIso adj.counit).inv.app (D.obj i) ≫ L.map z)
          (colimit.w (D ⋙ N) f) }
  obtain ⟨k, hk⟩ := hs (colimit.desc _ s)
  refine ⟨N.map (hc.desc d) ≫ k, fun j ↦ ?_⟩
  rw [← Category.assoc, ← N.map_comp, hc.fac]
  change N.map (_ ≫ _) ≫ k = _
  rw [N.map_comp, Category.assoc]
  have hu : N.map ((asIso adj.counit).inv.app (D.obj j)) =
      adj.unit.app (N.obj (D.obj j)) := by
    apply (cancel_mono (N.map (adj.counit.app (D.obj j)))).mp
    rw [← N.map_comp]
    have h : (asIso adj.counit).inv.app (D.obj j) ≫ adj.counit.app (D.obj j) = 𝟙 _ :=
      (asIso adj.counit).app _ |>.inv_hom_id
    rw [h, N.map_id, adj.right_triangle_components]
    rfl
  rw [hu]
  have hn := adj.unit.naturality (colimit.ι (D ⋙ N) j)
  change colimit.ι (D ⋙ N) j ≫ adj.unit.app B =
    adj.unit.app (N.obj (D.obj j)) ≫ N.map (L.map (colimit.ι (D ⋙ N) j)) at hn
  rw [← Category.assoc, ← hn, Category.assoc]
  change adj.unit.app B ≫ k = _ at hk
  rw [hk, colimit.ι_desc]

private theorem strongEpi_pushout_inr {A B C : K} (e : A ⟶ B) (f : A ⟶ C) [StrongEpi e] :
    StrongEpi (pushout.inr e f) := by
  have h : (MorphismProperty.monomorphisms K).llp e := fun _ _ m hm ↦
    @StrongEpi.llp _ _ _ _ e inferInstance _ _ m hm
  exact ⟨inferInstance, fun {_ _} m _ ↦
    (MorphismProperty.monomorphisms K).llp.of_isPushout
      (IsPushout.of_hasPushout e f).flip h m inferInstance⟩

variable {ι : Type} (P₀ : ι → P)
variable (Q : ∀ i, QuotientReps (L.obj (P₀ i)))

private abbrev TestIndex : Type :=
  ι ⊕ (Σ i, Set (Q i).index) ⊕
    (Σ i, Σ _ : (Q i).index, Σ j, Σ t : (Q j).index, L.obj (P₀ i) ⟶ (Q j).obj t)

private abbrev testObject : TestIndex P₀ Q → P
  | .inl i => P₀ i
  | .inr (.inl ⟨i, J⟩) =>
      colimit (WidePushoutShape.wideSpan (L.obj (P₀ i))
        (fun k : J ↦ (Q i).obj k.1) (fun k ↦ (Q i).hom k.1) ⋙ N)
  | .inr (.inr ⟨i, k, _, _, h⟩) =>
      colimit (span ((Q i).hom k) h ⋙ N)

/-- A greatest strong quotient of a reflected test object through which the given map factors. -/
private structure MaximalQuotient (X : P) (i : ι) (f : N.obj (L.obj (P₀ i)) ⟶ X) where
  idx : (Q i).index
  hom : N.obj ((Q i).obj idx) ⟶ X
  fac : N.map ((Q i).hom idx) ≫ hom = f
  maximal {Y : K} (s : (Q i).obj idx ⟶ Y) (u : N.obj Y ⟶ X) :
    StrongEpi s → N.map s ≫ u = hom → IsIso s

private theorem maximalQuotient_exists (X : P)
    (hx : ∀ t, ExtendsUnit adj X (testObject (N := N) P₀ Q t))
    (i : ι) (f : N.obj (L.obj (P₀ i)) ⟶ X) :
    Nonempty (MaximalQuotient P₀ Q X i f) := by
  classical
  let J : Set (Q i).index := {k | ∃ u : N.obj ((Q i).obj k) ⟶ X, N.map ((Q i).hom k) ≫ u = f}
  have : Nonempty J := by
    obtain ⟨k, w, hw⟩ := (Q i).represents (𝟙 _) inferInstance
    exact ⟨⟨k, N.map w.hom ≫ f, by simp [← Category.assoc, ← N.map_comp, hw]⟩⟩
  let q (k : J) := (Q i).hom k.1
  let D := WidePushoutShape.wideSpan (L.obj (P₀ i)) (fun k : J ↦ (Q i).obj k.1) q
  let e := WidePushout.head q
  let c := colimit.cocone D
  let s : Cocone (D ⋙ N) :=
    WidePushoutShape.mkCocone f (fun k : J ↦ k.2.choose) (fun k ↦ k.2.choose_spec)
  obtain ⟨m, hm⟩ := extend_colimit adj (colimit.isColimit D) s (hx (.inr (.inl ⟨i, J⟩)))
  have hm₀ : N.map e ≫ m = f := hm none
  have he : StrongEpi e := widePushout_head_strongEpi q (fun k ↦ (Q i).strongEpi k.1)
  obtain ⟨k, w, hw⟩ := (Q i).represents e he
  refine ⟨⟨k, N.map w.hom ≫ m, by rw [← Category.assoc, ← N.map_comp, hw, hm₀], ?_⟩⟩
  intro Y s u hs hsu
  have hse : StrongEpi (e ≫ w.inv ≫ s) := inferInstance
  obtain ⟨l, v, hv⟩ := (Q i).represents (e ≫ w.inv ≫ s) hse
  have hl : l ∈ J := ⟨N.map v.hom ≫ u, by
    rw [← Category.assoc, ← N.map_comp, hv]
    rw [Functor.map_comp, Category.assoc, Functor.map_comp, Category.assoc, hsu]
    rw [← Category.assoc (N.map w.inv), ← N.map_comp, Iso.inv_hom_id,
      N.map_id, Category.id_comp, hm₀]⟩
  let r : Y ⟶ (Q i).obj k := v.inv ≫ WidePushout.ι q ⟨l, hl⟩ ≫ w.inv
  have hqk : StrongEpi ((Q i).hom k) := (Q i).strongEpi k
  have hr : s ≫ r = 𝟙 _ := by
    apply (cancel_epi ((Q i).hom k)).mp
    have eq : e ≫ w.inv = (Q i).hom k := by rw [← hw]; simp
    have eq' : (Q i).hom l ≫ v.hom = (Q i).hom k ≫ s := by
      rw [hv, ← Category.assoc, eq]
    rw [Category.comp_id, ← Category.assoc, ← eq']
    dsimp [r]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    change q ⟨l, hl⟩ ≫ WidePushout.ι q ⟨l, hl⟩ ≫ w.inv = _
    rw [WidePushout.arrow_ι_assoc]
    exact eq
  exact ⟨⟨r, hr, (cancel_epi s).mp (by simp [← Category.assoc, hr])⟩⟩

private theorem maximalQuotient_map [HasStrongEpiMonoFactorisations K]
    {X : P} (hx : ∀ t, ExtendsUnit adj X (testObject (N := N) P₀ Q t))
    {i j : ι} {f : N.obj (L.obj (P₀ i)) ⟶ X} {g : N.obj (L.obj (P₀ j)) ⟶ X}
    (F : MaximalQuotient P₀ Q X i f) (G : MaximalQuotient P₀ Q X j g)
    (h : L.obj (P₀ i) ⟶ L.obj (P₀ j)) (hh : N.map h ≫ g = f) :
    ∃ (m : (Q i).obj F.idx ⟶ (Q j).obj G.idx), Mono m ∧
      (Q i).hom F.idx ≫ m = h ≫ (Q j).hom G.idx ∧ N.map m ≫ G.hom = F.hom := by
  let a := (Q i).hom F.idx
  let b := h ≫ (Q j).hom G.idx
  have eq : N.map a ≫ F.hom = N.map b ≫ G.hom := by
    rw [F.fac]
    simp only [b, Functor.map_comp, Category.assoc, G.fac, hh]
  let s : Cocone (span a b ⋙ N) :=
    (Cocone.precompose (spanCompIso N a b).hom).obj (PushoutCocone.mk F.hom G.hom eq)
  obtain ⟨k, hk⟩ := extend_colimit adj (colimit.isColimit (span a b)) s
    (hx (.inr (.inr ⟨i, F.idx, j, G.idx, b⟩)))
  let l := pushout.inl a b
  let r := pushout.inr a b
  have hl : N.map l ≫ k = F.hom := by
    simpa [s, l, pushout.inl] using hk WalkingSpan.left
  have hr : N.map r ≫ k = G.hom := by
    simpa [s, r, pushout.inr] using hk WalkingSpan.right
  have ha : StrongEpi a := (Q i).strongEpi F.idx
  have hi : IsIso r := G.maximal r k (strongEpi_pushout_inr a b) hr
  let m := l ≫ inv r
  have hm : N.map m ≫ G.hom = F.hom := by
    rw [← hr, Functor.map_comp, Category.assoc, ← Functor.map_comp_assoc]
    simp [hl]
  have he : a ≫ m = b := by
    rw [← cancel_mono r]
    simpa [m, Category.assoc] using pushout.condition (f := a) (g := b)
  have hm' : Mono m := by
    let p := (HasStrongEpiMonoFactorisations.has_fac m).some
    have h := F.maximal p.e (N.map p.m ≫ G.hom) inferInstance (by
      rw [← Category.assoc, ← N.map_comp, p.fac, hm])
    have hmono : Mono (p.e ≫ p.m) := inferInstance
    exact p.fac ▸ hmono
  exact ⟨m, hm', he, hm⟩

/-- Present a local presheaf as a retract of a colimit of the maximal quotients. -/
private theorem mem_essImage_of_test_units [HasStrongEpiMonoFactorisations K]
    (hN : ∀ (I : Type) [PartialOrder I] [IsCardinalFiltered I lam]
      (F : I ⥤ K), IsMonoDiagram F → PreservesColimit F N)
    (hP₀ : (ObjectProperty.ofObj P₀).IsCardinalFilteredGenerator lam)
    {X : P} (hx : ∀ t, Function.Bijective (fun u : N.obj (L.obj (testObject (N := N) P₀ Q t)) ⟶ X ↦
      adj.unit.app (testObject (N := N) P₀ Q t) ≫ u)) :
    N.essImage X := by
  classical
  obtain ⟨J, _, _, ⟨p⟩⟩ := hP₀.exists_colimitsOfShape X
  obtain ⟨I, _, _, U, _⟩ := IsCardinalFiltered.exists_cardinal_directed J lam
  let p' := p.reindex U
  let D := p'.diag
  let c := p'.cocone
  let hc := p'.isColimit
  have hD (i : I) : ∃ j, P₀ j = D.obj i :=
    (ObjectProperty.ofObj_iff P₀ _).mp (p'.prop_diag_obj i)
  choose j hj using hD
  let w (i : I) : P₀ (j i) ≅ D.obj i := eqToIso (hj i)
  let u (i : I) : P₀ (j i) ⟶ X := (w i).hom ≫ c.ι.app i
  let f (i : I) : N.obj (L.obj (P₀ (j i))) ⟶ X := ((hx (.inl (j i))).2 (u i)).choose
  have hf (i : I) : adj.unit.app (P₀ (j i)) ≫ f i = u i :=
    ((hx (.inl (j i))).2 (u i)).choose_spec
  let a {i j : I} (s : i ⟶ j) := (w i).hom ≫ D.map s ≫ (w j).inv
  have ha {i j : I} (s : i ⟶ j) : a s ≫ u j = u i := by simp [a, u]
  have hmap {i j : I} (s : i ⟶ j) : N.map (L.map (a s)) ≫ f j = f i := by
    apply (hx (.inl _)).1
    change adj.unit.app (P₀ _) ≫ N.map (L.map (a s)) ≫ f j = adj.unit.app (P₀ _) ≫ f i
    have hn : a s ≫ adj.unit.app (P₀ _) =
        adj.unit.app (P₀ _) ≫ N.map (L.map (a s)) := adj.unit.naturality _
    rw [← Category.assoc, ← hn, Category.assoc, hf, hf, ha]
  let B (i : I) :=
    (maximalQuotient_exists adj P₀ Q X (fun t ↦ (hx t).2) (j i) (f i)).some
  let q (i : I) := (Q (j i)).hom (B i).idx
  have hq (i : I) : StrongEpi (q i) := (Q _).strongEpi _
  have h (i k : I) (s : i ⟶ k) := maximalQuotient_map adj P₀ Q
    (fun t ↦ (hx t).2) (B i) (B k) (L.map (a s)) (hmap s)
  let m {i k : I} (s : i ⟶ k) := (h i k s).choose
  have hm {i k : I} (s : i ⟶ k) : Mono (m s) := (h i k s).choose_spec.1
  have hmq {i k : I} (s : i ⟶ k) : q i ≫ m s = L.map (a s) ≫ q k :=
    (h i k s).choose_spec.2.1
  have hmf {i k : I} (s : i ⟶ k) : N.map (m s) ≫ (B k).hom = (B i).hom :=
    (h i k s).choose_spec.2.2
  let F : I ⥤ K :=
    { obj := fun i ↦ (Q (j i)).obj (B i).idx
      map := m
      map_id := fun i ↦ (cancel_epi (q i)).mp (by rw [hmq]; simp [a])
      map_comp := fun {i k l} s t ↦ (cancel_epi (q i)).mp (by
        rw [hmq, ← Category.assoc, hmq, Category.assoc, hmq, ← Category.assoc,
          ← L.map_comp]
        congr 2
        simp [a]) }
  let s : Cocone (F ⋙ N) :=
    { pt := X
      ι.app i := (B i).hom
      ι.naturality := fun _ _ u' ↦ by
        change N.map (m u') ≫ _ = _ ≫ 𝟙 _
        exact (hmf u').trans (Category.comp_id _).symm }
  have : PreservesColimit F N := hN I F (fun {_ _} u' ↦ hm u')
  let hd := isColimitOfPreserves N (colimit.isColimit F)
  let r : N.obj (colimit F) ⟶ X := hd.desc s
  let k (i : I) : D.obj i ⟶ N.obj (F.obj i) :=
    (w i).inv ≫ adj.unit.app (P₀ (j i)) ≫ N.map (q i)
  have hk {i j : I} (s' : i ⟶ j) : D.map s' ≫ k j = k i ≫ N.map (m s') := by
    have hn := adj.unit.naturality (a s')
    change a s' ≫ adj.unit.app (P₀ _) =
      adj.unit.app (P₀ _) ≫ N.map (L.map (a s')) at hn
    have hw : D.map s' ≫ (w j).inv = (w i).inv ≫ a s' := by simp [a]
    dsimp only [k]
    rw [← Category.assoc (D.map s'), hw, Category.assoc, ← Category.assoc (a s'), hn]
    simp only [Category.assoc, ← N.map_comp, hmq]
  let t : Cocone D :=
    { pt := N.obj (colimit F)
      ι.app i := k i ≫ N.map (colimit.ι F i)
      ι.naturality := fun i j s' ↦ by
        change D.map s' ≫ k j ≫ _ = _ ≫ 𝟙 _
        rw [Category.comp_id, ← Category.assoc, hk, Category.assoc, ← N.map_comp]
        have hw : m s' ≫ colimit.ι F j = colimit.ι F i := colimit.w F s'
        rw [hw] }
  have hr : hc.desc t ≫ r = 𝟙 X := by
    apply hc.hom_ext
    intro i
    rw [IsColimit.fac_assoc, Category.comp_id]
    change (k i ≫ N.map (colimit.ι F i)) ≫ r = c.ι.app i
    have hri : N.map (colimit.ι F i) ≫ r = (B i).hom := hd.fac s i
    rw [Category.assoc, hri]
    have hfac : N.map (q i) ≫ (B i).hom = f i := (B i).fac
    simp only [k, Category.assoc, hfac, hf, u, Iso.inv_hom_id_assoc]
  let _ : Reflective N := { L := L, adj := adj }
  have : IsSplitMono ((reflectorAdjunction N).unit.app X) := by
    change IsSplitMono (adj.unit.app X)
    refine ⟨⟨N.map ((adj.homEquiv X (colimit F)).symm (hc.desc t)) ≫ r, ?_⟩⟩
    rw [← Category.assoc]
    have h : adj.unit.app X ≫ N.map ((adj.homEquiv X (colimit F)).symm (hc.desc t)) =
        hc.desc t := (adj.homEquiv_unit X _ _).symm.trans (Equiv.apply_symm_apply _ _)
    rw [h]
    exact hr
  exact mem_essImage_of_unit_isSplitMono (i := N)

include adj Q in
private theorem locallyPresentable_of_test_units [HasStrongEpiMonoFactorisations K]
    [IsLocallyPresentable.{0} P]
    (hN : ∀ (I : Type) [PartialOrder I] [IsCardinalFiltered I lam]
      (F : I ⥤ K), IsMonoDiagram F → PreservesColimit F N)
    (hP₀ : (ObjectProperty.ofObj P₀).IsCardinalFilteredGenerator lam) :
    IsLocallyPresentable.{0} K := by
  let W := MorphismProperty.ofHoms (fun t ↦ adj.unit.app (testObject (N := N) P₀ Q t))
  have eq : N.essImage = W.isLocal := by
    funext X
    apply propext
    constructor
    · intro h
      have hu := ((problem03_units_orthogonality adj).1 X).mp h
      intro A B f hf
      cases hf
      exact hu _
    · intro h
      exact mem_essImage_of_test_units adj P₀ Q hN hP₀
        (fun t ↦ h _ (MorphismProperty.ofHoms.mk t))
  let endpoints : TestIndex P₀ Q ⊕ TestIndex P₀ Q → P :=
    Sum.elim (testObject (N := N) P₀ Q) (fun t ↦ N.obj (L.obj (testObject (N := N) P₀ Q t)))
  obtain ⟨κ₀, hκ₀, hp₀⟩ := (ObjectProperty.ofObj endpoints).le_isCardinalPresentable
  obtain ⟨ν, hν, hP⟩ := IsLocallyPresentable.exists_cardinal.{0} P
  let κ := Order.succ (max ν κ₀)
  have hνκ : ν ≤ κ := (le_max_left _ _).trans (Order.le_succ _)
  have hκ₀κ : κ₀ ≤ κ := (le_max_right _ _).trans (Order.le_succ _)
  have : Fact κ.IsRegular := ⟨Cardinal.isRegular_succ
    (hν.out.aleph0_le.trans (le_max_left _ _))⟩
  have : IsCardinalLocallyPresentable P κ := IsCardinalLocallyPresentable.of_le P hνκ
  have hp := hp₀.trans (isCardinalPresentable_monotone P hκ₀κ)
  have hw : IsCardinalLocallyPresentable W.isLocal.FullSubcategory κ :=
    W.isLocallyPresentable_isLocal κ (by
      intro A B f hf
      rcases hf with ⟨t⟩
      exact ⟨hp _ (ObjectProperty.ofObj_apply endpoints (.inl t)),
        hp _ (ObjectProperty.ofObj_apply endpoints (.inr t))⟩)
  rw [← eq] at hw
  have : IsLocallyPresentable.{0} N.EssImageSubcategory := ⟨κ, inferInstance, hw⟩
  exact N.toEssImage.asEquivalence.symm.isLocallyPresentable

end SmallReflection

private theorem locallyPresentable_of_quotients {γ : Type} (g : γ → K)
    (hg : ∀ X, G X → ∃ a, Nonempty (g a ≅ X))
    (hg' : ∀ a, G (g a))
    (hStrong : G.IsStrongGenerator) (hGen : ∀ g, G g → GeneratedAt lam g)
    (hQ : ∀ A : K, HasQuotientReps A) : IsLocallyPresentable.{0} K := by
  classical
  have : HasStrongEpiMonoFactorisations K := strongFactorisations_of_quotients hQ
  let Q (a : CoproductCode lam γ) := (hQ (coproductOfCode g a)).choose
  let B := quotientObject g Q
  let S := InducedCategory K B
  let F : S ⥤ K := inducedFunctor B
  let N := restrictedYoneda F
  have hB (b : QuotientIndex g Q) : GeneratedAt lam (B b) := by
    have := (Q b.1).strongEpi b.2
    exact generated_quotient hStrong hGen ((Q b.1).hom b.2)
      (generated_coproduct hStrong hGen (code_card_lt b.1.1) (g ∘ b.1.2) (fun a ↦ hg' _))
  have hrep (X : K) (i : ImageIndex (lam := lam) g X) :
      ∃ b, Nonempty (B b ≅ (imageDiagram g X).obj i) := by
    obtain ⟨a, q, hq⟩ := image_quotient g X i
    obtain ⟨k, w, _⟩ := (Q a).represents q hq
    exact ⟨⟨a, k⟩, ⟨w⟩⟩
  have : F.IsDense := dense_quotient_family g B hg hStrong hGen hB hrep
  have : N.Full := inferInstanceAs (restrictedYoneda F).Full
  have : N.Faithful := inferInstanceAs (restrictedYoneda F).Faithful
  let L := shrinkYoneda.{0}.leftKanExtension F
  let adj : L ⊣ N := (restrictedShrinkYonedaAdjunction
    (shrinkYoneda.{0}.leftKanExtensionUnit F)).ofNatIsoRight (restrictedYonedaIso F).symm
  let P := Sᵒᵖ ⥤ Type
  have : IsCardinalLocallyPresentable P lam := inferInstanceAs
    (IsCardinalLocallyPresentable (Sᵒᵖ ⥤ Type) lam)
  obtain ⟨P₀, _, hP₀⟩ := HasCardinalFilteredGenerator.exists_small_generator P lam
  obtain ⟨ι, T, rfl⟩ := ObjectProperty.Small.exists_eq_ofObj.{0} P₀
  exact locallyPresentable_of_test_units adj T (fun i ↦ (hQ (L.obj (T i))).choose)
    (fun I _ _ D hD ↦ restrictedYoneda_preserves_mono_colimit B hB D hD) hP₀

end Criterion

theorem problem03_criterion
    (K : Type 1) [Category.{0, 1} K] [HasColimits K]
    (lam : Cardinal.{0}) [Fact lam.IsRegular]
    (G : ObjectProperty K) (hStrong : G.IsStrongGenerator) [ObjectProperty.EssentiallySmall.{0} G]
    (hGen : ∀ g : K, G g →
      ∀ (I : Type 0) [PartialOrder I] [IsCardinalFiltered I lam]
        (D : I ⥤ K), IsMonoDiagram D → PreservesColimit D (coyoneda.obj (op g))) :
    ((∀ A : K, ∃ (ι : Type 0) (B : ι → K) (q : ∀ i, A ⟶ B i),
        (∀ i, StrongEpi (q i)) ∧
        ∀ {Y : K} (e : A ⟶ Y), StrongEpi e →
          ∃ (i : ι) (iso : B i ≅ Y), q i ≫ iso.hom = e) →
      IsLocallyPresentable.{0} K) ∧
    ((∃ (D : Type 0) (_ : SmallCategory D)
        (L : (Dᵒᵖ ⥤ Type 0) ⥤ K) (E : K ⥤ (Dᵒᵖ ⥤ Type 0)),
        Nonempty (L ⊣ E) ∧ E.Full ∧ E.Faithful) →
      (∀ (α : Type 0), Cardinal.mk α < lam → ∀ (f : α → K), (∀ a, G (f a)) →
        ∃ (ι : Type 0) (B : ι → K) (q : ∀ i, (∐ f) ⟶ B i),
          (∀ i, StrongEpi (q i)) ∧
          ∀ {Y : K} (e : (∐ f) ⟶ Y), StrongEpi e →
            ∃ (i : ι) (iso : B i ≅ Y), q i ≫ iso.hom = e) →
      IsLocallyPresentable.{0} K) := by
  classical
  obtain ⟨G₀, _, h₀, h₁⟩ := ObjectProperty.EssentiallySmall.exists_small_le.{0} G
  obtain ⟨γ, g, rfl⟩ := ObjectProperty.Small.exists_eq_ofObj.{0} G₀
  have hg' (a : γ) : G (g a) := h₀ _ (ObjectProperty.ofObj_apply g a)
  have hg (X : K) (hX : G X) : ∃ a, Nonempty (g a ≅ X) := by
    obtain ⟨Y, hY, iso⟩ := h₁ _ hX
    obtain ⟨a, rfl⟩ := (ObjectProperty.ofObj_iff g Y).mp hY
    exact ⟨a, iso.map Iso.symm⟩
  refine ⟨locallyPresentable_of_quotients g hg hg' hStrong hGen, ?_⟩
  rintro ⟨D, _, L, E, ⟨adj⟩, hfull, hfaithful⟩ hq
  let _ : Reflective E := { L := L, adj := adj }
  have : HasLimits K := hasLimits_of_reflective E
  have hStrong₀ : (ObjectProperty.ofObj g).IsStrongGenerator := by
    rw [ObjectProperty.isStrongGenerator_iff] at hStrong ⊢
    refine ⟨?_, fun X Y m _ h ↦ hStrong.2 m (fun A hA f ↦ ?_)⟩
    · intro X Y f k h
      apply hStrong.1
      intro A hA u
      obtain ⟨a, ⟨w⟩⟩ := hg A hA
      apply (cancel_epi w.hom).mp
      simpa using h (g a) (ObjectProperty.ofObj_apply g a) (w.hom ≫ u)
    · obtain ⟨a, ⟨w⟩⟩ := hg A hA
      obtain ⟨p, hp⟩ := h (g a) (ObjectProperty.ofObj_apply g a) (w.hom ≫ f)
      exact ⟨w.inv ≫ p, by simp [hp]⟩
  have : WellPowered.{0} K := wellPowered_of_isDetecting (strongGenerator_isDetecting hStrong₀)
  have : HasStrongEpiMonoFactorisations K := strongFactorisations_of_wellPowered
  let Q (a : CoproductCode lam γ) : QuotientReps (coproductOfCode g a) :=
    HasQuotientReps.choose (hq _ (code_card_lt a.1) (g ∘ a.2) (fun x ↦ hg' (a.2 x)))
  exact locallyPresentable_of_quotients g hg hg' hStrong hGen
    (all_quotients_of_coproduct_quotients g hg hStrong hGen Q)

theorem problem03_axiomatizable
    (K : Type 1) [Category.{0, 1} K] [HasColimits K]
    (lam : Cardinal.{0}) [Fact lam.IsRegular]
    (G : ObjectProperty K) (hStrong : G.IsStrongGenerator) [ObjectProperty.EssentiallySmall.{0} G]
    (hGen : ∀ g : K, G g →
      ∀ (I : Type 0) [PartialOrder I] [IsCardinalFiltered I lam]
        (D : I ⥤ K), IsMonoDiagram D → PreservesColimit D (coyoneda.obj (op g)))
    (χ : Cardinal.{0}) [Fact χ.IsRegular] (hχ : ℵ₀ ≤ χ)
    (Sig : MultiSignature.{0})
    (hOp : ∀ f : Sig.Op, Cardinal.mk (Sig.opArity f) < χ)
    (hRel : ∀ r : Sig.Rel, Cardinal.mk (Sig.relArity r) < χ)
    (T : Set (InfSentence Sig χ))
    (ModT : ObjectProperty (MultiStruc Sig))
    (hModT : ∀ M : MultiStruc Sig, ModT M ↔ ∀ φ ∈ T, φ.Models M)
    (eEquiv : K ≌ ModT.FullSubcategory) :
    IsLocallyPresentable.{0} K := by
  apply (problem03_criterion K lam G hStrong hGen).1
  intro A
  obtain ⟨ι, B, q, hq, hrep⟩ :=
    problem03_strong_quotients_mod χ hχ Sig hOp hRel T ModT hModT (eEquiv.functor.obj A)
  let p (i : ι) := eEquiv.unitIso.hom.app A ≫ eEquiv.inverse.map (q i)
  refine ⟨ι, eEquiv.inverse.obj ∘ B, p, fun i ↦ ?_, ?_⟩
  · have := hq i
    dsimp [p]
    infer_instance
  · intro Y e he
    have := he
    obtain ⟨i, iso, hiso⟩ := hrep (eEquiv.functor.map e) inferInstance
    refine ⟨i, eEquiv.inverse.mapIso iso ≪≫ (eEquiv.unitIso.app Y).symm, ?_⟩
    change p i ≫ eEquiv.inverse.map iso.hom ≫ eEquiv.unitIso.inv.app Y = e
    dsimp only [p]
    rw [Category.assoc, ← Category.assoc (eEquiv.inverse.map (q i)),
      ← Functor.map_comp, hiso]
    have h := eEquiv.unitIso.hom.naturality e
    change e ≫ eEquiv.unitIso.hom.app Y =
      eEquiv.unitIso.hom.app A ≫ eEquiv.inverse.map (eEquiv.functor.map e) at h
    rw [← Category.assoc, ← h]
    simp

end

end LPAC.Problem03Positive
