import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.SetTheory.Cardinal.Regular
import LPAC.Defs.InfinitaryLogic

open CategoryTheory Cardinal LPAC.Defs

namespace LPAC.Problem13Main

/-- A signature is purely relational if it has no operation symbols (`Sig.Op = PEmpty`). -/
def IsPurelyRelational (Sig : MultiSignature.{0}) : Prop :=
  IsEmpty Sig.Op

private abbrev relationalSignature (Sig : MultiSignature.{0}) : MultiSignature.{0} where
  SortIdx := Sig.SortIdx
  Op := PEmpty
  opArity := PEmpty.elim
  opArgSort f := PEmpty.elim f
  opResSort := PEmpty.elim
  Rel := Sig.Rel ⊕ Sig.Op
  relArity
    | .inl r => Sig.relArity r
    | .inr f => Sig.opArity f ⊕ PUnit
  relArgSort
    | .inl r, i => Sig.relArgSort r i
    | .inr f, .inl i => Sig.opArgSort f i
    | .inr f, .inr _ => Sig.opResSort f

private def withOutput {Sig : MultiSignature.{0}} {F : Sig.SortIdx → Type*} {f : Sig.Op}
    (x : ∀ i, F (Sig.opArgSort f i)) (y : F (Sig.opResSort f)) :
    ∀ i : (relationalSignature Sig).relArity (.inr f),
      F ((relationalSignature Sig).relArgSort (.inr f) i)
  | .inl i => x i
  | .inr _ => y

private abbrev relationalize {Sig : MultiSignature.{0}} (A : MultiStruc Sig) :
    MultiStruc (relationalSignature Sig) where
  carrier := A.carrier
  interpOp f := PEmpty.elim f
  interpRel
    | .inl r, x => A.interpRel r x
    | .inr f, x => A.interpOp f (fun i ↦ x (.inl i)) = x (.inr PUnit.unit)

private def graph {Sig : MultiSignature.{0}} (B : MultiStruc (relationalSignature Sig))
    (f : Sig.Op) (x : ∀ i, B.carrier (Sig.opArgSort f i)) (y : B.carrier (Sig.opResSort f)) :
    Prop :=
  B.interpRel (.inr f) (withOutput x y)

private theorem graph_relationalize {Sig : MultiSignature.{0}} (A : MultiStruc Sig)
    (f : Sig.Op) (x : ∀ i, A.carrier (Sig.opArgSort f i)) (y : A.carrier (Sig.opResSort f)) :
    graph (relationalize A) f x y ↔ A.interpOp f x = y :=
  Iff.rfl

private abbrev relationalContext {Sig : MultiSignature.{0}} (Γ : SortedCtx Sig) :
    SortedCtx (relationalSignature Sig) :=
  ⟨Γ.Var, Γ.sortOf⟩

section Translation

variable {Sig : MultiSignature.{0}} {lam lam' : Cardinal.{0}}

private def SortedVar (Δ : SortedCtx (relationalSignature Sig)) (s : Sig.SortIdx) :=
  {v : Δ.Var // Δ.sortOf v = s}

private def SortedVar.term {Δ : SortedCtx (relationalSignature Sig)} {s : Sig.SortIdx}
    (v : SortedVar Δ s) : MultiTerm (relationalSignature Sig) Δ s :=
  v.property ▸ MultiTerm.var v.val

private def SortedVar.value {Δ : SortedCtx (relationalSignature Sig)} {s : Sig.SortIdx}
    {B : MultiStruc (relationalSignature Sig)} (v : SortedVar Δ s) (ρ : Assignment Δ B) :
    B.carrier s :=
  v.property ▸ ρ v.val

@[simp]
private theorem SortedVar.eval_term {Δ : SortedCtx (relationalSignature Sig)} {s : Sig.SortIdx}
    {B : MultiStruc (relationalSignature Sig)} (v : SortedVar Δ s) (ρ : Assignment Δ B) :
    v.term.eval ρ = v.value ρ := by
  rcases v with ⟨v, rfl⟩
  rfl

private def SortedVar.weaken {Δ : SortedCtx (relationalSignature Sig)} {s : Sig.SortIdx}
    {W : Type} {ws : W → Sig.SortIdx} (v : SortedVar Δ s) : SortedVar (Δ.extend W ws) s :=
  ⟨.inl v.val, v.property⟩

private def extendAssignment {Δ : SortedCtx Sig}
    {B : MultiStruc Sig} {W : Type} {ws : W → Sig.SortIdx}
    (ρ : Assignment Δ B) (x : ∀ w, B.carrier (ws w)) : Assignment (Δ.extend W ws) B :=
  fun v ↦ match v with
  | .inl v => ρ v
  | .inr w => x w

@[simp]
private theorem SortedVar.value_weaken {Δ : SortedCtx (relationalSignature Sig)}
    {s : Sig.SortIdx} {B : MultiStruc (relationalSignature Sig)} {W : Type}
    {ws : W → Sig.SortIdx} (v : SortedVar Δ s) (ρ : Assignment Δ B)
    (x : ∀ w, B.carrier (ws w)) :
    v.weaken.value (extendAssignment ρ x) = v.value ρ :=
  rfl

private theorem opArity_lt
    (hArity : ∀ r : (relationalSignature Sig).Rel, #((relationalSignature Sig).relArity r) < lam')
    (f : Sig.Op) : #(Sig.opArity f) < lam' :=
  (mk_le_of_injective Sum.inl_injective).trans_lt (hArity (.inr f))

private def allOf {Δ : SortedCtx Sig} {I : Type}
    (hI : #I < lam') (φ : I → InfFormula Sig lam' Δ) :
    InfFormula Sig lam' Δ :=
  .not (.or hI (fun i ↦ .not (φ i)))

@[simp]
private theorem realize_allOf {Δ : SortedCtx Sig} {I : Type}
    {B : MultiStruc Sig} (hI : #I < lam')
    (φ : I → InfFormula Sig lam' Δ) (ρ : Assignment Δ B) :
    (allOf hI φ).Realize ρ ↔ ∀ i, (φ i).Realize ρ := by
  classical
  simp [allOf, InfFormula.Realize]

private def both {Δ : SortedCtx Sig} (hBool : #Bool < lam')
    (φ ψ : InfFormula Sig lam' Δ) :
    InfFormula Sig lam' Δ :=
  allOf hBool (fun b ↦ if b then φ else ψ)

@[simp]
private theorem realize_both {Δ : SortedCtx Sig}
    {B : MultiStruc Sig} (hBool : #Bool < lam')
    (φ ψ : InfFormula Sig lam' Δ) (ρ : Assignment Δ B) :
    (both hBool φ ψ).Realize ρ ↔ φ.Realize ρ ∧ ψ.Realize ρ := by
  rw [both, realize_allOf]
  constructor
  · intro h
    exact ⟨h true, h false⟩
  · rintro ⟨hφ, hψ⟩ b
    cases b
    · exact hψ
    · exact hφ

private theorem realize_exists {Δ : SortedCtx Sig} {W : Type}
    {B : MultiStruc Sig} (hW : #W < lam') (ws : W → Sig.SortIdx)
    (φ : InfFormula Sig lam' (Δ.extend W ws)) (ρ : Assignment Δ B) :
    (InfFormula.exists' (Γ := Δ) hW ws φ).Realize ρ ↔
      ∃ x : ∀ w, B.carrier (ws w), φ.Realize (extendAssignment ρ x) := by
  rw [InfFormula.Realize.eq_5]
  apply exists_congr
  intro x
  apply Iff.of_eq
  apply congrArg (fun σ : Assignment (Δ.extend W ws) B ↦ φ.Realize σ)
  funext v
  cases v <;> rfl

private def graphAtom {Δ : SortedCtx (relationalSignature Sig)} (f : Sig.Op)
    (x : ∀ i, SortedVar Δ (Sig.opArgSort f i)) (y : SortedVar Δ (Sig.opResSort f)) :
    InfFormula (relationalSignature Sig) lam' Δ :=
  .rel (.inr f) (withOutput (fun i ↦ (x i).term) y.term)

@[simp]
private theorem realize_graphAtom {Δ : SortedCtx (relationalSignature Sig)}
    {B : MultiStruc (relationalSignature Sig)} (f : Sig.Op)
    (x : ∀ i, SortedVar Δ (Sig.opArgSort f i)) (y : SortedVar Δ (Sig.opResSort f))
    (ρ : Assignment Δ B) :
    (graphAtom (lam' := lam') f x y).Realize ρ ↔
      graph B f (fun i ↦ (x i).value ρ) (y.value ρ) := by
  change B.interpRel (.inr f) (fun i ↦ (withOutput (fun j ↦ (x j).term) y.term i).eval ρ) ↔ _
  unfold graph
  apply Iff.of_eq
  apply congrArg (B.interpRel (.inr f))
  funext i
  cases i <;> exact SortedVar.eval_term _ _

-- The ambient context can grow at each application while the source term stays in Γ.
private def translateTerm
    (hArity : ∀ r : (relationalSignature Sig).Rel, #((relationalSignature Sig).relArity r) < lam')
    (hBool : #Bool < lam') {Γ : SortedCtx Sig} {s : Sig.SortIdx} (t : MultiTerm Sig Γ s) :
    ∀ {Δ : SortedCtx (relationalSignature Sig)},
      (∀ v, SortedVar Δ (Γ.sortOf v)) → SortedVar Δ s →
      InfFormula (relationalSignature Sig) lam' Δ :=
  match t with
  | .var v => fun rename out ↦ .eq (rename v).term out.term
  | .app f args => fun rename out ↦
    .exists' (opArity_lt hArity f) (Sig.opArgSort f)
      (both hBool
        (graphAtom f (fun i ↦ ⟨.inr i, rfl⟩) out.weaken)
        (allOf (opArity_lt hArity f) fun i ↦
          translateTerm hArity hBool (args i) (fun v ↦ (rename v).weaken) ⟨.inr i, rfl⟩))
termination_by structural t

set_option backward.isDefEq.respectTransparency false in
private theorem realize_translateTerm
    (hArity : ∀ r : (relationalSignature Sig).Rel, #((relationalSignature Sig).relArity r) < lam')
    (hBool : #Bool < lam') {Γ : SortedCtx Sig} (A : MultiStruc Sig)
    {s : Sig.SortIdx} (t : MultiTerm Sig Γ s) :
    ∀ {Δ : SortedCtx (relationalSignature Sig)} (rename : ∀ v, SortedVar Δ (Γ.sortOf v))
      (out : SortedVar Δ s) (ρ : Assignment Δ (relationalize A)),
      (translateTerm hArity hBool t rename out).Realize ρ ↔
        t.eval (A := A) (fun v ↦ (rename v).value ρ) = out.value ρ := by
  induction t with
  | var v =>
    intro Δ rename out ρ
    simp only [translateTerm, InfFormula.Realize, SortedVar.eval_term, MultiTerm.eval]
  | app f args ih =>
    intro Δ rename out ρ
    simp only [translateTerm, realize_exists, realize_both, realize_allOf, realize_graphAtom,
      graph_relationalize, ih, SortedVar.value_weaken, MultiTerm.eval]
    change (∃ x, A.interpOp f x = out.value ρ ∧ ∀ i,
      (args i).eval (A := A) (fun v ↦ (rename v).value ρ) = x i) ↔ _
    constructor
    · rintro ⟨x, hx, hargs⟩
      rw [show (fun i ↦ (args i).eval (A := A) (fun v ↦ (rename v).value ρ)) = x from funext hargs]
      exact hx
    · intro h
      exact ⟨_, h, fun _ ↦ rfl⟩

private def translate
    (hArity : ∀ r : (relationalSignature Sig).Rel, #((relationalSignature Sig).relArity r) < lam')
    (hBool : #Bool < lam') (hUnit : #PUnit.{1} < lam') (hLam : lam ≤ lam') :
    ∀ {Γ : SortedCtx Sig}, InfFormula Sig lam Γ →
      InfFormula (relationalSignature Sig) lam' (relationalContext Γ)
  | _, .eq (s := s) t₁ t₂ =>
    .exists' hUnit (fun _ ↦ s)
      (both hBool
        (translateTerm hArity hBool t₁ (fun v ↦ ⟨.inl v, rfl⟩) ⟨.inr PUnit.unit, rfl⟩)
        (translateTerm hArity hBool t₂ (fun v ↦ ⟨.inl v, rfl⟩) ⟨.inr PUnit.unit, rfl⟩))
  | Γ, .rel r args =>
    .exists' (W := Sig.relArity r) (hArity (.inl r)) (Sig.relArgSort r)
      (both hBool
        (.rel (.inl r) (fun i ↦
          .var (Γ := (relationalContext Γ).extend (Sig.relArity r) (Sig.relArgSort r))
            (Sum.inr i)))
        (allOf (hArity (.inl r)) fun i ↦
          translateTerm hArity hBool (args i) (fun v ↦ ⟨.inl v, rfl⟩) ⟨.inr i, rfl⟩))
  | _, .not φ => .not (translate hArity hBool hUnit hLam φ)
  | _, .or hI φ => .or (hI.trans_le hLam) (fun i ↦ translate hArity hBool hUnit hLam (φ i))
  | _, .exists' hW ws φ => .exists' (hW.trans_le hLam) ws (translate hArity hBool hUnit hLam φ)

set_option backward.isDefEq.respectTransparency false in
private theorem realize_translate
    (hArity : ∀ r : (relationalSignature Sig).Rel, #((relationalSignature Sig).relArity r) < lam')
    (hBool : #Bool < lam') (hUnit : #PUnit.{1} < lam') (hLam : lam ≤ lam')
    (A : MultiStruc Sig) {Γ : SortedCtx Sig} (φ : InfFormula Sig lam Γ) :
    ∀ ρ : Assignment Γ A,
      (translate hArity hBool hUnit hLam φ).Realize (A := relationalize A) ρ ↔ φ.Realize ρ := by
  induction φ with
  | eq t₁ t₂ =>
    intro ρ
    simp only [translate, realize_exists, realize_both, realize_translateTerm, InfFormula.Realize.eq_1]
    change (∃ x : PUnit → _, t₁.eval ρ = x PUnit.unit ∧ t₂.eval ρ = x PUnit.unit) ↔ _
    constructor
    · rintro ⟨x, h₁, h₂⟩
      exact h₁.trans h₂.symm
    · intro h
      exact ⟨fun _ ↦ t₂.eval ρ, h, rfl⟩
  | rel r args =>
    intro ρ
    simp only [translate, realize_exists, realize_both, realize_allOf, realize_translateTerm,
      InfFormula.Realize.eq_2]
    change (∃ x, A.interpRel r x ∧ ∀ i, (args i).eval ρ = x i) ↔ _
    constructor
    · rintro ⟨x, hx, hargs⟩
      rw [show (fun i ↦ (args i).eval ρ) = x from funext hargs]
      exact hx
    · intro h
      exact ⟨_, h, fun _ ↦ rfl⟩
  | not φ ih => intro ρ; simp only [translate, InfFormula.Realize, ih]
  | or hI φ ih => intro ρ; simp only [translate, InfFormula.Realize, ih]
  | @exists' Δ W hW ws φ ih =>
    intro ρ
    simp only [translate, realize_exists]
    refine exists_congr fun x ↦ ?_
    have hExtend :
        extendAssignment (Δ := relationalContext Δ) (B := relationalize A) ρ x =
          extendAssignment (Δ := Δ) (B := A) ρ x := by
      funext v
      cases v <;> rfl
    rw [hExtend]
    exact ih _

private def allVars {Δ : SortedCtx Sig} {W : Type}
    (hW : #W < lam') (ws : W → Sig.SortIdx)
    (φ : InfFormula Sig lam' (Δ.extend W ws)) :
    InfFormula Sig lam' Δ :=
  .not (.exists' hW ws (.not φ))

private theorem realize_allVars {Δ : SortedCtx Sig} {W : Type}
    {B : MultiStruc Sig} (hW : #W < lam') (ws : W → Sig.SortIdx)
    (φ : InfFormula Sig lam' (Δ.extend W ws)) (ρ : Assignment Δ B) :
    (allVars hW ws φ).Realize ρ ↔
      ∀ x : ∀ w, B.carrier (ws w), φ.Realize (extendAssignment ρ x) := by
  classical
  simp only [allVars, InfFormula.Realize.eq_3, realize_exists, not_exists, not_not]

private def totality (f : Sig.Op) (hf : #(Sig.opArity f) < lam') (hUnit : #PUnit.{1} < lam') :
    InfSentence (relationalSignature Sig) lam' :=
  allVars hf (Sig.opArgSort f) <|
    .exists' hUnit (fun _ ↦ Sig.opResSort f) <|
      graphAtom f (fun i ↦ ⟨.inl (.inr i), rfl⟩) ⟨.inr PUnit.unit, rfl⟩

private def functionalitySorts (f : Sig.Op) : Sig.opArity f ⊕ Bool → Sig.SortIdx :=
  Sum.elim (Sig.opArgSort f) (fun _ ↦ Sig.opResSort f)

private def functionality (f : Sig.Op) (hf : #(Sig.opArity f ⊕ Bool) < lam')
    (hBool : #Bool < lam') : InfSentence (relationalSignature Sig) lam' :=
  allVars hf (functionalitySorts f) <|
    let x i := ⟨Sum.inr (Sum.inl i), rfl⟩
    let y b := ⟨Sum.inr (Sum.inr b), rfl⟩
    .not (both hBool (both hBool (graphAtom f x (y false)) (graphAtom f x (y true)))
      (.not (.eq (y false).term (y true).term)))

set_option backward.isDefEq.respectTransparency false in
private theorem models_totality (B : MultiStruc (relationalSignature Sig))
    (f : Sig.Op) (hf : #(Sig.opArity f) < lam') (hUnit : #PUnit.{1} < lam') :
    (totality f hf hUnit).Models B ↔ ∀ x, ∃ y, graph B f x y := by
  simp only [InfSentence.Models, totality, realize_allVars, realize_exists, realize_graphAtom]
  change (∀ x, ∃ vals : PUnit → B.carrier (Sig.opResSort f), graph B f x (vals PUnit.unit)) ↔ _
  exact forall_congr' fun _ ↦
    ⟨fun ⟨vals, h⟩ ↦ ⟨vals PUnit.unit, h⟩, fun ⟨y, h⟩ ↦ ⟨fun _ ↦ y, h⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem models_functionality (B : MultiStruc (relationalSignature Sig))
    (f : Sig.Op) (hf : #(Sig.opArity f ⊕ Bool) < lam') (hBool : #Bool < lam') :
    (functionality f hf hBool).Models B ↔
      ∀ x y z, graph B f x y → graph B f x z → y = z := by
  classical
  simp only [InfSentence.Models, functionality, realize_allVars, InfFormula.Realize.eq_3,
    realize_both, realize_graphAtom, InfFormula.Realize.eq_1, SortedVar.eval_term,
    not_and, not_not]
  change (∀ vals : ∀ j, B.carrier (functionalitySorts (Sig := Sig) f j),
      (graph B f (fun i ↦ vals (.inl i)) (vals (.inr false)) ∧
        graph B f (fun i ↦ vals (.inl i)) (vals (.inr true))) →
      vals (.inr false) = vals (.inr true)) ↔ _
  constructor
  · intro h x y z hy hz
    let vals (j : Sig.opArity f ⊕ Bool) : B.carrier (functionalitySorts (Sig := Sig) f j) :=
      match j with
      | .inl i => x i
      | .inr false => y
      | .inr true => z
    exact h vals ⟨hy, hz⟩
  · intro h vals ⟨hy, hz⟩
    exact h _ _ _ hy hz

end Translation

private noncomputable def recoverStructure {Sig : MultiSignature.{0}}
    (B : MultiStruc (relationalSignature Sig)) (total : ∀ f x, ∃ y, graph B f x y) :
    MultiStruc Sig where
  carrier := B.carrier
  interpOp f x := Classical.choose (total f x)
  interpRel r x := B.interpRel (.inl r) x

private theorem relationalize_recover {Sig : MultiSignature.{0}}
    (B : MultiStruc (relationalSignature Sig)) (total : ∀ f x, ∃ y, graph B f x y)
    (unique : ∀ f x y z, graph B f x y → graph B f x z → y = z) :
    relationalize (recoverStructure B total) = B := by
  have hop : (relationalize (recoverStructure B total)).interpOp = B.interpOp :=
    funext fun f ↦ PEmpty.elim f
  have hrel : (relationalize (recoverStructure B total)).interpRel = B.interpRel := by
    funext r args
    cases r with
    | inl r => rfl
    | inr f =>
      let x i := args (.inl i)
      let y := args (.inr PUnit.unit)
      have hargs : args = withOutput x y := by
        funext j
        cases j with
        | inl i => rfl
        | inr j => cases j; rfl
      rw [hargs]
      change (Classical.choose (total f x) = y) = graph B f x y
      apply propext
      have h := Classical.choose_spec (total f x)
      exact ⟨fun e ↦ e ▸ h, unique f x _ y h⟩
  cases B with
  | mk carrier _ _ => exact congrArg₂ (MultiStruc.mk carrier) hop hrel

private def relationalizeHom {Sig : MultiSignature.{0}} {A B : MultiStruc Sig}
    (m : MultiHom A B) : MultiHom (relationalize A) (relationalize B) where
  toFun := m.toFun
  map_op f := PEmpty.elim f
  map_rel r x h := by
    cases r with
    | inl r => exact m.map_rel r x h
    | inr f =>
      change A.interpOp f (fun i ↦ x (.inl i)) = x (.inr PUnit.unit) at h
      exact (m.map_op f (fun i ↦ x (.inl i))).symm.trans
        (congrArg (m.toFun (Sig.opResSort f)) h)

private def recoverHom {Sig : MultiSignature.{0}} {A B : MultiStruc Sig}
    (m : MultiHom (relationalize A) (relationalize B)) : MultiHom A B where
  toFun := m.toFun
  map_op f x := by
    have h := m.map_rel (.inr f) (withOutput x (A.interpOp f x)) rfl
    exact h.symm
  map_rel r x h := m.map_rel (.inl r) x h

private def relationalizeFunctor (Sig : MultiSignature.{0}) :
    MultiStruc Sig ⥤ MultiStruc (relationalSignature Sig) where
  obj := relationalize
  map := relationalizeHom
  map_id _ := by apply MultiHom.ext; rfl
  map_comp _ _ := by apply MultiHom.ext; rfl

/-- Stage 1A (Relationalization):
Any small multi-sorted signature `Sig` and small `L_{lam, lam}(Sig)`-theory `T` can be
translated into a purely relational signature `Sig'` (with all relation arities `< lam'`)
and a small `L_{lam', lam'}(Sig')`-theory `T'` whose full subcategory of models is
equivalent to that of `T`. -/
theorem exists_relational_equiv
    (Sig : MultiSignature.{0})
    (lam : Cardinal.{0}) [Fact lam.IsRegular]
    (ι : Type 0) (T : ι → InfSentence Sig lam) :
    ∃ (Sig' : MultiSignature.{0}) (_ : IsPurelyRelational Sig')
      (lam' : Cardinal.{0}) (_ : Fact lam'.IsRegular)
      (_ : ∀ r : Sig'.Rel, Cardinal.mk (Sig'.relArity r) < lam')
      (ι' : Type 0) (T' : ι' → InfSentence Sig' lam'),
      Nonempty (
        (ObjectProperty.FullSubcategory (fun A : MultiStruc Sig ↦ ∀ i : ι, (T i).Models A)) ≌
        (ObjectProperty.FullSubcategory (fun B : MultiStruc Sig' ↦ ∀ j : ι', (T' j).Models B))) := by
  let arities := ⨆ r : (relationalSignature Sig).Rel, #((relationalSignature Sig).relArity r)
  let bound := max (max lam ℵ₀) (Order.succ arities)
  let lam' := Order.succ bound
  have hInf : ℵ₀ ≤ bound := (le_max_right lam ℵ₀).trans (le_max_left _ _)
  have hInf' : ℵ₀ < lam' := hInf.trans_lt (Order.lt_succ bound)
  have hLam : lam ≤ lam' := (le_max_left lam ℵ₀).trans
    ((le_max_left (max lam ℵ₀) (Order.succ arities)).trans (Order.le_succ bound))
  have hArityBound : Order.succ arities < lam' :=
    (le_max_right (max lam ℵ₀) _).trans_lt (Order.lt_succ bound)
  have hArity (r : (relationalSignature Sig).Rel) :
      #((relationalSignature Sig).relArity r) < lam' :=
    (le_ciSup Cardinal.bddAbove_of_small r).trans_lt
      ((Order.lt_succ arities).trans hArityBound)
  have hBool : #Bool < lam' := by
    rw [Cardinal.mk_bool]
    exact natCast_lt_aleph0.trans hInf'
  have hUnit : #PUnit.{1} < lam' := by
    rw [Cardinal.mk_punit]
    exact one_lt_aleph0.trans hInf'
  have hFunctionality (f : Sig.Op) : #(Sig.opArity f ⊕ Bool) < lam' := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hInf'.le (opArity_lt hArity f) hBool
  let T' : ι ⊕ (Sig.Op ⊕ Sig.Op) → InfSentence (relationalSignature Sig) lam'
    | .inl i => translate hArity hBool hUnit hLam (T i)
    | .inr (.inl f) => totality f (opArity_lt hArity f) hUnit
    | .inr (.inr f) => functionality f (hFunctionality f) hBool
  refine ⟨relationalSignature Sig, inferInstanceAs (IsEmpty PEmpty), lam',
    ⟨Cardinal.isRegular_succ hInf⟩, hArity, _, T', ?_⟩
  let P : ObjectProperty (MultiStruc Sig) := fun A ↦ ∀ i, (T i).Models A
  let Q : ObjectProperty (MultiStruc (relationalSignature Sig)) := fun B ↦ ∀ j, (T' j).Models B
  let F : P.FullSubcategory ⥤ Q.FullSubcategory :=
    Q.lift (P.ι ⋙ relationalizeFunctor Sig) (by
      intro A j
      rcases j with i | (f | f)
      · exact (realize_translate hArity hBool hUnit hLam A.obj (T i) _).2 (A.property i)
      · exact (models_totality (relationalize A.obj) f _ _).2 fun x ↦ ⟨_, (graph_relationalize A.obj f x _).2 rfl⟩
      · exact (models_functionality (relationalize A.obj) f _ _).2
          fun x y z hy hz ↦
            ((graph_relationalize A.obj f x y).1 hy).symm.trans
              ((graph_relationalize A.obj f x z).1 hz))
  let hF : F.FullyFaithful :=
    { preimage m := ObjectProperty.homMk (recoverHom m.hom)
      map_preimage _ := by apply ObjectProperty.hom_ext; apply MultiHom.ext; rfl
      preimage_map _ := by apply ObjectProperty.hom_ext; apply MultiHom.ext; rfl }
  have hSurj : Function.Surjective F.obj := by
    intro B
    have total (f : Sig.Op) :=
      (models_totality B.obj f (opArity_lt hArity f) hUnit).1 (B.property (.inr (.inl f)))
    have unique (f : Sig.Op) :=
      (models_functionality B.obj f (hFunctionality f) hBool).1 (B.property (.inr (.inr f)))
    let A := recoverStructure B.obj total
    have hB : relationalize A = B.obj := relationalize_recover B.obj total unique
    have hA : P A := by
      intro i
      apply (realize_translate hArity hBool hUnit hLam A (T i) _).1
      change (T' (.inl i)).Models (relationalize A)
      rw [hB]
      exact B.property (.inl i)
    refine ⟨⟨A, hA⟩, ?_⟩
    exact ObjectProperty.FullSubcategory.ext hB
  let : F.IsEquivalence :=
    ⟨hF.faithful, hF.full, F.essSurj_of_surj hSurj⟩
  exact ⟨F.asEquivalence⟩

end LPAC.Problem13Main
