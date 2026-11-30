import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Opposites
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.SetTheory.Cardinal.Order

/-!
# Multi-sorted infinitary first-order logic `L_{χ,χ}(Σ)`

Defines multi-sorted signatures (allowing operations and relations of arbitrary small arity),
their category of structures and homomorphisms (allowing empty sorts), the presheaf signature
`Σ_G` of a small category `G`, and `L_{χ,χ}(Σ)`-formulas and satisfaction.

Reference: Adámek–Rosický, *Locally Presentable and Accessible Categories*, Chapter 5, and
`latex/chapters/13.tex`.
-/

universe u

namespace LPAC.Defs

open CategoryTheory Cardinal

/-- A multi-sorted signature with operation and relation symbols of small arities. -/
structure MultiSignature : Type (u + 1) where
  SortIdx : Type u
  Op : Type u
  opArity : Op → Type u
  opArgSort : ∀ f : Op, opArity f → SortIdx
  opResSort : Op → SortIdx
  Rel : Type u
  relArity : Rel → Type u
  relArgSort : ∀ r : Rel, relArity r → SortIdx

/-- A structure for a multi-sorted signature `Sig` (empty sorts are permitted). -/
structure MultiStruc (Sig : MultiSignature.{u}) : Type (u + 1) where
  carrier : Sig.SortIdx → Type u
  interpOp : ∀ (f : Sig.Op), (∀ i : Sig.opArity f, carrier (Sig.opArgSort f i)) → carrier (Sig.opResSort f)
  interpRel : ∀ (r : Sig.Rel), (∀ i : Sig.relArity r, carrier (Sig.relArgSort r i)) → Prop

/-- A homomorphism of `Sig`-structures commutes with operations and preserves relations forward. -/
@[ext]
structure MultiHom {Sig : MultiSignature.{u}} (A B : MultiStruc Sig) : Type u where
  toFun : ∀ s : Sig.SortIdx, A.carrier s → B.carrier s
  map_op : ∀ (f : Sig.Op) (x : ∀ i : Sig.opArity f, A.carrier (Sig.opArgSort f i)),
    toFun (Sig.opResSort f) (A.interpOp f x) = B.interpOp f (fun i ↦ toFun (Sig.opArgSort f i) (x i))
  map_rel : ∀ (r : Sig.Rel) (x : ∀ i : Sig.relArity r, A.carrier (Sig.relArgSort r i)),
    A.interpRel r x → B.interpRel r (fun i ↦ toFun (Sig.relArgSort r i) (x i))

instance (Sig : MultiSignature.{u}) : Category.{u} (MultiStruc Sig) where
  Hom := MultiHom
  id A :=
    { toFun := fun _ x ↦ x
      map_op := fun _ _ ↦ rfl
      map_rel := fun _ _ h ↦ h }
  comp f g :=
    { toFun := fun s x ↦ g.toFun s (f.toFun s x)
      map_op := fun op x ↦ by rw [f.map_op, g.map_op]
      map_rel := fun r x h ↦ g.map_rel r _ (f.map_rel r x h) }
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

/-- A sorted variable context for `Sig`. -/
structure SortedCtx (Sig : MultiSignature.{u}) : Type (u + 1) where
  Var : Type u
  sortOf : Var → Sig.SortIdx

/-- Extending a variable context by a fresh block of variables. -/
def SortedCtx.extend {Sig : MultiSignature.{u}} (Γ : SortedCtx Sig)
    (W : Type u) (ws : W → Sig.SortIdx) : SortedCtx Sig where
  Var := Γ.Var ⊕ W
  sortOf := Sum.elim Γ.sortOf ws

/-- The empty variable context (for sentences). -/
def SortedCtx.empty (Sig : MultiSignature.{u}) : SortedCtx Sig where
  Var := PEmpty
  sortOf := PEmpty.elim

/-- Terms of sort `s` in variable context `Γ`. -/
inductive MultiTerm (Sig : MultiSignature.{u}) (Γ : SortedCtx Sig) : Sig.SortIdx → Type (u + 1)
  | var (v : Γ.Var) : MultiTerm Sig Γ (Γ.sortOf v)
  | app (f : Sig.Op) (args : ∀ i : Sig.opArity f, MultiTerm Sig Γ (Sig.opArgSort f i)) :
      MultiTerm Sig Γ (Sig.opResSort f)

/-- A variable assignment from context `Γ` into structure `A`. -/
def Assignment {Sig : MultiSignature.{u}} (Γ : SortedCtx Sig) (A : MultiStruc Sig) : Type u :=
  ∀ v : Γ.Var, A.carrier (Γ.sortOf v)

/-- Evaluation of a term under an assignment. -/
def MultiTerm.eval {Sig : MultiSignature.{u}} {Γ : SortedCtx Sig} {A : MultiStruc Sig}
    (ρ : Assignment Γ A) : {s : Sig.SortIdx} → MultiTerm Sig Γ s → A.carrier s
  | _, .var v => ρ v
  | _, .app f args => A.interpOp f (fun i ↦ (args i).eval ρ)

/-- `L_{χ,χ}(Sig)`-formulas in variable context `Γ`:
atomic equalities and relations, negation, `< χ`-ary disjunctions, and `< χ`-ary
simultaneous existential quantification. -/
inductive InfFormula (Sig : MultiSignature.{u}) (χ : Cardinal.{u}) :
    SortedCtx Sig → Type (u + 1)
  | eq {Γ : SortedCtx Sig} {s : Sig.SortIdx} (t₁ t₂ : MultiTerm Sig Γ s) : InfFormula Sig χ Γ
  | rel {Γ : SortedCtx Sig} (r : Sig.Rel)
      (args : ∀ i : Sig.relArity r, MultiTerm Sig Γ (Sig.relArgSort r i)) : InfFormula Sig χ Γ
  | not {Γ : SortedCtx Sig} (φ : InfFormula Sig χ Γ) : InfFormula Sig χ Γ
  | or {Γ : SortedCtx Sig} {ι : Type u} (hι : Cardinal.mk ι < χ)
      (φ : ι → InfFormula Sig χ Γ) : InfFormula Sig χ Γ
  | exists' {Γ : SortedCtx Sig} {W : Type u} (hW : Cardinal.mk W < χ)
      (ws : W → Sig.SortIdx) (φ : InfFormula Sig χ (Γ.extend W ws)) : InfFormula Sig χ Γ

/-- An `L_{χ,χ}(Sig)`-sentence is a formula in the empty variable context. -/
abbrev InfSentence (Sig : MultiSignature.{u}) (χ : Cardinal.{u}) : Type (u + 1) :=
  InfFormula Sig χ (SortedCtx.empty Sig)

/-- Satisfaction of an `L_{χ,χ}(Sig)`-formula in a structure `A` under assignment `ρ`. -/
def InfFormula.Realize {Sig : MultiSignature.{u}} {χ : Cardinal.{u}} {A : MultiStruc Sig} :
    {Γ : SortedCtx Sig} → InfFormula Sig χ Γ → Assignment Γ A → Prop
  | _, .eq t₁ t₂, ρ => t₁.eval ρ = t₂.eval ρ
  | _, .rel r args, ρ => A.interpRel r (fun i ↦ (args i).eval ρ)
  | _, .not φ, ρ => ¬ φ.Realize ρ
  | _, .or _ φ, ρ => ∃ i, (φ i).Realize ρ
  | _, .exists' _ ws φ, ρ =>
      ∃ (vals : ∀ w, A.carrier (ws w)),
        φ.Realize (fun x ↦ match x with | Sum.inl v => ρ v | Sum.inr w => vals w)

/-- Satisfaction of a sentence in `A`. -/
def InfSentence.Models {Sig : MultiSignature.{u}} {χ : Cardinal.{u}}
    (A : MultiStruc Sig) (φ : InfSentence Sig χ) : Prop :=
  φ.Realize (A := A) (fun v ↦ PEmpty.elim v)

/-- The purely operational presheaf signature `Σ_G` of a small category `G`:
sorts are objects of `G`, and unary operations are morphisms `p : a ⟶ b` acting as
restriction `p* : P(b) → P(a)`. -/
def presheafSignature (G : Type u) [SmallCategory G] : MultiSignature.{u} where
  SortIdx := G
  Op := Σ (a b : G), (a ⟶ b)
  opArity _ := PUnit
  opArgSort f _ := f.2.1
  opResSort f := f.1
  Rel := PEmpty
  relArity := PEmpty.elim
  relArgSort r := PEmpty.elim r

/-- View a presheaf `P : Gᵒᵖ ⥤ Type u` as a `Σ_G`-structure. -/
def presheafToStruc {G : Type u} [SmallCategory G] (P : Gᵒᵖ ⥤ Type u) :
    MultiStruc (presheafSignature G) where
  carrier a := P.obj (Opposite.op a)
  interpOp f x := P.map f.2.2.op (x PUnit.unit)
  interpRel r := PEmpty.elim r

end LPAC.Defs
