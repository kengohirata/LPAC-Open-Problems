import LPAC.Solutions.Problem13.ReducedPower
import Mathlib.Order.Filter.Map

open CategoryTheory CategoryTheory.Limits Cardinal LPAC.Defs

namespace LPAC.Problem13

open Set Ordinal

noncomputable section

private abbrev Ctx (G : Type) [SmallCategory G] := SortedCtx (presheafSignature G)
private abbrev Tuple {G : Type} [SmallCategory G] (P : Gᵒᵖ ⥤ Type) (Γ : Ctx G) :=
  Assignment Γ (presheafToStruc P)

section RankedTypes

variable {G : Type} [SmallCategory G] {χ : Cardinal}

private def qr {Γ : Ctx G} (φ : InfFormula (presheafSignature G) χ Γ) : Ordinal.{0} := by
  induction φ with
  | eq | rel => exact 0
  | not _ rank => exact rank
  | or _ _ ranks => exact ⨆ i, ranks i
  | exists' _ _ _ rank => exact Order.succ rank

private theorem sum_small [Fact χ.IsRegular] {V W : Type}
    (hV : #V < χ) (hW : #W < χ) : #(V ⊕ W) < χ := by
  rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
  exact Cardinal.add_lt_of_lt (Fact.out : χ.IsRegular).aleph0_le hV hW

private def shapeEmbedding {V : Type} (h : #V < χ) : V ↪ χ.out :=
  Classical.choice ((Cardinal.le_def V χ.out).mp (by simpa only [Cardinal.mk_out] using h.le))

private def shapeIndex {V : Type} (h : #V < χ) : Set.range (shapeEmbedding h) ≃ V :=
  (Equiv.ofInjective _ (shapeEmbedding h).injective).symm

private def shapeOf {V : Type} (h : #V < χ) (sort : V → G) : Shape G χ :=
  ⟨⟨Set.range (shapeEmbedding h), fun k ↦ sort (shapeIndex h k)⟩,
    (Cardinal.mk_congr (shapeIndex h)).trans_lt h⟩

private def Shape.append [Fact χ.IsRegular] (s t : Shape G χ) : Shape G χ :=
  shapeOf (sum_small s.2 t.2) (Sum.elim s.1.2 t.1.2)

private def appendIndex [Fact χ.IsRegular] (s t : Shape G χ) :
    (Shape.append s t).1.1 ≃ s.1.1 ⊕ t.1.1 :=
  shapeIndex (sum_small s.2 t.2)

private def joinTuple [Fact χ.IsRegular] {P : Gᵒᵖ ⥤ Type} {s t : Shape G χ}
    (a : PresheafTuple P s) (b : PresheafTuple P t) : PresheafTuple P (Shape.append s t) :=
  fun k ↦ (show ∀ j : s.1.1 ⊕ t.1.1, P.obj (Opposite.op (Sum.elim s.1.2 t.1.2 j)) from
    fun | .inl i => a i | .inr i => b i) (appendIndex s t k)

/-- An atomic equality is specified by two variables and restrictions to a common sort. -/
private structure AtomicEq (G : Type) [SmallCategory G] (χ : Cardinal) (s : Shape G χ) where
  g : G
  left : s.1.1
  right : s.1.1
  p : g ⟶ s.1.2 left
  q : g ⟶ s.1.2 right

private def atomicType {s : Shape G χ} (P : Gᵒᵖ ⥤ Type)
    (a : PresheafTuple P s) : Set (AtomicEq G χ s) :=
  {e | P.map e.p.op (a e.left) = P.map e.q.op (a e.right)}

private def rankBelow {β : Ordinal.{0}} (x : β.ToType) : Ordinal.{0} :=
  Ordinal.typein (α := β.ToType) (· < ·) x

private theorem rankBelow_lt {β : Ordinal.{0}} (x : β.ToType) : rankBelow x < β :=
  Ordinal.typein_lt_self x

private theorem exists_rankBelow {γ β : Ordinal.{0}} (h : γ < β) :
    ∃ x : β.ToType, rankBelow x = γ := by
  have h' : γ < Ordinal.type ((· < ·) : β.ToType → β.ToType → Prop) := by
    rwa [Ordinal.type_toType]
  exact ⟨Ordinal.enum (α := β.ToType) (· < ·) ⟨γ, h'⟩, Ordinal.typein_enum _ h'⟩

variable [Fact χ.IsRegular]

/-- The atomic diagram and the possible extensions at every smaller rank, all in `Type 0`. -/
private def TypeSet (G : Type) [SmallCategory G] (χ : Cardinal) [Fact χ.IsRegular] :
    Ordinal.{0} → Shape G χ → Type 0 :=
  WellFounded.fix Ordinal.lt_wf fun β smaller s ↦
    Set (AtomicEq G χ s) ×
      (∀ (x : β.ToType) (t : Shape G χ), Set (smaller (rankBelow x) (rankBelow_lt x) (Shape.append s t)))

private theorem typeSet_eq (β : Ordinal.{0}) (s : Shape G χ) :
    TypeSet G χ β s = (Set (AtomicEq G χ s) ×
      (∀ (x : β.ToType) (t : Shape G χ), Set (TypeSet G χ (rankBelow x) (Shape.append s t)))) := by
  unfold TypeSet
  rw [WellFounded.fix_eq]

private def typeComponents (β : Ordinal.{0}) (s : Shape G χ) :
    TypeSet G χ β s ≃ (Set (AtomicEq G χ s) ×
      (∀ (x : β.ToType) (t : Shape G χ), Set (TypeSet G χ (rankBelow x) (Shape.append s t)))) :=
  Equiv.cast (typeSet_eq β s)

private def tp (P : Gᵒᵖ ⥤ Type) :
    ∀ (β : Ordinal.{0}) (s : Shape G χ), PresheafTuple P s → TypeSet G χ β s :=
  WellFounded.fix Ordinal.lt_wf fun β smaller s a ↦
    (typeComponents β s).symm
      ⟨atomicType P a, fun x t ↦ Set.range fun b : PresheafTuple P t ↦
        smaller (rankBelow x) (rankBelow_lt x) (Shape.append s t) (joinTuple a b)⟩

private theorem tp_components (P : Gᵒᵖ ⥤ Type) (β : Ordinal.{0}) (s : Shape G χ)
    (a : PresheafTuple P s) :
    typeComponents β s (tp P β s a) =
      ⟨atomicType P a, fun x t ↦ Set.range fun b : PresheafTuple P t ↦
        tp P (rankBelow x) (Shape.append s t) (joinTuple a b)⟩ := by
  unfold tp
  rw [WellFounded.fix_eq, Equiv.apply_symm_apply]

private theorem atomicType_eq {A B : Gᵒᵖ ⥤ Type} {β : Ordinal.{0}} {s : Shape G χ}
    {a : PresheafTuple A s} {b : PresheafTuple B s} (h : tp A β s a = tp B β s b) :
    atomicType A a = atomicType B b := by
  have he := congrArg (typeComponents β s) h
  rw [tp_components, tp_components] at he
  exact congrArg Prod.fst he

private theorem tp_match {A B : Gᵒᵖ ⥤ Type} {β γ : Ordinal.{0}} {s t : Shape G χ}
    {a : PresheafTuple A s} {b : PresheafTuple B s} (h : tp A β s a = tp B β s b)
    (hγ : γ < β) (c : PresheafTuple A t) :
    ∃ d : PresheafTuple B t,
      tp A γ (Shape.append s t) (joinTuple a c) = tp B γ (Shape.append s t) (joinTuple b d) := by
  obtain ⟨x, rfl⟩ := exists_rankBelow hγ
  have he := congrArg (typeComponents β s) h
  rw [tp_components, tp_components] at he
  have he := congrArg (fun u ↦ u.2 x t) he
  dsimp only at he
  have hm : tp A (rankBelow x) (Shape.append s t) (joinTuple a c) ∈
      Set.range (fun d : PresheafTuple B t ↦ tp B (rankBelow x) (Shape.append s t) (joinTuple b d)) := by
    rw [← he]
    exact Set.mem_range_self c
  obtain ⟨d, hd⟩ := hm
  exact ⟨d, hd.symm⟩

private theorem tp_eq_of_le {A B : Gᵒᵖ ⥤ Type} {β γ : Ordinal.{0}} {s : Shape G χ}
    {a : PresheafTuple A s} {b : PresheafTuple B s}
    (h : tp A β s a = tp B β s b) (hγ : γ ≤ β) : tp A γ s a = tp B γ s b := by
  apply (typeComponents γ s).injective
  rw [tp_components, tp_components]
  refine Prod.ext (atomicType_eq h) ?_
  funext x t
  obtain ⟨y, hy⟩ := exists_rankBelow ((rankBelow_lt x).trans_le hγ)
  have he := congrArg (typeComponents β s) h
  rw [tp_components, tp_components] at he
  have hsets := congrArg (fun u ↦ u.2 y t) he
  dsimp only at hsets
  let agree (δ : Ordinal.{0}) : Prop :=
    Set.range (fun c : PresheafTuple A t ↦ tp A δ (Shape.append s t) (joinTuple a c)) =
    Set.range (fun d : PresheafTuple B t ↦ tp B δ (Shape.append s t) (joinTuple b d))
  exact Eq.mp (congrArg agree hy) hsets

end RankedTypes

section Comparison

variable {G : Type} [SmallCategory G] {χ : Cardinal} [Fact χ.IsRegular]

/-- A context is interpreted by reading designated coordinates of a small shape. -/
private structure ContextCode (Γ : Ctx G) (s : Shape G χ) where
  index : Γ.Var → s.1.1
  sort_eq : ∀ v, s.1.2 (index v) = Γ.sortOf v

private def transport (P : Gᵒᵖ ⥤ Type) {g h : G} (e : g = h)
    (x : P.obj (Opposite.op g)) : P.obj (Opposite.op h) :=
  cast (congrArg (fun k ↦ P.obj (Opposite.op k)) e) x

private theorem transport_trans (P : Gᵒᵖ ⥤ Type) {f g h : G}
    (e : f = g) (e' : g = h) (x : P.obj (Opposite.op f)) :
    transport P e' (transport P e x) = transport P (e.trans e') x := by
  subst g h
  rfl

private theorem transport_coordinate (P : Gᵒᵖ ⥤ Type) {V : Type} {sort : V → G}
    (a : ∀ v, P.obj (Opposite.op (sort v))) {u v : V} (e : u = v) :
    transport P (congrArg sort e) (a u) = a v := by
  subst v
  rfl

private def ContextCode.read {Γ : Ctx G} {s : Shape G χ} (code : ContextCode Γ s)
    {P : Gᵒᵖ ⥤ Type} (a : PresheafTuple P s) : Tuple P Γ :=
  fun v ↦ transport P (code.sort_eq v) (a (code.index v))

private def contextCode {Γ : Ctx G} (h : #Γ.Var < χ) :
    ContextCode Γ (shapeOf h Γ.sortOf) where
  index := (shapeIndex h).symm
  sort_eq v := congrArg Γ.sortOf ((shapeIndex h).apply_symm_apply v)

private def codeTuple {Γ : Ctx G} (h : #Γ.Var < χ) {P : Gᵒᵖ ⥤ Type} (a : Tuple P Γ) :
    PresheafTuple P (shapeOf h Γ.sortOf) :=
  fun k ↦ a (shapeIndex h k)

omit [Fact χ.IsRegular] in
private theorem read_codeTuple {Γ : Ctx G} (h : #Γ.Var < χ) {P : Gᵒᵖ ⥤ Type}
    (a : Tuple P Γ) (v : Γ.Var) :
    (contextCode h).read (codeTuple h a) v = a v :=
  transport_coordinate P a ((shapeIndex h).apply_symm_apply v)

private def ContextCode.extend {Γ : Ctx G} {s t : Shape G χ} {W : Type} {ws : W → (presheafSignature G).SortIdx}
    (code : ContextCode Γ s) (extra : ContextCode (⟨W, ws⟩ : Ctx G) t) :
    ContextCode (Γ.extend W ws) (Shape.append s t) where
  index v := (appendIndex s t).symm (Sum.map code.index extra.index v)
  sort_eq v :=
    (congrArg (Sum.elim s.1.2 t.1.2)
      ((appendIndex s t).apply_symm_apply (Sum.map code.index extra.index v))).trans
      (by cases v with | inl k => exact code.sort_eq k | inr k => exact extra.sort_eq k)

private theorem read_joinTuple {Γ : Ctx G} {s t : Shape G χ} {W : Type} {ws : W → (presheafSignature G).SortIdx}
    (code : ContextCode Γ s) (extra : ContextCode (⟨W, ws⟩ : Ctx G) t)
    {P : Gᵒᵖ ⥤ Type} (a : PresheafTuple P s) (b : PresheafTuple P t)
    (v : Γ.Var ⊕ W) :
    (code.extend extra).read (joinTuple a b) v =
      (match v with | .inl k => code.read a k | .inr k => extra.read b k) := by
  unfold ContextCode.read ContextCode.extend
  simp only
  let u := Sum.map code.index extra.index v
  let e := (appendIndex s t).apply_symm_apply u
  let f := Sum.elim s.1.2 t.1.2
  let values : ∀ j, P.obj (Opposite.op (f j)) := fun | .inl k => a k | .inr k => b k
  have hsort : f u = (Γ.extend W ws).sortOf v := by
    cases v with | inl k => exact code.sort_eq k | inr k => exact extra.sort_eq k
  change transport P ((congrArg f e).trans hsort) (values _) = _
  calc
    _ = transport P hsort (transport P (congrArg f e) (values _)) :=
      (transport_trans P (congrArg f e) hsort _).symm
    _ = transport P hsort (values u) := congrArg (transport P hsort) (transport_coordinate P values e)
    _ = _ := by cases v <;> rfl

/-- Functoriality reduces each presheaf term to one restriction of one variable. -/
private theorem eval_restriction {Γ : Ctx G} {g : (presheafSignature G).SortIdx}
    (t : MultiTerm (presheafSignature G) Γ g) :
    ∃ (v : Γ.Var) (p : (show G from g) ⟶ Γ.sortOf v), ∀ (P : Gᵒᵖ ⥤ Type) (a : Tuple P Γ),
      t.eval a = P.map p.op (a v) := by
  induction t with
  | var v =>
      exact ⟨v, 𝟙 _, fun P a ↦ (ConcreteCategory.congr_hom (P.map_id _) (a v)).symm⟩
  | app f ts ih =>
      obtain ⟨g, h, p⟩ := f
      obtain ⟨v, q, hq⟩ := ih PUnit.unit
      refine ⟨v, p ≫ q, fun P a ↦ ?_⟩
      change P.map p.op ((ts PUnit.unit).eval a) = P.map (q.op ≫ p.op) (a v)
      rw [hq P a]
      exact (ConcreteCategory.congr_hom (P.map_comp q.op p.op) (a v)).symm

private theorem map_transport (P : Gᵒᵖ ⥤ Type) {g h k : G}
    (e : h = k) (p : g ⟶ k) (a : P.obj (Opposite.op h)) :
    P.map p.op (transport P e a) = P.map (p ≫ eqToHom e.symm).op a := by
  subst k
  simp [transport]

variable {I : Type} {F : Filter I} {A B : I → Gᵒᵖ ⥤ Type} {X Y : Set I}

private def classOn {U : I → Type} (hX : X ∈ F) (a : ∀ i : X, U i.1) : ReducedProdType F U :=
  Quotient.mk _ ⟨X, hX, a⟩

private theorem classOn_restrict {U : I → Type} (hX : X ∈ F) (hY : Y ∈ F)
    (hYX : Y ⊆ X) (a : ∀ i : X, U i.1) :
    classOn hY (fun i ↦ a ⟨i.1, hYX i.2⟩) = classOn hX a :=
  Quotient.sound (Filter.mem_of_superset hY fun _ hi ↦ ⟨hi, hYX hi, rfl⟩)

private theorem classOn_eq_iff {U : I → Type} (hX : X ∈ F) (a b : ∀ i : X, U i.1) :
    classOn hX a = classOn hX b ↔ {i : I | ∃ h : i ∈ X, a ⟨i, h⟩ = b ⟨i, h⟩} ∈ F := by
  constructor
  · intro h
    exact Filter.mem_of_superset (Quotient.exact h) fun _ ⟨hi, _, he⟩ ↦ ⟨hi, he⟩
  · intro h
    exact Quotient.sound (Filter.mem_of_superset h fun _ ⟨hi, he⟩ ↦ ⟨hi, hi, he⟩)

private def tupleOn {Γ : Ctx G} {s : Shape G χ} (code : ContextCode Γ s)
    (hX : X ∈ F) (a : ∀ i : X, PresheafTuple (A i.1) s) :
    Tuple (reducedProdPresheaf F A) Γ :=
  fun v ↦ classOn hX (fun i ↦ code.read (a i) v)

omit [Fact χ.IsRegular] in
private theorem atomic_compare {Γ : Ctx G} {s : Shape G χ} (code : ContextCode Γ s)
    (hX : X ∈ F) (a : ∀ i : X, PresheafTuple (A i.1) s)
    (b : ∀ i : X, PresheafTuple (B i.1) s)
    (h : ∀ i, atomicType (A i.1) (a i) = atomicType (B i.1) (b i))
    {g : G} (t u : MultiTerm (presheafSignature G) Γ g) :
    (InfFormula.eq (χ := χ) t u).Realize (tupleOn code hX a) ↔
      (InfFormula.eq (χ := χ) t u).Realize (tupleOn code hX b) := by
  obtain ⟨v, p, hp⟩ := eval_restriction t
  obtain ⟨w, q, hq⟩ := eval_restriction u
  let e : AtomicEq G χ s :=
    ⟨g, code.index v, code.index w, p ≫ eqToHom (code.sort_eq v).symm,
      q ≫ eqToHom (code.sort_eq w).symm⟩
  have compare {C : I → Gᵒᵖ ⥤ Type} (c : ∀ i : X, PresheafTuple (C i.1) s) :
      (InfFormula.eq (χ := χ) t u).Realize (tupleOn code hX c) ↔
        {i : I | ∃ hi : i ∈ X, e ∈ atomicType (C i) (c ⟨i, hi⟩)} ∈ F := by
    change t.eval (tupleOn code hX c) = u.eval (tupleOn code hX c) ↔ _
    rw [hp, hq]
    change classOn (U := fun i ↦ (C i).obj (Opposite.op g)) hX
        (fun i ↦ (C i.1).map p.op (code.read (c i) v)) =
      classOn hX (fun i ↦ (C i.1).map q.op (code.read (c i) w)) ↔ _
    rw [classOn_eq_iff]
    apply Iff.of_eq
    congr 1
    ext i
    refine exists_congr fun hi ↦ ?_
    exact Iff.of_eq (congrArg₂ Eq
      (map_transport (C i) (code.sort_eq v) p (c ⟨i, hi⟩ (code.index v)))
      (map_transport (C i) (code.sort_eq w) q (c ⟨i, hi⟩ (code.index w))))
  rw [compare a, compare b]
  apply Iff.of_eq
  congr 1
  ext i
  exact exists_congr fun hi ↦ by rw [h ⟨i, hi⟩]

private def appendAssignment {P : Gᵒᵖ ⥤ Type} {Γ : Ctx G} {W : Type} {ws : W → (presheafSignature G).SortIdx}
    (a : Tuple P Γ) (b : Tuple P (⟨W, ws⟩ : Ctx G)) : Tuple P (Γ.extend W ws) :=
  fun | .inl v => a v | .inr w => b w

private theorem tupleOn_join {Γ : Ctx G} {s t : Shape G χ} {W : Type} {ws : W → (presheafSignature G).SortIdx}
    (code : ContextCode Γ s) (extra : ContextCode (⟨W, ws⟩ : Ctx G) t)
    (hX : X ∈ F) (hY : Y ∈ F) (hYX : Y ⊆ X)
    (a : ∀ i : X, PresheafTuple (A i.1) s) (c : ∀ i : Y, PresheafTuple (A i.1) t) :
    tupleOn (code.extend extra) hY (fun i ↦ joinTuple (a ⟨i.1, hYX i.2⟩) (c i)) =
      appendAssignment (tupleOn code hX a) (tupleOn extra hY c) := by
  funext v
  cases v with
  | inl v =>
      unfold tupleOn appendAssignment
      simp only [read_joinTuple]
      exact classOn_restrict (U := fun i ↦ (A i).obj (Opposite.op (Γ.sortOf v)))
        hX hY hYX (fun i ↦ code.read (a i) v)
  | inr w =>
      unfold tupleOn appendAssignment
      simp only [read_joinTuple]
      rfl

omit [Fact χ.IsRegular] in
private theorem realize_exists' {P : Gᵒᵖ ⥤ Type} {Γ : Ctx G} {W : Type} {ws : W → (presheafSignature G).SortIdx}
    (hW : #W < χ) (ψ : InfFormula (presheafSignature G) χ (Γ.extend W ws)) (a : Tuple P Γ) :
    (InfFormula.exists' hW ws ψ).Realize a ↔ ∃ b, ψ.Realize (appendAssignment a b) := by
  rw [InfFormula.Realize.eq_5 Γ a W hW ws ψ]
  refine exists_congr fun b ↦ Iff.of_eq (congrArg (fun v ↦ ψ.Realize v) ?_)
  funext x
  cases x <;> rfl

/-- Formula comparison on a common filter-large domain. Each tuple represents an
assignment by taking the partial-section class of every coordinate on that domain. -/
private theorem realize_compare {Γ : Ctx G} (φ : InfFormula (presheafSignature G) χ Γ)
    (hF : IsFilterComplete χ F) :
    ∀ {β : Ordinal.{0}} {s : Shape G χ} {X : Set I} {A B : I → Gᵒᵖ ⥤ Type}
      (code : ContextCode Γ s) (hX : X ∈ F)
      (a : ∀ i : X, PresheafTuple (A i.1) s) (b : ∀ i : X, PresheafTuple (B i.1) s),
      qr φ ≤ β → (∀ i, tp (A i.1) β s (a i) = tp (B i.1) β s (b i)) →
      (φ.Realize (tupleOn code hX a) ↔ φ.Realize (tupleOn code hX b)) := by
  induction φ with
  | eq t u =>
      intro β s X A B code hX a b _ h
      exact atomic_compare code hX a b (fun i ↦ atomicType_eq (h i)) t u
  | rel r _ => exact PEmpty.elim r
  | not ψ ih =>
      intro β s X A B code hX a b hβ h
      exact not_congr (ih code hX a b (show qr ψ ≤ β from hβ) h)
  | or hW ψ ih =>
      intro β s X A B code hX a b hβ h
      rw [InfFormula.Realize.eq_4, InfFormula.Realize.eq_4]
      exact exists_congr fun i ↦ ih i code hX a b ((Ordinal.le_iSup (fun j ↦ qr (ψ j)) i).trans hβ) h
  | @exists' Γ W hW ws ψ ih =>
      intro β s X A B code hX a b hβ h
      have hγ : qr ψ < β := (Order.lt_succ (qr ψ)).trans_le hβ
      rw [realize_exists', realize_exists']
      let extra := contextCode (Γ := (⟨W, ws⟩ : Ctx G)) hW
      have transfer {C E : I → Gᵒᵖ ⥤ Type}
          (c : ∀ i : X, PresheafTuple (C i.1) s) (e : ∀ i : X, PresheafTuple (E i.1) s)
          (he : ∀ i, tp (C i.1) β s (c i) = tp (E i.1) β s (e i))
          (witness : Tuple (reducedProdPresheaf F C) (⟨W, ws⟩ : Ctx G))
          (hw : ψ.Realize (appendAssignment (tupleOn code hX c) witness)) :
          ∃ w, ψ.Realize (appendAssignment (tupleOn code hX e) w) := by
        classical
        choose sections hsections using fun w ↦ Quotient.exists_rep (witness w)
        let Y := X ∩ ⋂ w, (sections w).dom
        have hY : Y ∈ F := Filter.inter_mem hX (hF W hW _ fun w ↦ (sections w).dom_mem)
        have hYX : Y ⊆ X := Set.inter_subset_left
        let values (i : Y) : Tuple (C i.1) (⟨W, ws⟩ : Ctx G) :=
          fun w ↦ (sections w).val ⟨i.1, Set.mem_iInter.mp i.2.2 w⟩
        choose matched hmatch using fun i : Y ↦
          tp_match (he ⟨i.1, hYX i.2⟩) hγ (codeTuple hW (values i))
        have hwitness : tupleOn extra hY (fun i ↦ codeTuple hW (values i)) = witness := by
          funext w
          unfold tupleOn
          change classOn hY (fun i ↦ (contextCode hW).read (codeTuple hW (values i)) w) = witness w
          simp only [read_codeTuple]
          rw [← hsections w]
          exact Quotient.sound (Filter.mem_of_superset hY fun i hi ↦ ⟨hi,
            Set.mem_iInter.mp hi.2 w, rfl⟩)
        have compared := ih (code.extend extra) hY
          (fun i ↦ joinTuple (c ⟨i.1, hYX i.2⟩) (codeTuple hW (values i)))
          (fun i ↦ joinTuple (e ⟨i.1, hYX i.2⟩) (matched i)) le_rfl hmatch
        rw [tupleOn_join code extra hX hY hYX, tupleOn_join code extra hX hY hYX,
          hwitness] at compared
        exact ⟨_, compared.mp hw⟩
      exact ⟨fun ⟨w, hw⟩ ↦ transfer a b h w hw,
        fun ⟨w, hw⟩ ↦ transfer b a (fun i ↦ (h i).symm) w hw⟩

end Comparison

section Partition

variable {I T : Type} {κ : Cardinal} {F : Filter I} (p : I → T)

private abbrev Cell (t : T) := {i : I // p i = t}
private abbrev Nonnull (F : Filter I) := {t : T // {i : I | p i = t}ᶜ ∉ F}
private abbrev trace (F : Filter I) (t : T) : Filter (Cell p t) :=
  Filter.comap Subtype.val F

private theorem trace_neBot (t : Nonnull p F) : (trace p F t.1).NeBot := by
  apply Filter.comap_neBot
  intro U hU
  by_contra h
  exact t.2 (Filter.mem_of_superset hU fun i hi he ↦ h ⟨⟨i, he⟩, hi⟩)

private theorem trace_complete (hF : IsFilterComplete κ F) (t : T) :
    IsFilterComplete κ (trace p F t) := by
  classical
  intro W hW sets hsets
  choose U hU hsub using fun w ↦ Filter.mem_comap.mp (hsets w)
  exact Filter.mem_comap.mpr ⟨⋂ w, U w, hF W hW U hU, fun i hi ↦
    Set.mem_iInter.mpr fun w ↦ hsub w (Set.mem_iInter.mp hi w)⟩

/-- Large subsets of the nonnull cells glue to a large subset of the whole index set. -/
private theorem union_trace_mem (hF : IsFilterComplete κ F) (hT : #T < κ)
    (Y : ∀ t : Nonnull p F, Set (Cell p t.1)) (hY : ∀ t, Y t ∈ trace p F t.1) :
    (⋃ t : Nonnull p F, Subtype.val '' Y t) ∈ F := by
  classical
  let U (t : T) : Set I := if h : {i : I | p i = t}ᶜ ∉ F then
    {i | ∀ j : Cell p t, j.1 = i → j ∈ Y ⟨t, h⟩}
    else {i | p i = t}ᶜ
  have hU (t : T) : U t ∈ F := by
    unfold U
    split
    · next h => exact Filter.mem_comap'.mp (hY ⟨t, h⟩)
    · next h => exact not_not.mp h
  refine Filter.mem_of_superset (hF T hT U hU) fun i hi ↦ ?_
  have hm := Set.mem_iInter.mp hi (p i)
  by_cases hn : {j : I | p j = p i}ᶜ ∉ F
  · refine Set.mem_iUnion.mpr ⟨⟨p i, hn⟩, ⟨⟨i, rfl⟩, ?_, rfl⟩⟩
    exact (show ∀ j : Cell p (p i), j.1 = i → j ∈ Y ⟨p i, hn⟩ from
      by simpa only [U, dite_eq_left hn, Set.mem_ofPred_eq] using hm) ⟨i, rfl⟩ rfl
  · have hm' : i ∈ {j : I | p j = p i}ᶜ := by simpa only [U, dite_eq_right hn] using hm
    exact (hm' rfl).elim

private def restrictSection {X : I → Type} (t : T) (s : FilterPartialSection F X) :
    FilterPartialSection (trace p F t) (fun j ↦ X j.1) :=
  ⟨Subtype.val ⁻¹' s.dom, Filter.preimage_mem_comap s.dom_mem, fun j ↦ s.val ⟨j.1.1, j.2⟩⟩

private def restrictClass {X : I → Type} (t : T) :
    ReducedProdType F X → ReducedProdType (trace p F t) (fun j ↦ X j.1) :=
  Quotient.lift (fun s ↦ Quotient.mk _ (restrictSection p t s)) fun _ _ h ↦
    Quotient.sound (Filter.preimage_mem_comap h)

private theorem restrictClasses_bijective {X : I → Type} (hF : IsFilterComplete κ F) (hT : #T < κ) :
    Function.Bijective (fun z : ReducedProdType F X ↦
      fun t : Nonnull p F ↦ restrictClass p t.1 z) := by
  classical
  constructor
  · intro a b h
    induction a using Quotient.inductionOn with | _ a =>
      induction b using Quotient.inductionOn with | _ b =>
        apply Quotient.sound
        let E : Set I := {i | ∃ (ha : i ∈ a.dom) (hb : i ∈ b.dom),
          a.val ⟨i, ha⟩ = b.val ⟨i, hb⟩}
        change E ∈ F
        have hE (t : Nonnull p F) : Subtype.val ⁻¹' E ∈ trace p F t.1 :=
          Quotient.exact (congrFun h t)
        exact Filter.mem_of_superset (union_trace_mem p hF hT _ hE) fun i hi ↦ by
          obtain ⟨t, j, hj, rfl⟩ := Set.mem_iUnion.mp hi
          exact hj
  · intro b
    choose sections hsections using fun t ↦ Quotient.exists_rep (b t)
    let U : Set I := ⋃ t : Nonnull p F, Subtype.val '' (sections t).dom
    have hU : U ∈ F := union_trace_mem p hF hT _ (fun t ↦ (sections t).dom_mem)
    have sources (i : U) : ∃ t : Nonnull p F, ∃ j : (sections t).dom, j.1.1 = i.1 := by
      obtain ⟨t, j, hj, he⟩ := Set.mem_iUnion.mp i.2
      exact ⟨t, ⟨j, hj⟩, he⟩
    let glued (i : U) : X i.1 := let source := (sources i).choose_spec
      cast (congrArg X source.choose_spec) ((sections (sources i).choose).val source.choose)
    have glue_eq (t : Nonnull p F) (j : (sections t).dom)
        (i : U) (he : j.1.1 = i.1) : glued i = cast (congrArg X he) ((sections t).val j) := by
      let u := (sources i).choose
      let k := (sources i).choose_spec.choose
      have hk : k.1.1 = i.1 := (sources i).choose_spec.choose_spec
      change cast (congrArg X hk) ((sections u).val k) = _
      have e : k.1.1 = j.1.1 := hk.trans he.symm
      have hut : u = t := Subtype.ext (k.1.2.symm.trans ((congrArg p e).trans j.1.2))
      subst t
      have hkj : k = j := Subtype.ext (Subtype.ext e)
      subst j
      rfl
    refine ⟨Quotient.mk _ ⟨U, hU, glued⟩, ?_⟩
    funext t
    change Quotient.mk _ (restrictSection p t.1 ⟨U, hU, glued⟩) = b t
    rw [← hsections t]
    apply Quotient.sound
    refine Filter.mem_of_superset (sections t).dom_mem fun j hj ↦ ?_
    have hjU : j.1 ∈ U := Set.mem_iUnion.mpr ⟨t, j, hj, rfl⟩
    exact ⟨hjU, hj, glue_eq t ⟨j, hj⟩ ⟨j.1, hjU⟩ rfl⟩

variable {G : Type} [SmallCategory G] (A : I → Gᵒᵖ ⥤ Type)

private def traceFactor (t : Nonnull p F) : Gᵒᵖ ⥤ Type :=
  reducedProdPresheaf (trace p F t.1) (fun j ↦ A j.1)

private def presheafProduct (P : T → Gᵒᵖ ⥤ Type) : Gᵒᵖ ⥤ Type where
  obj g := ∀ t, (P t).obj g
  map f := TypeCat.ofHom fun z t ↦ (P t).map f (z t)
  map_id _ := by ext z t; simp
  map_comp _ _ := by ext z t; simp

private def presheafProductFan {P : T → Gᵒᵖ ⥤ Type} : Fan P :=
  Fan.mk (presheafProduct P) fun t ↦ { app := fun _ ↦ TypeCat.ofHom fun z ↦ z t }

private def presheafProductIsLimit (P : T → Gᵒᵖ ⥤ Type) :
    IsLimit (presheafProductFan (P := P)) :=
  Fan.IsLimit.mk _ (fun s ↦
    { app := fun g ↦ TypeCat.ofHom fun z t ↦ (s.proj t).app g z
      naturality := by
        intro g h f
        ext z
        funext t
        exact ConcreteCategory.congr_hom ((s.proj t).naturality f) z })
    (by intros; rfl)
    (by
      intro s m hm
      ext g z
      funext t
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (hm t) g) z)

private def partitionIso (hF : IsFilterComplete κ F) (hT : #T < κ) :
    reducedProdPresheaf F A ≅ presheafProduct (traceFactor p (F := F) A) :=
  NatIso.ofComponents (fun g ↦ (Equiv.ofBijective _ (restrictClasses_bijective
    (X := fun i ↦ (A i).obj g) p hF hT)).toIso) (by
      intro g h f
      ext z
      funext t
      induction z using Quotient.inductionOn
      rfl)

end Partition

section Sentences

variable {G : Type} [SmallCategory G] {χ : Cardinal} [Fact χ.IsRegular]

private theorem empty_small : #(SortedCtx.empty (presheafSignature G)).Var < χ := by
  change #PEmpty.{1} < χ
  rw [Cardinal.mk_pempty]
  exact Cardinal.aleph0_pos.trans_le (Fact.out : χ.IsRegular).aleph0_le

private abbrev emptyShape (G : Type) [SmallCategory G] (χ : Cardinal) [Fact χ.IsRegular] :
    Shape G χ :=
  shapeOf (empty_small (G := G) (χ := χ)) (SortedCtx.empty (presheafSignature G)).sortOf

private def emptyTuple (P : Gᵒᵖ ⥤ Type) : PresheafTuple P (emptyShape G χ) :=
  codeTuple empty_small (fun v ↦ PEmpty.elim v)

private theorem sentence_compare {I : Type} {F : Filter I} (hF : IsFilterComplete χ F)
    {A B : I → Gᵒᵖ ⥤ Type} {β : Ordinal.{0}} (φ : InfSentence (presheafSignature G) χ)
    (hβ : qr φ ≤ β)
    (h : ∀ i, tp (A i) β (emptyShape G χ) (emptyTuple (A i)) =
      tp (B i) β (emptyShape G χ) (emptyTuple (B i))) :
    φ.Models (presheafToStruc (reducedProdPresheaf F A)) ↔
      φ.Models (presheafToStruc (reducedProdPresheaf F B)) := by
  have hcmp := realize_compare φ hF (contextCode empty_small) Filter.univ_mem
    (X := Set.univ) (fun i ↦ emptyTuple (A i.1)) (fun i ↦ emptyTuple (B i.1)) hβ (fun i ↦ h i.1)
  have empty_eq {P : Gᵒᵖ ⥤ Type} (a : Tuple P (SortedCtx.empty (presheafSignature G))) :
      a = fun v ↦ PEmpty.elim v :=
    funext fun v ↦ PEmpty.elim v
  rw [empty_eq (tupleOn _ _ _), empty_eq (tupleOn _ _ _)] at hcmp
  exact hcmp

end Sentences

/-- Stage 3 (`Lemmas XIII.5.1–5.3` & `Corollary XIII.5.4` in `latex/chapters/13.tex`):
Using ranked back-and-forth types `tp_β` in `Type 0`, Feferman–Vaught comparison on
`χ`-complete reduced products, and filter trace partitions, there exists a uniform regular
cardinal `κ > χ` such that every proper `κ`-complete reduced product of a family in `D`
belongs to `D`. -/
theorem exists_uniform_reducedProd_bound
    (G : Type 0) [SmallCategory G]
    (D : ObjectProperty (Gᵒᵖ ⥤ Type 0))
    [D.IsClosedUnderIsomorphisms]
    (hB1 : ∀ (J : Type 0) [SmallCategory J], D.IsClosedUnderLimitsOfShape J)
    (χ : Cardinal.{0}) [Fact χ.IsRegular]
    (ι : Type 0) (S : ι → InfSentence (presheafSignature G) χ)
    (hB2 : ∀ P : Gᵒᵖ ⥤ Type 0, D P ↔ ∀ i : ι, (S i).Models (presheafToStruc P)) :
    ∃ (κ : Cardinal.{0}) (_ : Fact κ.IsRegular),
      χ < κ ∧
      ∀ (I : Type 0) [Nonempty I] (A : I → (Gᵒᵖ ⥤ Type 0)),
        (∀ i, D (A i)) →
        ∀ (F : Filter I) [F.NeBot],
          IsFilterComplete κ F →
          D (reducedProdPresheaf F A) := by
  classical
  let α : Ordinal.{0} := ⨆ i, qr (S i)
  let T := TypeSet G χ α (emptyShape G χ)
  let typeOf (P : Gᵒᵖ ⥤ Type) : T := tp P α (emptyShape G χ) (emptyTuple P)
  let Realized := {t : T // ∃ P : Gᵒᵖ ⥤ Type, D P ∧ typeOf P = t}
  let rep (t : Realized) : Gᵒᵖ ⥤ Type := t.2.choose
  have rep_mem (t : Realized) : D (rep t) := t.2.choose_spec.1
  have rep_type (t : Realized) : typeOf (rep t) = t.1 := t.2.choose_spec.2
  let bound (t : Realized) : Cardinal.{0} :=
    (reduced_power_mem G D hB1 χ ι S hB2 (rep t) (rep_mem t)).choose
  let μ : Cardinal.{0} := max χ (max #T (⨆ t, bound t))
  let κ := Order.succ μ
  have hχμ : χ ≤ μ := le_max_left _ _
  have hχκ : χ < κ := hχμ.trans_lt (Order.lt_succ μ)
  have hTκ : #T < κ := ((le_max_left _ _).trans (le_max_right χ _)).trans_lt (Order.lt_succ μ)
  have hbound (t : Realized) : bound t ≤ κ :=
    (le_ciSup Cardinal.bddAbove_of_small t).trans
      (((le_max_right #T _).trans (le_max_right χ _)).trans (Order.le_succ μ))
  refine ⟨κ, ⟨Cardinal.isRegular_succ ((Fact.out : χ.IsRegular).aleph0_le.trans hχμ)⟩,
    hχκ, ?_⟩
  intro I _ A hA F _ hF
  let p (i : I) := typeOf (A i)
  have factor_mem (t : Nonnull p F) : D (traceFactor p A t) := by
    let : (trace p F t.1).NeBot := trace_neBot p t
    let : Nonempty (Cell p t.1) := Filter.nonempty_of_neBot (trace p F t.1)
    have realized : ∃ P : Gᵒᵖ ⥤ Type, D P ∧ typeOf P = t.1 := by
      obtain ⟨j⟩ := ‹Nonempty (Cell p t.1)›
      exact ⟨A j.1, hA j.1, j.2⟩
    let r : Realized := ⟨t.1, realized⟩
    have ht := trace_complete p hF t.1
    have hpower : D (reducedProdPresheaf (trace p F t.1) (fun _ ↦ rep r)) :=
      (reduced_power_mem G D hB1 χ ι S hB2 (rep r) (rep_mem r)).choose_spec _ _
        (fun W hW ↦ ht W (hW.trans_le (hbound r)))
    apply (hB2 _).mpr
    intro i
    have cmp := sentence_compare (F := trace p F t.1)
      (fun W hW ↦ ht W (hW.trans hχκ)) (A := fun j ↦ A j.1) (B := fun _ ↦ rep r)
      (β := α) (S i) (Ordinal.le_iSup (fun k ↦ qr (S k)) i)
      (fun j ↦ j.2.trans (rep_type r).symm)
    exact cmp.mpr ((hB2 _).mp hpower i)
  let := hB1 (Discrete (Nonnull p F))
  have hprod : D (presheafProduct (traceFactor p (F := F) A)) :=
    D.prop_of_isLimit (presheafProductIsLimit _) (fun t ↦ factor_mem t.as)
  exact D.prop_of_iso (partitionIso p A hF hTκ).symm hprod

end

end LPAC.Problem13
