import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.CategoryTheory.Limits.Yoneda
import Mathlib.CategoryTheory.EssentialImage
import Mathlib.CategoryTheory.Limits.Preserves.Limits
import LPAC.Defs.InfinitaryLogic
import LPAC.Solutions.Problem13
import LPAC.Solutions.Problem13.Relationalize

open CategoryTheory CategoryTheory.Limits Cardinal LPAC.Defs

namespace LPAC.Problem13Main

noncomputable section

open Opposite

section ElementarySubstructures

variable {Sig : MultiSignature.{0}} {χ : Cardinal} [Fact χ.IsRegular]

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

private def inducedSub (hRel : IsPurelyRelational Sig) (B : MultiStruc Sig)
    (M : Carrier B) : MultiStruc Sig where
  carrier s := M s
  interpOp f := hRel.false f |>.elim
  interpRel r a := B.interpRel r (fun i ↦ (a i).1)

private def inducedInclusion (hRel : IsPurelyRelational Sig) (B : MultiStruc Sig)
    (M : Carrier B) : MultiHom (inducedSub hRel B M) B where
  toFun _ := Subtype.val
  map_op f := hRel.false f |>.elim
  map_rel _ _ := id

private theorem eval_induced (hRel : IsPurelyRelational Sig) {B : MultiStruc Sig}
    {M : Carrier B} {Γ : SortedCtx Sig} (a : Subtuple M Γ) {g : Sig.SortIdx}
    (t : MultiTerm Sig Γ g) :
    ((t.eval (A := inducedSub hRel B M) a : M g)).1 =
      t.eval (A := B) (fun x ↦ (a x).1) := by
  cases t with
  | var => rfl
  | app f _ => exact hRel.false f |>.elim

omit [Fact χ.IsRegular] in
private theorem realize_induced {B : MultiStruc Sig} {M : Carrier B}
    (hRel : IsPurelyRelational Sig) {Γ : SortedCtx Sig} (φ : InfFormula Sig χ Γ)
    (hφ : ∀ k : SubIdx φ, ClosedUnder M (skolemRule B (subformula φ k).2))
    (a : Subtuple M Γ) :
    φ.Realize (A := inducedSub hRel B M) a ↔
      φ.Realize (A := B) (fun x ↦ (a x).1) := by
  induction φ with
  | eq t u =>
      change t.eval (A := inducedSub hRel B M) a =
          u.eval (A := inducedSub hRel B M) a ↔
        t.eval (A := B) (fun x ↦ (a x).1) =
          u.eval (A := B) (fun x ↦ (a x).1)
      exact Subtype.val_injective.eq_iff.symm.trans
        (Iff.of_eq (congrArg₂ Eq (eval_induced hRel a t) (eval_induced hRel a u)))
  | rel r args =>
      change B.interpRel r (fun i ↦ ((args i).eval (A := inducedSub hRel B M) a).1) ↔
        B.interpRel r (fun i ↦ (args i).eval (A := B) (fun x ↦ (a x).1))
      exact Iff.of_eq (congrArg (B.interpRel r) (funext fun i ↦ eval_induced hRel a (args i)))
  | not ψ ih => exact (ih (fun k ↦ hφ (some k)) a).not
  | or h ψ ih => exact exists_congr fun i ↦ ih i (fun k ↦ hφ (some ⟨i, k⟩)) a
  | @exists' Γ W hW ws ψ ih =>
      refine (realize_exists (B := inducedSub hRel B M) hW ψ a).trans
        (Iff.trans ?_ (realize_exists (B := B) hW ψ (fun x ↦ (a x).1)).symm)
      have body := fun (b : ∀ w, M (ws w)) ↦
        ih (fun k ↦ hφ (some k)) (appendTuple (B := inducedSub hRel B M) (ws := ws) a b)
      have append_coe (b : ∀ w, M (ws w)) :
          (fun x ↦ (appendTuple (B := inducedSub hRel B M) (ws := ws) a b x).1) =
            appendTuple (B := B) (fun x ↦ (a x).1) (fun w ↦ (b w).1) := by
        funext x
        cases x <;> rfl
      constructor
      · rintro ⟨b, hb⟩
        exact ⟨fun w ↦ (b w).1, append_coe b ▸ (body b).mp hb⟩
      · intro hex
        let b : ∀ w, M (ws w) := fun w ↦ ⟨hex.choose w, hφ none a hex w⟩
        exact ⟨b, (body b).mpr (append_coe b ▸ hex.choose_spec)⟩

omit [Fact χ.IsRegular] in
private theorem realize_induced_subformula (hRel : IsPurelyRelational Sig)
    {B : MultiStruc Sig} {M : Carrier B} {Γ : SortedCtx Sig} (φ : InfFormula Sig χ Γ)
    (hφ : ∀ k : SubIdx φ, ClosedUnder M (skolemRule B (subformula φ k).2))
    (k : SubIdx φ) (a : Subtuple M (subformula φ k).1) :
    (subformula φ k).2.Realize (A := inducedSub hRel B M) a ↔
      (subformula φ k).2.Realize (A := B) (fun v ↦ (a v).1) := by
  induction φ with
  | eq | rel => exact realize_induced hRel _ hφ a
  | not ψ ih =>
    cases k with
    | none => exact realize_induced hRel _ hφ a
    | some j => exact ih (fun k ↦ hφ (some k)) j a
  | or h ψ ih =>
    cases k with
    | none => exact realize_induced hRel _ hφ a
    | some j => exact ih j.1 (fun k ↦ hφ (some ⟨j.1, k⟩)) j.2 a
  | exists' h ws ψ ih =>
    cases k with
    | none => exact realize_induced hRel _ hφ a
    | some j => exact ih (fun k ↦ hφ (some k)) j a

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

private abbrev FragmentIdx {ι : Type} (T : ι → InfSentence Sig χ) :=
  Σ i, SubIdx (T i)

private def closureBase {ι : Type} (T : ι → InfSentence Sig χ) : Cardinal :=
  max χ (max #Sig.SortIdx (max #Sig.Rel #(FragmentIdx T)))

/-- Lemma XIII.2.1: close the seed under witnesses for the existential subformulas. -/
private theorem exists_elementary_induced (hRel : IsPurelyRelational Sig)
    {ι : Type} (T : ι → InfSentence Sig χ) (B : MultiStruc Sig)
    (seed : Carrier B) (hseed : ∀ s, #(seed s) ≤ 2 ^ closureBase T) :
    ∃ M : Carrier B, (∀ s, seed s ⊆ M s) ∧ (∀ s, #(M s) ≤ 2 ^ closureBase T) ∧
      (∀ i, (T i).Models (inducedSub hRel B M) ↔ (T i).Models B) ∧
      (∀ i (k : SubIdx (T i)) (a : Subtuple M (subformula (T i) k).1),
        (subformula (T i) k).2.Realize (A := inducedSub hRel B M) a ↔
          (subformula (T i) k).2.Realize (A := B) (fun v ↦ (a v).1)) := by
  let ν := closureBase T
  have hχ : χ ≤ ν := le_max_left _ _
  have hν := (Fact.out : χ.IsRegular).aleph0_le.trans hχ
  have hR : #(FragmentIdx T) ≤ ν := by simp [ν, closureBase, le_max_iff]
  let rules : FragmentIdx T → ClosureRule B := fun r ↦ skolemRule B (subformula (T r.1) r.2).2
  have hin (r : FragmentIdx T) : #(rules r).input.Var < χ := by
    dsimp only [rules]
    rw [skolemRule_input]
    exact subformula_small (T r.1) empty_small r.2
  have hout (r : FragmentIdx T) : #(rules r).output.Var < χ := skolemRule_output_small _ _
  let M := closureStages rules seed χ.ord
  have hM (r : FragmentIdx T) : ClosedUnder M (rules r) :=
    closureStages_closed rules seed hin r
  refine ⟨M, fun s ↦ ?_, stages_small rules seed hν hχ hR hin hout hseed _ le_rfl, (fun i ↦ ?_),
    fun i ↦ realize_induced_subformula hRel (T i) (fun k ↦ hM ⟨i, k⟩)⟩
  · change seed s ⊆ closureStages rules seed χ.ord s
    simpa only [closureStages_zero] using stages_mono rules seed s (a := 0) (b := χ.ord) bot_le
  · have h := realize_induced hRel (T i) (fun k ↦ hM ⟨i, k⟩) (fun x ↦ PEmpty.elim x)
    have heq : (fun x : (SortedCtx.empty Sig).Var ↦
        ((PEmpty.elim x : M ((SortedCtx.empty Sig).sortOf x))).1) =
        (fun x ↦ PEmpty.elim x) := by
      funext x
      exact PEmpty.elim x
    exact h.trans (Iff.of_eq (congrArg (fun a ↦ (T i).Realize a) heq))

end ElementarySubstructures

section SmallModels

variable {Sig : MultiSignature.{0}} {lam : Cardinal} {ι : Type}
variable (hRel : IsPurelyRelational Sig) (T : ι → InfSentence Sig lam)

private abbrev ModProp : ObjectProperty (MultiStruc Sig) :=
  fun B ↦ ∀ i, (T i).Models B

private abbrev μ : Cardinal := 2 ^ closureBase T

private structure SmallStructure (Sig : MultiSignature.{0}) (U : Type) where
  carrier : Sig.SortIdx → Set U
  interpRel : ∀ r : Sig.Rel, (∀ i : Sig.relArity r, carrier (Sig.relArgSort r i)) → Prop

private abbrev SmallStructure.toStruc {U : Type} (g : SmallStructure Sig U) : MultiStruc Sig where
  carrier s := g.carrier s
  interpOp f := (hRel.false f).elim
  interpRel := g.interpRel

private abbrev SmallModel : Type :=
  {g : SmallStructure Sig (μ T).out // ModProp T (g.toStruc hRel)}

private abbrev model (g : SmallModel hRel T) : MultiStruc Sig := g.val.toStruc hRel

private instance : SmallCategory (SmallModel hRel T) where
  Hom g h := MultiHom (model hRel T g) (model hRel T h)
  id g := 𝟙 (model hRel T g)
  comp f g := (CategoryStruct.comp (obj := MultiStruc Sig) f g)
  id_comp f := Category.id_comp (obj := MultiStruc Sig) f
  comp_id f := Category.comp_id (obj := MultiStruc Sig) f
  assoc f g h := Category.assoc (obj := MultiStruc Sig) f g h

private def smallInclusion : SmallModel hRel T ⥤ (ModProp T).FullSubcategory where
  obj g := ⟨model hRel T g, g.property⟩
  map {g h} f := ObjectProperty.homMk (show MultiHom (model hRel T g) (model hRel T h) from f)
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem realize_equiv (A B : MultiStruc Sig)
    (e : ∀ s, A.carrier s ≃ B.carrier s)
    (ho : ∀ f a, B.interpOp f (fun i ↦ e (Sig.opArgSort f i) (a i)) =
      e (Sig.opResSort f) (A.interpOp f a))
    (he : ∀ r a, B.interpRel r (fun i ↦ e (Sig.relArgSort r i) (a i)) ↔ A.interpRel r a)
    {Γ : SortedCtx Sig} (φ : InfFormula Sig lam Γ) (a : Assignment Γ A) :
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

private theorem exists_smallModel_iso (A : (ModProp T).FullSubcategory)
    (hA : ∀ s, #(A.obj.carrier s) ≤ μ T) :
    ∃ g : SmallModel hRel T, Nonempty (model hRel T g ≅ A.obj) := by
  classical
  have emb (s : Sig.SortIdx) : A.obj.carrier s ↪ (μ T).out :=
    Classical.choice ((Cardinal.le_def _ _).mp (by simpa only [Cardinal.mk_out] using hA s))
  let e (s : Sig.SortIdx) : A.obj.carrier s ≃ Set.range (emb s) :=
    Equiv.ofInjective (emb s) (emb s).injective
  let g : SmallStructure Sig (μ T).out :=
    ⟨fun s ↦ Set.range (emb s), fun r a ↦ A.obj.interpRel r
      (fun i ↦ (e (Sig.relArgSort r i)).symm (a i))⟩
  have he (r) (a : ∀ i, A.obj.carrier (Sig.relArgSort r i)) :
      (g.toStruc hRel).interpRel r (fun i ↦ e _ (a i)) ↔ A.obj.interpRel r a := by
    change A.obj.interpRel r (fun i ↦ (e _).symm (e _ (a i))) ↔ _
    simp
  have hg : ModProp T (g.toStruc hRel) := fun i ↦ by
    have h := realize_equiv A.obj (g.toStruc hRel) e (fun f ↦ (hRel.false f).elim) he (T i) (fun v ↦ PEmpty.elim v)
    have heq : (fun v : (SortedCtx.empty Sig).Var ↦
        e ((SortedCtx.empty Sig).sortOf v) (PEmpty.elim v)) =
        (fun v ↦ PEmpty.elim v) := funext fun v ↦ PEmpty.elim v
    exact (heq ▸ h).mpr (A.property i)
  refine ⟨⟨g, hg⟩, ⟨{
    hom := { toFun := fun s ↦ (e s).symm
             map_op := fun f ↦ (hRel.false f).elim
             map_rel := fun _ _ h ↦ h }
    inv := { toFun := fun s a ↦ e s a
             map_op := fun f ↦ (hRel.false f).elim
             map_rel := fun r a ↦ (he r a).mpr }
    hom_inv_id := ?_
    inv_hom_id := ?_ }⟩⟩
  · apply MultiHom.ext
    funext s a
    exact (e s).apply_symm_apply a
  · apply MultiHom.ext
    funext s a
    exact (e s).symm_apply_apply a

private theorem mu_infinite [Fact lam.IsRegular] : ℵ₀ ≤ μ T :=
  ((Fact.out : lam.IsRegular).aleph0_le.trans (le_max_left _ _)).trans
    (Cardinal.cantor _).le

private theorem lam_le_mu : lam ≤ μ T :=
  (le_max_left _ _).trans (Cardinal.cantor _).le

private theorem smallModel_size (g : SmallModel hRel T) (s : Sig.SortIdx) :
    #((model hRel T g).carrier s) ≤ μ T := by
  change #(g.val.carrier s) ≤ _
  simpa only [Cardinal.mk_out] using Cardinal.mk_set_le (g.val.carrier s)

private abbrev multiComp {A B C : MultiStruc Sig} (f : MultiHom A B) (g : MultiHom B C) :
    MultiHom A C := CategoryStruct.comp (obj := MultiStruc Sig) f g

private structure Factor {K : Type} (X : (ModProp T).FullSubcategory)
    {g : K → SmallModel hRel T} (x : ∀ k, MultiHom (model hRel T (g k)) X.obj)
    (Z : Carrier X.obj) where
  h : SmallModel hRel T
  z : MultiHom (model hRel T h) X.obj
  p : ∀ k, g k ⟶ h
  fac : ∀ k, multiComp (p k) z = x k
  covers : ∀ s, Z s ⊆ Set.range (z.toFun s)
  injective : ∀ s, Function.Injective (z.toFun s)
  reflects : ∀ r a, X.obj.interpRel r (fun i ↦ z.toFun _ (a i)) →
    (model hRel T h).interpRel r a

/-- Lemma XIII.2.2: a small family factors through one induced submodel. -/
private theorem common_factor [Fact lam.IsRegular] {K : Type} (hK : #K ≤ μ T)
    (X : (ModProp T).FullSubcategory)
    {g : K → SmallModel hRel T} (x : ∀ k, MultiHom (model hRel T (g k)) X.obj)
    (Z : Carrier X.obj) (hZ : ∀ s, #(Z s) ≤ μ T) :
    Nonempty (Factor hRel T X x Z) := by
  let seed (s : Sig.SortIdx) := Z s ∪ ⋃ k, Set.range ((x k).toFun s)
  have hseed (s) : #(seed s) ≤ μ T :=
    (Cardinal.mk_union_le _ _).trans ((add_le_add (hZ s)
      (card_union_le (mu_infinite T) hK _ fun k ↦
        Cardinal.mk_range_le.trans (smallModel_size hRel T (g k) s))).trans_eq
      (Cardinal.add_eq_self (mu_infinite T)))
  obtain ⟨M, hM, hsize, hmodels, _⟩ := exists_elementary_induced hRel T X.obj seed hseed
  let Y : (ModProp T).FullSubcategory := ⟨inducedSub hRel X.obj M,
    fun i ↦ (hmodels i).mpr (X.property i)⟩
  obtain ⟨h, ⟨e⟩⟩ := exists_smallModel_iso hRel T Y hsize
  let incl : Y.obj ⟶ X.obj := inducedInclusion hRel X.obj M
  let z : model hRel T h ⟶ X.obj := multiComp e.hom incl
  have hhom (s) (a : (model hRel T h).carrier s) :
      e.inv.toFun s (e.hom.toFun s a) = a :=
    congrFun (congrFun (congrArg MultiHom.toFun e.hom_inv_id) s) a
  have hinv (s) (a : Y.obj.carrier s) :
      e.hom.toFun s (e.inv.toFun s a) = a :=
    congrFun (congrFun (congrArg MultiHom.toFun e.inv_hom_id) s) a
  let pre (k : K) : model hRel T (g k) ⟶ Y.obj :=
    { toFun := fun s a ↦ ⟨(x k).toFun s a, hM s (Or.inr (Set.mem_iUnion.mpr ⟨k, a, rfl⟩))⟩
      map_op := fun f ↦ (hRel.false f).elim
      map_rel := fun r a ha ↦ (x k).map_rel r a ha }
  refine ⟨⟨h, z, fun k ↦ multiComp (pre k) e.inv, ?_, ?_, ?_, ?_⟩⟩
  · intro k
    apply MultiHom.ext
    funext s a
    exact congrArg Subtype.val (hinv s (pre k |>.toFun s a))
  · intro s a ha
    let b : Y.obj.carrier s := ⟨a, hM s (Or.inl ha)⟩
    exact ⟨e.inv.toFun s b, congrArg Subtype.val (hinv s b)⟩
  · intro s a b hab
    have heq : e.hom.toFun s a = e.hom.toFun s b := Subtype.ext hab
    exact (hhom s a).symm.trans ((congrArg (e.inv.toFun s) heq).trans (hhom s b))
  · intro r a ha
    simpa only [hhom] using e.inv.map_rel r (fun i ↦ e.hom.toFun _ (a i)) ha

private abbrev EmptySeed (B : MultiStruc Sig) : Carrier B := fun _ ↦ ∅

private theorem empty_seed_size (B : MultiStruc Sig) (s : Sig.SortIdx) :
    #(EmptySeed B s) ≤ μ T := by simp

private abbrev Tag (s : Sig.SortIdx) : Type :=
  Σ g : SmallModel hRel T, (model hRel T g).carrier s

private abbrev nerveObj (X : MultiStruc Sig) : (SmallModel hRel T)ᵒᵖ ⥤ Type where
  obj g := MultiHom (model hRel T g.unop) X
  map {g h} p := TypeCat.ofHom fun x ↦
    multiComp (show MultiHom (model hRel T h.unop) (model hRel T g.unop) from p.unop) x
  map_id _ := rfl
  map_comp _ _ := rfl

private abbrev restrictedYoneda : (ModProp T).FullSubcategory ⥤
    ((SmallModel hRel T)ᵒᵖ ⥤ Type) where
  obj X := nerveObj hRel T X.obj
  map f := {
    app _ := TypeCat.ofHom (fun x ↦ multiComp x f.hom)
    naturality _ _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem restrictedYoneda_preservesLimits :
    PreservesLimitsOfSize.{0, 0} (restrictedYoneda hRel T) := by
  apply preservesLimits_of_evaluation
  intro g
  let C := (ModProp T).FullSubcategory
  let Y : C := (smallInclusion hRel T).obj g.unop
  let e : (restrictedYoneda hRel T ⋙ (evaluation _ Type).obj g) ≅ coyoneda.obj (op Y) :=
    NatIso.ofComponents (fun X ↦ {
      hom := TypeCat.ofHom (fun f ↦ ObjectProperty.homMk (X := Y) (Y := X) f)
      inv := TypeCat.ofHom (fun f ↦ f.hom)
      hom_inv_id := rfl
      inv_hom_id := rfl }) (by intros; rfl)
  exact preservesLimits_of_natIso e.symm

end SmallModels

section Representations

variable {Sig : MultiSignature.{0}} {lam : Cardinal} {ι : Type}
variable (hRel : IsPurelyRelational Sig) (T : ι → InfSentence Sig lam)

private abbrev ModelPresheaf := (SmallModel hRel T)ᵒᵖ ⥤ Type

private structure Rep (P : ModelPresheaf hRel T) (s : Sig.SortIdx) where
  tag : Tag hRel T s
  val : P.obj (op tag.1)

private abbrev Rep.eval {X : MultiStruc Sig} {s : Sig.SortIdx}
    (a : Rep hRel T (nerveObj hRel T X) s) : X.carrier s :=
  a.val.toFun s a.tag.2

private structure EqWitness {s : Sig.SortIdx} (a b : Tag hRel T s) where
  obj : SmallModel hRel T
  left : a.1 ⟶ obj
  right : b.1 ⟶ obj
  eq : (show MultiHom (model hRel T a.1) (model hRel T obj) from left).toFun s a.2 =
    (show MultiHom (model hRel T b.1) (model hRel T obj) from right).toFun s b.2

private structure RelWitness (r : Sig.Rel)
    (a : ∀ i : Sig.relArity r, Tag hRel T (Sig.relArgSort r i)) where
  obj : SmallModel hRel T
  arrow : ∀ i, (a i).1 ⟶ obj
  rel : (model hRel T obj).interpRel r (fun i ↦
    (show MultiHom (model hRel T (a i).1) (model hRel T obj) from arrow i).toFun _ (a i).2)

private def Rep.same {P : ModelPresheaf hRel T} {s : Sig.SortIdx}
    (a b : Rep hRel T P s) : Prop :=
  ∃ (w : EqWitness hRel T a.tag b.tag) (z : P.obj (op w.obj)),
    P.map w.left.op z = a.val ∧ P.map w.right.op z = b.val

private def Rep.related {P : ModelPresheaf hRel T} (r : Sig.Rel)
    (a : ∀ i : Sig.relArity r, Rep hRel T P (Sig.relArgSort r i)) : Prop :=
  ∃ (w : RelWitness hRel T r (fun i ↦ (a i).tag)) (z : P.obj (op w.obj)),
    ∀ i, P.map (w.arrow i).op z = (a i).val

private theorem Rep.same_refl {P : ModelPresheaf hRel T} {s : Sig.SortIdx}
    (a : Rep hRel T P s) : Rep.same hRel T a a := by
  refine ⟨⟨a.tag.1, 𝟙 _, 𝟙 _, rfl⟩, a.val, ?_, ?_⟩ <;> simp

private theorem Rep.same_symm {P : ModelPresheaf hRel T} {s : Sig.SortIdx}
    {a b : Rep hRel T P s} (h : Rep.same hRel T a b) : Rep.same hRel T b a := by
  obtain ⟨w, z, ha, hb⟩ := h
  exact ⟨⟨w.obj, w.right, w.left, w.eq.symm⟩, z, hb, ha⟩

private theorem Rep.eval_surjective [Fact lam.IsRegular] (X : (ModProp T).FullSubcategory)
    (s : Sig.SortIdx) :
    Function.Surjective (Rep.eval hRel T (X := X.obj) (s := s)) := by
  intro b
  classical
  let seed (t : Sig.SortIdx) : Set (X.obj.carrier t) :=
    if e : s = t then {e ▸ b} else ∅
  have hseed (t) : #(seed t) ≤ μ T := by
    dsimp only [seed]
    split <;> simp [Cardinal.one_le_iff_ne_zero, (Cardinal.aleph0_pos.trans_le (mu_infinite T)).ne']
  have hK : #PEmpty.{1} ≤ μ T := by simp
  obtain ⟨F⟩ := common_factor hRel T hK X (g := fun k ↦ PEmpty.elim k)
    (fun k ↦ PEmpty.elim k) seed hseed
  obtain ⟨c, hc⟩ := F.covers s (show b ∈ seed s by simp [seed])
  exact ⟨⟨⟨F.h, c⟩, F.z⟩, hc⟩

private theorem Rep.same_nerve [Fact lam.IsRegular] (X : (ModProp T).FullSubcategory)
    {s : Sig.SortIdx} (a b : Rep hRel T (nerveObj hRel T X.obj) s) :
    Rep.same hRel T a b ↔ Rep.eval hRel T a = Rep.eval hRel T b := by
  constructor
  · rintro ⟨w, z, ha, hb⟩
    have left := congrFun (congrFun (congrArg MultiHom.toFun ha) s) a.tag.2
    have right := congrFun (congrFun (congrArg MultiHom.toFun hb) s) b.tag.2
    exact left.symm.trans ((congrArg (z.toFun s) w.eq).trans right)
  · intro hab
    have hK : #Bool ≤ μ T := by
      rw [Cardinal.mk_bool]
      exact (Cardinal.natCast_lt_aleph0 (n := 2)).le.trans (mu_infinite T)
    let g (k : Bool) := if k then a.tag.1 else b.tag.1
    let x (k : Bool) : MultiHom (model hRel T (g k)) X.obj :=
      Bool.rec b.val a.val k
    obtain ⟨F⟩ := common_factor hRel T hK X x (EmptySeed X.obj) (empty_seed_size T X.obj)
    have ha : multiComp (F.p true) F.z = a.val := F.fac true
    have hb : multiComp (F.p false) F.z = b.val := F.fac false
    refine ⟨⟨F.h, F.p true, F.p false, ?_⟩, F.z, ha, hb⟩
    apply F.injective s
    exact (congrFun (congrFun (congrArg MultiHom.toFun ha) s) a.tag.2).trans
      (hab.trans (congrFun (congrFun (congrArg MultiHom.toFun hb) s) b.tag.2).symm)

private theorem Rep.related_nerve [Fact lam.IsRegular]
    (hArity : ∀ r : Sig.Rel, #(Sig.relArity r) < lam) (X : (ModProp T).FullSubcategory)
    (r : Sig.Rel) (a : ∀ i : Sig.relArity r, Rep hRel T (nerveObj hRel T X.obj) (Sig.relArgSort r i)) :
    Rep.related hRel T r a ↔ X.obj.interpRel r (fun i ↦ Rep.eval hRel T (a i)) := by
  constructor
  · rintro ⟨w, z, hz⟩
    have h := z.map_rel r _ w.rel
    convert h using 1
    funext i
    exact congrFun (congrFun (congrArg MultiHom.toFun (hz i).symm) _) (a i).tag.2
  · intro hr
    obtain ⟨F⟩ := common_factor hRel T ((hArity r).le.trans (lam_le_mu T)) X
      (fun i ↦ (a i).val) (EmptySeed X.obj) (empty_seed_size T X.obj)
    refine ⟨⟨F.h, F.p, F.reflects r _ ?_⟩, F.z, F.fac⟩
    convert hr using 1
    funext i
    exact congrFun (congrFun (congrArg MultiHom.toFun (F.fac i)) _) (a i).tag.2

private def Rep.map {P Q : ModelPresheaf hRel T} (η : P ⟶ Q) {s : Sig.SortIdx}
    (a : Rep hRel T P s) : Rep hRel T Q s :=
  ⟨a.tag, η.app (op a.tag.1) a.val⟩

private theorem Rep.map_same {P Q : ModelPresheaf hRel T} (η : P ⟶ Q) {s : Sig.SortIdx}
    {a b : Rep hRel T P s} (h : Rep.same hRel T a b) :
    Rep.same hRel T (Rep.map hRel T η a) (Rep.map hRel T η b) := by
  obtain ⟨w, z, ha, hb⟩ := h
  refine ⟨w, η.app (op w.obj) z, ?_, ?_⟩
  · exact (ConcreteCategory.congr_hom (η.naturality w.left.op) z).symm.trans
      (congrArg (η.app (op a.tag.1)) ha)
  · exact (ConcreteCategory.congr_hom (η.naturality w.right.op) z).symm.trans
      (congrArg (η.app (op b.tag.1)) hb)

private theorem Rep.map_related {P Q : ModelPresheaf hRel T} (η : P ⟶ Q)
    {r : Sig.Rel} {a : ∀ i : Sig.relArity r, Rep hRel T P (Sig.relArgSort r i)}
    (h : Rep.related hRel T r a) : Rep.related hRel T r (fun i ↦ Rep.map hRel T η (a i)) := by
  obtain ⟨w, z, hz⟩ := h
  refine ⟨w, η.app (op w.obj) z, fun i ↦ ?_⟩
  exact (ConcreteCategory.congr_hom (η.naturality (w.arrow i).op) z).symm.trans
    (congrArg (η.app (op (a i).tag.1)) (hz i))

private theorem restrictedYoneda_faithful [Fact lam.IsRegular] :
    (restrictedYoneda hRel T).Faithful where
  map_injective {X Y} {f g} h := by
    apply (ModProp T).ι.map_injective
    apply MultiHom.ext
    funext s a
    obtain ⟨b, rfl⟩ := Rep.eval_surjective hRel T X s a
    exact congrFun (congrFun (congrArg MultiHom.toFun
      (ConcreteCategory.congr_hom (NatTrans.congr_app h (op b.tag.1)) b.val)) s) b.tag.2

variable [Fact lam.IsRegular]

private abbrev chooseRep (X : (ModProp T).FullSubcategory) (s : Sig.SortIdx)
    (a : X.obj.carrier s) : Rep hRel T (nerveObj hRel T X.obj) s :=
  (Rep.eval_surjective hRel T X s a).choose

private theorem chooseRep_eval (X : (ModProp T).FullSubcategory) (s : Sig.SortIdx)
    (a : X.obj.carrier s) : Rep.eval hRel T (chooseRep hRel T X s a) = a :=
  (Rep.eval_surjective hRel T X s a).choose_spec

private theorem restrict_naturality_eval {X Y : (ModProp T).FullSubcategory}
    (η : (restrictedYoneda hRel T).obj X ⟶ (restrictedYoneda hRel T).obj Y)
    {s : Sig.SortIdx} (a b : Rep hRel T (nerveObj hRel T X.obj) s)
    (h : Rep.eval hRel T a = Rep.eval hRel T b) :
    Rep.eval hRel T (Rep.map hRel T η a) = Rep.eval hRel T (Rep.map hRel T η b) :=
  (Rep.same_nerve hRel T Y _ _).mp
    (Rep.map_same hRel T η ((Rep.same_nerve hRel T X a b).mpr h))

/-- Proposition XIII.2.3(1): recover a homomorphism from its action on tagged elements. -/
private theorem restrictedYoneda_full (hArity : ∀ r : Sig.Rel, #(Sig.relArity r) < lam) :
    (restrictedYoneda hRel T).Full where
  map_surjective {X Y} η := by
    let f : MultiHom X.obj Y.obj :=
      { toFun := fun s a ↦ Rep.eval hRel T (Rep.map hRel T η (chooseRep hRel T X s a))
        map_op := fun o ↦ (hRel.false o).elim
        map_rel := fun r a ha ↦ by
          let b (i : Sig.relArity r) := chooseRep hRel T X _ (a i)
          have hb := (Rep.related_nerve hRel T hArity X r b).mpr (by
            simpa only [b, chooseRep_eval] using ha)
          exact (Rep.related_nerve hRel T hArity Y r _).mp (Rep.map_related hRel T η hb) }
    refine ⟨ObjectProperty.homMk f, ?_⟩
    apply NatTrans.ext
    funext g
    apply ConcreteCategory.hom_ext
    intro x
    apply MultiHom.ext
    funext s a
    let b : Rep hRel T (nerveObj hRel T X.obj) s := ⟨⟨g.unop, a⟩, x⟩
    exact restrict_naturality_eval hRel T η (chooseRep hRel T X s (Rep.eval hRel T b)) b
      (chooseRep_eval hRel T X s _)

omit [Fact lam.IsRegular] in
/-- Proposition XIII.2.3(2): lift a diagram in the essential image and take its limit. -/
private theorem nerve_closedUnderLimits
    [HasLimitsOfSize.{0, 0} (ModProp T).FullSubcategory]
    [ (restrictedYoneda hRel T).Full ] [ (restrictedYoneda hRel T).Faithful ]
    (J : Type) [SmallCategory J] : (restrictedYoneda hRel T).essImage.IsClosedUnderLimitsOfShape J := by
  let N := restrictedYoneda hRel T
  have : PreservesLimitsOfSize.{0, 0} N := restrictedYoneda_preservesLimits hRel T
  apply ObjectProperty.IsClosedUnderLimitsOfShape.mk'
  intro P hP
  obtain ⟨K, hK⟩ := hP
  let L := Functor.essImage.liftFunctor K N hK
  let e : L ⋙ N ≅ K := Functor.essImage.liftFunctorCompIso K N hK
  exact ⟨limit L, ⟨preservesLimitIso N L ≪≫ HasLimit.isoOfNatIso e⟩⟩

end Representations

section TagTranslation

set_option allowUnsafeReducibility true in
attribute [local reducible] presheafSignature presheafToStruc SortedCtx.extend Assignment

variable {Sig : MultiSignature.{0}} {lam : Cardinal} {ι : Type}
variable (hRel : IsPurelyRelational Sig) (T : ι → InfSentence Sig lam)

private abbrev Elements (g : SmallModel hRel T) := Σ s, (model hRel T g).carrier s

private abbrev Facts (g : SmallModel hRel T) :=
  Σ r : Sig.Rel, {a : ∀ i : Sig.relArity r, (model hRel T g).carrier (Sig.relArgSort r i) //
    (model hRel T g).interpRel r a}

private structure TagBounds (χ : Cardinal) : Prop where
  lam_lt : lam < χ
  infinite : ℵ₀ ≤ χ
  eq_lt : ∀ {s} (a b : Tag hRel T s), #(EqWitness hRel T a b) < χ
  rel_lt : ∀ (r : Sig.Rel) a, #(RelWitness hRel T r a) < χ
  tags_lt : ∀ {W : Type} (_ : #W < lam) (ws : W → Sig.SortIdx),
    #(∀ w, Tag hRel T (ws w)) < χ
  elements_lt : ∀ g, #(Elements hRel T g) < χ
  facts_lt : ∀ g, #(Facts hRel T g) < χ

private theorem exists_tagBounds (hArity : ∀ r : Sig.Rel, #(Sig.relArity r) < lam) :
    ∃ (χ : Cardinal) (_ : Fact χ.IsRegular), TagBounds hRel T χ := by
  let G := SmallModel hRel T
  let arrows := Σ a b : G, a ⟶ b
  let tags := Σ s, Tag hRel T s
  let elements := ⨆ g : G, #(Elements hRel T g)
  let ν := max lam (max ℵ₀ (max #G (max #arrows (max #tags (max #Sig.Rel
    (max elements (μ T)))))))
  let δ : Cardinal := 2 ^ ν
  let χ := Order.succ δ
  have hν : ℵ₀ ≤ ν := by simp [ν, le_max_iff]
  have hδ : ℵ₀ ≤ δ := hν.trans (Cardinal.cantor ν).le
  have hlt : δ < χ := Order.lt_succ _
  have hlam : lam ≤ ν := le_max_left _ _
  have hG : #G ≤ δ := (show #G ≤ ν by simp [ν, le_max_iff]).trans (Cardinal.cantor ν).le
  have hArrow : #arrows ≤ δ :=
    (show #arrows ≤ ν by simp [ν, le_max_iff]).trans (Cardinal.cantor ν).le
  have hTag : #tags ≤ δ :=
    (show #tags ≤ ν by simp [ν, le_max_iff]).trans (Cardinal.cantor ν).le
  have hRelSize : #Sig.Rel ≤ δ :=
    (show #Sig.Rel ≤ ν by simp [ν, le_max_iff]).trans (Cardinal.cantor ν).le
  have hμ : μ T ≤ δ :=
    (show μ T ≤ ν by simp [ν, le_max_iff]).trans (Cardinal.cantor ν).le
  have hom_le (a b : G) : #(a ⟶ b) ≤ δ :=
    (Cardinal.mk_le_of_injective (f := fun f : a ⟶ b ↦ (⟨a, b, f⟩ : arrows))
      (fun _ _ h ↦ (Sigma.mk.inj_iff.mp (Sigma.mk.inj_iff.mp h).2.eq).2.eq)).trans hArrow
  have tag_le (s : Sig.SortIdx) : #(Tag hRel T s) ≤ δ :=
    (Cardinal.mk_le_of_injective (f := fun t : Tag hRel T s ↦ (⟨s, t⟩ : tags))
      (fun _ _ h ↦ (Sigma.mk.inj_iff.mp h).2.eq)).trans hTag
  refine ⟨χ, ⟨Cardinal.isRegular_succ hδ⟩, ⟨(hlam.trans (Cardinal.cantor ν).le).trans_lt hlt,
    hδ.trans hlt.le, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro s a b
    refine lt_of_le_of_lt (Cardinal.mk_le_of_injective
      (f := fun w : EqWitness hRel T a b ↦
        (⟨w.obj, w.left, w.right⟩ : Σ g : G, (a.1 ⟶ g) × (b.1 ⟶ g))) ?_) ?_
    · rintro ⟨g, p, q, _⟩ ⟨g', p', q', _⟩ e
      cases e
      rfl
    · refine (card_sigma_le hδ hG fun g ↦ ?_).trans_lt hlt
      rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
      exact (mul_le_mul' (hom_le a.1 g) (hom_le b.1 g)).trans_eq (Cardinal.mul_eq_self hδ)
  · intro r a
    refine lt_of_le_of_lt (Cardinal.mk_le_of_injective
      (f := fun w : RelWitness hRel T r a ↦
        (⟨w.obj, w.arrow⟩ : Σ g : G, ∀ i, (a i).1 ⟶ g)) ?_) ?_
    · rintro ⟨g, p, _⟩ ⟨g', p', _⟩ e
      cases e
      rfl
    · exact (card_sigma_le hδ hG fun g ↦
        card_tuple_le hν ((hArity r).le.trans hlam) fun i ↦ hom_le (a i).1 g).trans_lt hlt
  · intro W hW ws
    exact (card_tuple_le hν (hW.le.trans hlam) fun w ↦ tag_le (ws w)).trans_lt hlt
  · intro g
    exact ((le_ciSup Cardinal.bddAbove_of_small g).trans
      ((show elements ≤ ν by simp [ν, le_max_iff]).trans (Cardinal.cantor ν).le)).trans_lt hlt
  · intro g
    exact (card_sigma_le hδ hRelSize fun r ↦ (Cardinal.mk_subtype_le _).trans
      (card_tuple_le hν ((hArity r).le.trans hlam) fun i ↦
        (smallModel_size hRel T g (Sig.relArgSort r i)).trans hμ)).trans_lt hlt

private abbrev PS := presheafSignature (SmallModel hRel T)
private abbrev PCtx := SortedCtx (PS hRel T)
private abbrev PFormula (χ : Cardinal) := InfFormula (PS hRel T) χ

private def renTerm {Lang : MultiSignature.{0}} {Γ Δ : SortedCtx Lang}
    (ren : ∀ v : Γ.Var, MultiTerm Lang Δ (Γ.sortOf v)) {s}
    (t : MultiTerm Lang Γ s) : MultiTerm Lang Δ s :=
  match t with
  | .var v => ren v
  | .app f ts => .app f (fun i ↦ renTerm ren (ts i))

private theorem eval_renTerm {Lang : MultiSignature.{0}} {Γ Δ : SortedCtx Lang}
    (ren : ∀ v : Γ.Var, MultiTerm Lang Δ (Γ.sortOf v)) {s} (t : MultiTerm Lang Γ s)
    {B : MultiStruc Lang} (a : Assignment Δ B) :
    (renTerm ren t).eval a = t.eval (fun v ↦ (ren v).eval a) := by
  induction t with
  | var => rfl
  | app f ts ih =>
    exact congrArg (B.interpOp f) (funext ih)

private abbrev weakenTerm {Lang : MultiSignature.{0}} {Γ : SortedCtx Lang} {W : Type}
    {ws : W → Lang.SortIdx} {s} (t : MultiTerm Lang Γ s) : MultiTerm Lang (Γ.extend W ws) s :=
  renTerm (fun v ↦ MultiTerm.var (Γ := Γ.extend W ws) (Sum.inl v)) t

private theorem eval_weakenTerm {Lang : MultiSignature.{0}} {Γ : SortedCtx Lang} {W : Type}
    {ws : W → Lang.SortIdx} {s} {B : MultiStruc Lang} (t : MultiTerm Lang Γ s)
    (a : Assignment Γ B) (b : ∀ w, B.carrier (ws w)) :
    (weakenTerm t).eval (appendTuple a b) = t.eval a :=
  eval_renTerm (fun v ↦ MultiTerm.var (Γ := Γ.extend W ws) (Sum.inl v)) t (appendTuple a b)

private abbrev boundVar {Lang : MultiSignature.{0}} {Γ : SortedCtx Lang} {W : Type}
    {ws : W → Lang.SortIdx} (w : W) : MultiTerm Lang (Γ.extend W ws) (ws w) :=
  MultiTerm.var (Γ := Γ.extend W ws) (Sum.inr w)

private def andAll {Lang : MultiSignature.{0}} {χ : Cardinal} {Γ : SortedCtx Lang}
    {I : Type} (hI : #I < χ) (φ : I → InfFormula Lang χ Γ) : InfFormula Lang χ Γ :=
  .not (.or hI (fun i ↦ .not (φ i)))

private theorem realize_andAll {Lang : MultiSignature.{0}} {χ : Cardinal} {Γ : SortedCtx Lang}
    {I : Type} (hI : #I < χ) (φ : I → InfFormula Lang χ Γ) {B : MultiStruc Lang}
    (a : Assignment Γ B) :
    (andAll hI φ).Realize a ↔ ∀ i, (φ i).Realize a := by
  classical
  simp [andAll, InfFormula.Realize]

private def both {Lang : MultiSignature.{0}} {χ : Cardinal} {Γ : SortedCtx Lang}
    (hχ : ℵ₀ ≤ χ) (φ ψ : InfFormula Lang χ Γ) : InfFormula Lang χ Γ :=
  andAll (I := Bool) (by rw [Cardinal.mk_bool]; exact Cardinal.natCast_lt_aleph0.trans_le hχ)
    (fun b ↦ if b then φ else ψ)

private theorem realize_both {Lang : MultiSignature.{0}} {χ : Cardinal} {Γ : SortedCtx Lang}
    (hχ : ℵ₀ ≤ χ) (φ ψ : InfFormula Lang χ Γ) {B : MultiStruc Lang} (a : Assignment Γ B) :
    (both hχ φ ψ).Realize a ↔ φ.Realize a ∧ ψ.Realize a := by
  simp [both, realize_andAll, Bool.forall_bool, and_comm]

private def implies {Lang : MultiSignature.{0}} {χ : Cardinal} {Γ : SortedCtx Lang}
    (hχ : ℵ₀ ≤ χ) (φ ψ : InfFormula Lang χ Γ) : InfFormula Lang χ Γ :=
  .not (both hχ φ (.not ψ))

private theorem realize_implies {Lang : MultiSignature.{0}} {χ : Cardinal} {Γ : SortedCtx Lang}
    (hχ : ℵ₀ ≤ χ) (φ ψ : InfFormula Lang χ Γ) {B : MultiStruc Lang} (a : Assignment Γ B) :
    (implies hχ φ ψ).Realize a ↔ (φ.Realize a → ψ.Realize a) := by
  classical
  simp [implies, InfFormula.Realize.eq_3, realize_both]

private def forallBlock {Lang : MultiSignature.{0}} {χ : Cardinal} {Γ : SortedCtx Lang}
    {W : Type} (hW : #W < χ) (ws : W → Lang.SortIdx)
    (φ : InfFormula Lang χ (Γ.extend W ws)) : InfFormula Lang χ Γ :=
  .not (.exists' hW ws (.not φ))

private theorem realize_forallBlock {Lang : MultiSignature.{0}} {χ : Cardinal} {Γ : SortedCtx Lang}
    {W : Type} (hW : #W < χ) (ws : W → Lang.SortIdx) (φ : InfFormula Lang χ (Γ.extend W ws))
    {B : MultiStruc Lang} (a : Assignment Γ B) :
    (forallBlock hW ws φ).Realize a ↔ ∀ b, φ.Realize (appendTuple a b) := by
  classical
  simp [forallBlock, InfFormula.Realize.eq_3, realize_exists]

private theorem unit_lt {χ : Cardinal} (hχ : ℵ₀ ≤ χ) : #PUnit.{1} < χ := by
  rw [Cardinal.mk_punit]
  exact one_lt_aleph0.trans_le hχ

private abbrev restrictTerm {Δ : PCtx hRel T} {g h : SmallModel hRel T} (p : g ⟶ h)
    (z : MultiTerm (PS hRel T) Δ h) : MultiTerm (PS hRel T) Δ g :=
  MultiTerm.app (Sig := PS hRel T) (Γ := Δ) ⟨g, h, p⟩ (fun _ ↦ z)

private structure TaggedTerm (Δ : PCtx hRel T) (s : Sig.SortIdx) where
  tag : Tag hRel T s
  term : MultiTerm (PS hRel T) Δ tag.1

private abbrev TaggedTerm.eval {Δ : PCtx hRel T} {s : Sig.SortIdx} {P : ModelPresheaf hRel T}
    (a : Assignment Δ (presheafToStruc P)) (t : TaggedTerm hRel T Δ s) : Rep hRel T P s :=
  ⟨t.tag, t.term.eval a⟩

private abbrev TaggedTerm.weaken {Δ : PCtx hRel T} {W : Type} {ws : W → SmallModel hRel T}
    {s : Sig.SortIdx} (t : TaggedTerm hRel T Δ s) : TaggedTerm hRel T (Δ.extend W ws) s :=
  ⟨t.tag, weakenTerm t.term⟩

private theorem eval_weaken {Δ : PCtx hRel T} {W : Type} {ws : W → SmallModel hRel T}
    {s : Sig.SortIdx} {P : ModelPresheaf hRel T} (t : TaggedTerm hRel T Δ s)
    (a : Assignment Δ (presheafToStruc P)) (b : ∀ w, P.obj (op (ws w))) :
    TaggedTerm.eval hRel T (appendTuple a b) (TaggedTerm.weaken hRel T t) =
      TaggedTerm.eval hRel T a t := by
  exact congrArg (fun v ↦ Rep.mk t.tag v) (eval_weakenTerm t.term a b)

private def termOf {Γ : SortedCtx Sig} {Δ : PCtx hRel T}
    (env : ∀ v, TaggedTerm hRel T Δ (Γ.sortOf v)) {s : Sig.SortIdx}
    (t : MultiTerm Sig Γ s) : TaggedTerm hRel T Δ s :=
  match t with
  | .var v => env v
  | .app f _ => (hRel.false f).elim

private def eqFormula {χ : Cardinal} (bounds : TagBounds hRel T χ)
    {Δ : PCtx hRel T} {s} (a b : TaggedTerm hRel T Δ s) : PFormula hRel T χ Δ :=
  .or (bounds.eq_lt a.tag b.tag) fun w ↦
    .exists' (unit_lt bounds.infinite) (fun _ ↦ w.obj) <|
      both bounds.infinite
        (.eq (restrictTerm hRel T w.left (boundVar PUnit.unit)) (weakenTerm a.term))
        (.eq (restrictTerm hRel T w.right (boundVar PUnit.unit)) (weakenTerm b.term))

private theorem realize_eqFormula {χ : Cardinal} (bounds : TagBounds hRel T χ)
    {Δ : PCtx hRel T} {s} (a b : TaggedTerm hRel T Δ s)
    {P : ModelPresheaf hRel T} (v : Assignment Δ (presheafToStruc P)) :
    (eqFormula hRel T bounds a b).Realize v ↔
      Rep.same hRel T (TaggedTerm.eval hRel T v a) (TaggedTerm.eval hRel T v b) := by
  simp only [eqFormula, InfFormula.Realize.eq_4, realize_exists, realize_both,
    InfFormula.Realize.eq_1, Rep.same]
  refine exists_congr fun w ↦ ?_
  constructor
  · rintro ⟨z, ha, hb⟩
    exact ⟨z PUnit.unit, ha.trans (eval_weakenTerm a.term v z), hb.trans (eval_weakenTerm b.term v z)⟩
  · rintro ⟨z, ha, hb⟩
    exact ⟨fun _ ↦ z, ha.trans (eval_weakenTerm a.term v (fun _ ↦ z)).symm,
      hb.trans (eval_weakenTerm b.term v (fun _ ↦ z)).symm⟩

private def relFormula {χ : Cardinal} (bounds : TagBounds hRel T χ)
    (hArity : ∀ r : Sig.Rel, #(Sig.relArity r) < lam) {Δ : PCtx hRel T}
    (r : Sig.Rel) (a : ∀ i, TaggedTerm hRel T Δ (Sig.relArgSort r i)) : PFormula hRel T χ Δ :=
  .or (bounds.rel_lt r (fun i ↦ (a i).tag)) fun w ↦
    .exists' (unit_lt bounds.infinite) (fun _ ↦ w.obj) <|
      andAll ((hArity r).trans bounds.lam_lt) fun i ↦
        .eq (restrictTerm hRel T (w.arrow i) (boundVar PUnit.unit)) (weakenTerm (a i).term)

private theorem realize_relFormula {χ : Cardinal} (bounds : TagBounds hRel T χ)
    (hArity : ∀ r : Sig.Rel, #(Sig.relArity r) < lam) {Δ : PCtx hRel T}
    (r : Sig.Rel) (a : ∀ i, TaggedTerm hRel T Δ (Sig.relArgSort r i))
    {P : ModelPresheaf hRel T} (v : Assignment Δ (presheafToStruc P)) :
    (relFormula hRel T bounds hArity r a).Realize v ↔
      Rep.related hRel T r (fun i ↦ TaggedTerm.eval hRel T v (a i)) := by
  simp only [relFormula, InfFormula.Realize.eq_4, realize_exists, realize_andAll,
    InfFormula.Realize.eq_1, Rep.related]
  refine exists_congr fun w ↦ ?_
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z PUnit.unit, fun i ↦ (hz i).trans (eval_weakenTerm (a i).term v z)⟩
  · rintro ⟨z, hz⟩
    exact ⟨fun _ ↦ z, fun i ↦ (hz i).trans (eval_weakenTerm (a i).term v (fun _ ↦ z)).symm⟩

private abbrev extendEnv {Γ : SortedCtx Sig} {Δ : PCtx hRel T} {W : Type}
    {ws : W → Sig.SortIdx} (env : ∀ v, TaggedTerm hRel T Δ (Γ.sortOf v))
    (tags : ∀ w, Tag hRel T (ws w)) (v : (Γ.extend W ws).Var) :
    TaggedTerm hRel T (Δ.extend W (fun w ↦ (tags w).1)) ((Γ.extend W ws).sortOf v) :=
  match v with
  | .inl x => TaggedTerm.weaken hRel T (env x)
  | .inr w => ⟨tags w, boundVar (Γ := Δ) (ws := fun w ↦ (tags w).1) w⟩

/-- Translate in a context of tagged terms, allowing atomic formulas to share variables. -/
private def translate {χ : Cardinal} (bounds : TagBounds hRel T χ)
    (hArity : ∀ r : Sig.Rel, #(Sig.relArity r) < lam)
    {Γ : SortedCtx Sig} (φ : InfFormula Sig lam Γ) {Δ : PCtx hRel T}
    (env : ∀ v, TaggedTerm hRel T Δ (Γ.sortOf v)) : PFormula hRel T χ Δ :=
  match φ with
  | .eq t u => eqFormula hRel T bounds (termOf hRel T env t) (termOf hRel T env u)
  | .rel r args => relFormula hRel T bounds hArity r (fun i ↦ termOf hRel T env (args i))
  | .not ψ => .not (translate bounds hArity ψ env)
  | .or h ψ => .or (h.trans bounds.lam_lt) (fun i ↦ translate bounds hArity (ψ i) env)
  | .exists' h ws ψ =>
    .or (bounds.tags_lt h ws) fun tags ↦
      .exists' (h.trans bounds.lam_lt) (fun w ↦ (tags w).1)
        (translate bounds hArity ψ (extendEnv hRel T env tags))

private structure Interpretation (P : ModelPresheaf hRel T) (X : MultiStruc Sig) where
  decode : ∀ s, Rep hRel T P s → X.carrier s
  onto : ∀ s, Function.Surjective (decode s)
  eq_iff : ∀ {s} (a b : Rep hRel T P s), Rep.same hRel T a b ↔ decode s a = decode s b
  rel_iff : ∀ r (a : ∀ i : Sig.relArity r, Rep hRel T P (Sig.relArgSort r i)),
    Rep.related hRel T r a ↔ X.interpRel r (fun i ↦ decode _ (a i))

/-- Lemmas XIII.2.4 and XIII.2.5 use the same induction on formulas. -/
private theorem realize_translate {χ : Cardinal} (bounds : TagBounds hRel T χ)
    (hArity : ∀ r : Sig.Rel, #(Sig.relArity r) < lam)
    {P : ModelPresheaf hRel T} {X : MultiStruc Sig} (I : Interpretation hRel T P X)
    {Γ : SortedCtx Sig} (φ : InfFormula Sig lam Γ) {Δ : PCtx hRel T}
    (env : ∀ v, TaggedTerm hRel T Δ (Γ.sortOf v)) (a : Assignment Δ (presheafToStruc P)) :
    (translate hRel T bounds hArity φ env).Realize a ↔
      φ.Realize (fun v ↦ I.decode _ (TaggedTerm.eval hRel T a (env v))) := by
  have eval {Γ : SortedCtx Sig} {Δ : PCtx hRel T}
      (env : ∀ v, TaggedTerm hRel T Δ (Γ.sortOf v)) (a : Assignment Δ (presheafToStruc P))
      {s} (t : MultiTerm Sig Γ s) :
      I.decode _ (TaggedTerm.eval hRel T a (termOf hRel T env t)) =
        t.eval (fun v ↦ I.decode _ (TaggedTerm.eval hRel T a (env v))) := by
    cases t with
    | var => rfl
    | app o _ => exact (hRel.false o).elim
  induction φ generalizing Δ with
  | eq t u =>
    rw [translate, realize_eqFormula, I.eq_iff, eval, eval]
    rfl
  | rel r args =>
    rw [translate, realize_relFormula, I.rel_iff]
    simp only [eval]
    rfl
  | not ψ ih => exact (ih env a).not
  | or h ψ ih => exact exists_congr fun i ↦ ih i env a
  | @exists' Γ W h ws ψ ih =>
    simp only [translate, InfFormula.Realize.eq_4, realize_exists]
    have body (tags : ∀ w, Tag hRel T (ws w)) (b : ∀ w, P.obj (op (tags w).1)) :
        (translate hRel T bounds hArity ψ (extendEnv hRel T env tags)).Realize (appendTuple a b) ↔
          ψ.Realize (appendTuple
            (fun v ↦ I.decode _ (TaggedTerm.eval hRel T a (env v)))
            (fun w ↦ I.decode _ ⟨tags w, b w⟩)) := by
      refine (ih (extendEnv hRel T env tags) (appendTuple a b)).trans ?_
      apply Iff.of_eq
      apply congrArg (fun f ↦ ψ.Realize f)
      funext v
      cases v with
      | inl v => exact congrArg (I.decode _) (eval_weaken hRel T (ws := fun w ↦ (tags w).1) (env v) a b)
      | inr w => rfl
    constructor
    · rintro ⟨tags, b, hb⟩
      exact ⟨_, (body tags b).mp hb⟩
    · rintro ⟨c, hc⟩
      choose reps hr using fun w ↦ I.onto (ws w) (c w)
      refine ⟨fun w ↦ (reps w).tag, fun w ↦ (reps w).val, (body _ _).mpr ?_⟩
      have eq : (fun w ↦ I.decode (ws w) (reps w)) = c := funext hr
      rw [eq]
      exact hc

end TagTranslation

section Axiomatization

set_option allowUnsafeReducibility true in
attribute [local reducible] presheafSignature presheafToStruc SortedCtx.extend SortedCtx.empty Assignment

variable {Sig : MultiSignature.{0}} {lam : Cardinal} {ι : Type}
variable (hRel : IsPurelyRelational Sig) (T : ι → InfSentence Sig lam)
variable {χ : Cardinal} (bounds : TagBounds hRel T χ)
variable (hArity : ∀ r : Sig.Rel, #(Sig.relArity r) < lam)

private abbrev taggedVar {Δ : PCtx hRel T} {W : Type} {ws : W → Sig.SortIdx}
    (tags : ∀ w, Tag hRel T (ws w)) (w : W) :
    TaggedTerm hRel T (Δ.extend W (fun v ↦ (tags v).1)) (ws w) :=
  ⟨tags w, boundVar (Γ := Δ) (ws := fun v ↦ (tags v).1) w⟩

private abbrev emptyPCtx := SortedCtx.empty (PS hRel T)

private abbrev pairedTags {W : Type} {ws : W → Sig.SortIdx}
    (a b : ∀ w, Tag hRel T (ws w)) (w : W ⊕ W) : Tag hRel T (Sum.elim ws ws w) :=
  match w with
  | .inl v => a v
  | .inr v => b v

private abbrev modelTag (g : SmallModel hRel T) (a : Elements hRel T g) :
    Tag hRel T a.1 := ⟨g, a.2⟩

private def theorySentence (i : ι) : InfSentence (PS hRel T) χ :=
  translate hRel T bounds hArity (T i) (fun v ↦ PEmpty.elim v)

private theorem realize_theorySentence {P : ModelPresheaf hRel T}
    {X : MultiStruc Sig} (I : Interpretation hRel T P X) (i : ι) :
    (theorySentence hRel T bounds hArity i).Models (presheafToStruc P) ↔ (T i).Models X := by
  have h := realize_translate hRel T bounds hArity I (T i) (Δ := emptyPCtx hRel T)
    (fun v ↦ PEmpty.elim v) (fun v ↦ PEmpty.elim v)
  have eq (a : Assignment (SortedCtx.empty Sig) X) : a = (fun v ↦ PEmpty.elim v) :=
    funext fun v ↦ PEmpty.elim v
  exact h.trans (Iff.of_eq (congrArg (fun a ↦ (T i).Realize a) (eq _)))

private inductive AxiomIndex : Type
  | identity (g : SmallModel hRel T)
  | composition {g h k : SmallModel hRel T} (p : g ⟶ h) (q : h ⟶ k)
  | transitivity (s : Sig.SortIdx) (tags : Fin 3 → Tag hRel T s)
  | congruence (r : Sig.Rel)
      (a b : ∀ i, Tag hRel T (Sig.relArgSort r i))
  | theory (i : ι)
  | injectivity (g : SmallModel hRel T)
  | surjectivity (g : SmallModel hRel T) (tags : ∀ a : Elements hRel T g, Tag hRel T a.1)

private def axioms (j : AxiomIndex hRel T) : InfSentence (PS hRel T) χ :=
  match j with
  | .identity g =>
    forallBlock (unit_lt bounds.infinite) (fun _ ↦ g) <|
      let x := boundVar (Γ := emptyPCtx hRel T) (ws := fun _ ↦ g) PUnit.unit
      .eq (restrictTerm hRel T (𝟙 g) x) x
  | .composition (k := k) p q =>
    forallBlock (unit_lt bounds.infinite) (fun _ ↦ k) <|
      let z := boundVar (Γ := emptyPCtx hRel T) (ws := fun _ ↦ k) PUnit.unit
      .eq (restrictTerm hRel T p (restrictTerm hRel T q z)) (restrictTerm hRel T (p ≫ q) z)
  | .transitivity _ tags =>
    forallBlock (W := Fin 3) (by rw [Cardinal.mk_fin]; exact natCast_lt_aleph0.trans_le bounds.infinite)
      (fun i ↦ (tags i).1) <|
      let v := taggedVar hRel T (Δ := emptyPCtx hRel T) tags
      implies bounds.infinite
        (both bounds.infinite (eqFormula hRel T bounds (v 0) (v 1))
          (eqFormula hRel T bounds (v 1) (v 2)))
        (eqFormula hRel T bounds (v 0) (v 2))
  | .congruence r a b =>
    forallBlock (W := Sig.relArity r ⊕ Sig.relArity r)
      (by rw [Cardinal.mk_sum]
          simpa only [Cardinal.lift_id] using
            Cardinal.add_lt_of_lt bounds.infinite ((hArity r).trans bounds.lam_lt)
              ((hArity r).trans bounds.lam_lt))
      (fun w ↦ (pairedTags hRel T a b w).1) <|
      let v := taggedVar hRel T (Δ := emptyPCtx hRel T) (pairedTags hRel T a b)
      implies bounds.infinite
        (both bounds.infinite
          (andAll ((hArity r).trans bounds.lam_lt) fun i ↦
            eqFormula hRel T bounds (v (Sum.inl i)) (v (Sum.inr i)))
          (relFormula hRel T bounds hArity r fun i ↦ v (Sum.inl i)))
        (relFormula hRel T bounds hArity r fun i ↦ v (Sum.inr i))
  | .theory i => theorySentence hRel T bounds hArity i
  | .injectivity g =>
    forallBlock (W := Bool) (by rw [Cardinal.mk_bool]; exact natCast_lt_aleph0.trans_le bounds.infinite)
      (fun _ ↦ g) <|
      let v := boundVar (Γ := emptyPCtx hRel T) (ws := fun _ : Bool ↦ g)
      implies bounds.infinite
        (andAll (bounds.elements_lt g) fun a ↦
          eqFormula hRel T bounds ⟨modelTag hRel T g a, v false⟩ ⟨modelTag hRel T g a, v true⟩)
        (.eq (v false) (v true))
  | .surjectivity g tags =>
    forallBlock (bounds.elements_lt g) (fun a ↦ (tags a).1) <|
      let v := taggedVar hRel T (Δ := emptyPCtx hRel T) tags
      implies bounds.infinite
        (andAll (bounds.facts_lt g) fun ra ↦
          relFormula hRel T bounds hArity ra.1 (fun i ↦ v ⟨_, ra.2.1 i⟩))
        (.exists' (unit_lt bounds.infinite) (fun _ ↦ g) <|
          andAll (bounds.elements_lt g) fun a ↦
            eqFormula hRel T bounds ⟨modelTag hRel T g a, boundVar PUnit.unit⟩
              (TaggedTerm.weaken hRel T (v a)))

private abbrev evaluateAt {P : ModelPresheaf hRel T} {g : SmallModel hRel T}
    (x : P.obj (op g)) (a : Elements hRel T g) : Rep hRel T P a.1 :=
  ⟨modelTag hRel T g a, x⟩

private structure AxiomConditions (P : ModelPresheaf hRel T) : Prop where
  trans : ∀ s {a b c : Rep hRel T P s}, Rep.same hRel T a b →
    Rep.same hRel T b c → Rep.same hRel T a c
  congr : ∀ r (a b : ∀ i : Sig.relArity r, Rep hRel T P (Sig.relArgSort r i)),
    (∀ i, Rep.same hRel T (a i) (b i)) → Rep.related hRel T r a → Rep.related hRel T r b
  inj : ∀ (g : SmallModel hRel T) (x y : P.obj (op g)),
    (∀ a : Elements hRel T g, Rep.same hRel T (evaluateAt hRel T x a) (evaluateAt hRel T y a)) →
    x = y
  surj : ∀ (g : SmallModel hRel T) (ys : ∀ a : Elements hRel T g, Rep hRel T P a.1),
    (∀ ra : Facts hRel T g, Rep.related hRel T ra.1 (fun i ↦ ys ⟨_, ra.2.1 i⟩)) →
    ∃ x : P.obj (op g), ∀ a, Rep.same hRel T (evaluateAt hRel T x a) (ys a)

private theorem realize_identity (P : ModelPresheaf hRel T) (g : SmallModel hRel T) :
    (axioms hRel T bounds hArity (.identity g)).Models (presheafToStruc P) := by
  change (forallBlock _ _ _).Realize _
  rw [realize_forallBlock]
  intro b
  change P.map (𝟙 g).op (b PUnit.unit) = b PUnit.unit
  simp

private theorem realize_composition (P : ModelPresheaf hRel T) {g h k : SmallModel hRel T}
    (p : g ⟶ h) (q : h ⟶ k) :
    (axioms hRel T bounds hArity (.composition p q)).Models (presheafToStruc P) := by
  change (forallBlock _ _ _).Realize _
  rw [realize_forallBlock]
  intro b
  exact (ConcreteCategory.congr_hom (P.map_comp q.op p.op) (b PUnit.unit)).symm

private theorem realize_transitivity (P : ModelPresheaf hRel T)
    (s : Sig.SortIdx) (tags : Fin 3 → Tag hRel T s) :
    (axioms hRel T bounds hArity (.transitivity s tags)).Models (presheafToStruc P) ↔
      ∀ (v : ∀ i, P.obj (op (tags i).1)),
        Rep.same hRel T ⟨tags 0, v 0⟩ ⟨tags 1, v 1⟩ ∧
        Rep.same hRel T ⟨tags 1, v 1⟩ ⟨tags 2, v 2⟩ →
        Rep.same hRel T ⟨tags 0, v 0⟩ ⟨tags 2, v 2⟩ := by
  simp only [InfSentence.Models, axioms, realize_forallBlock, realize_implies, realize_both,
    realize_eqFormula]
  rfl

private theorem realize_congruence (P : ModelPresheaf hRel T)
    (r : Sig.Rel) (a b : ∀ i, Tag hRel T (Sig.relArgSort r i)) :
    (axioms hRel T bounds hArity (.congruence r a b)).Models (presheafToStruc P) ↔
      ∀ (v : ∀ w, P.obj (op (pairedTags hRel T a b w).1)),
        ((∀ i, Rep.same hRel T ⟨a i, v (Sum.inl i)⟩ ⟨b i, v (Sum.inr i)⟩) ∧
          Rep.related hRel T r (fun i ↦ ⟨a i, v (Sum.inl i)⟩)) →
        Rep.related hRel T r (fun i ↦ ⟨b i, v (Sum.inr i)⟩) := by
  simp only [InfSentence.Models, axioms, realize_forallBlock, realize_implies, realize_both,
    realize_andAll]
  refine forall_congr' fun v ↦ ?_
  let ρ := appendTuple (B := presheafToStruc P) (Γ := emptyPCtx hRel T)
    (ws := fun w ↦ (pairedTags hRel T a b w).1) (fun x ↦ PEmpty.elim x) v
  let l (i : Sig.relArity r) :=
    taggedVar hRel T (Δ := emptyPCtx hRel T) (pairedTags hRel T a b) (Sum.inl i)
  let rr (i : Sig.relArity r) :=
    taggedVar hRel T (Δ := emptyPCtx hRel T) (pairedTags hRel T a b) (Sum.inr i)
  exact imp_congr
    (and_congr (forall_congr' fun i ↦ realize_eqFormula hRel T bounds (l i) (rr i) ρ)
      (realize_relFormula hRel T bounds hArity r l ρ))
    (realize_relFormula hRel T bounds hArity r rr ρ)

private theorem realize_injectivity (P : ModelPresheaf hRel T) (g : SmallModel hRel T) :
    (axioms hRel T bounds hArity (.injectivity g)).Models (presheafToStruc P) ↔
      ∀ v : Bool → P.obj (op g),
        (∀ a : Elements hRel T g, Rep.same hRel T
          (evaluateAt hRel T (v false) a) (evaluateAt hRel T (v true) a)) →
        v false = v true := by
  simp only [InfSentence.Models, axioms, realize_forallBlock, realize_implies, realize_andAll,
    realize_eqFormula, InfFormula.Realize.eq_1]
  rfl

private theorem realize_surjectivity (P : ModelPresheaf hRel T)
    (g : SmallModel hRel T) (tags : ∀ a : Elements hRel T g, Tag hRel T a.1) :
    (axioms hRel T bounds hArity (.surjectivity g tags)).Models (presheafToStruc P) ↔
      ∀ (v : ∀ a, P.obj (op (tags a).1)),
        (∀ ra : Facts hRel T g, Rep.related hRel T ra.1
          (fun i ↦ ⟨tags ⟨_, ra.2.1 i⟩, v ⟨_, ra.2.1 i⟩⟩)) →
        ∃ x : P.obj (op g), ∀ a, Rep.same hRel T (evaluateAt hRel T x a) ⟨tags a, v a⟩ := by
  simp only [InfSentence.Models, axioms, realize_forallBlock, realize_implies, realize_andAll,
    realize_eqFormula, realize_relFormula, realize_exists, eval_weaken]
  constructor
  · intro h v hv
    obtain ⟨b, hb⟩ := h v hv
    exact ⟨b PUnit.unit, hb⟩
  · intro h v hv
    obtain ⟨x, hx⟩ := h v hv
    exact ⟨fun _ ↦ x, hx⟩

private theorem axioms_iff (P : ModelPresheaf hRel T) :
    (∀ j, (axioms hRel T bounds hArity j).Models (presheafToStruc P)) ↔
      AxiomConditions hRel T P ∧ ∀ i, (theorySentence hRel T bounds hArity i).Models
        (presheafToStruc P) := by
  constructor
  · intro h
    refine ⟨⟨?_, ?_, ?_, ?_⟩, fun i ↦ h (.theory i)⟩
    · intro s a b c hab hbc
      let reps : Fin 3 → Rep hRel T P s := Fin.cases a (Fin.cases b fun _ ↦ c)
      exact (realize_transitivity hRel T bounds hArity P s _).mp
        (h (.transitivity s (fun j ↦ (reps j).tag))) (fun j ↦ (reps j).val) ⟨hab, hbc⟩
    · intro r a b hab ha
      let v (w : Sig.relArity r ⊕ Sig.relArity r) :
          P.obj (op (pairedTags hRel T (fun i ↦ (a i).tag) (fun i ↦ (b i).tag) w).1) :=
        match w with
        | .inl i => (a i).val
        | .inr i => (b i).val
      exact (realize_congruence hRel T bounds hArity P r _ _).mp (h (.congruence r _ _)) v ⟨hab, ha⟩
    · intro g x y hxy
      exact (realize_injectivity hRel T bounds hArity P g).mp (h (.injectivity g))
        (fun b : Bool ↦ if b then y else x) hxy
    · intro g ys hy
      exact (realize_surjectivity hRel T bounds hArity P g _).mp (h (.surjectivity g _))
        (fun a ↦ (ys a).val) hy
  · rintro ⟨h, hT⟩ j
    cases j with
    | identity g => exact realize_identity hRel T bounds hArity P g
    | composition p q => exact realize_composition hRel T bounds hArity P p q
    | transitivity s tags =>
      exact (realize_transitivity hRel T bounds hArity P s tags).mpr
        (fun _ hv ↦ h.trans s hv.1 hv.2)
    | congruence r a b =>
      exact (realize_congruence hRel T bounds hArity P r a b).mpr
        (fun _ hv ↦ h.congr r _ _ hv.1 hv.2)
    | theory i => exact hT i
    | injectivity g =>
      exact (realize_injectivity hRel T bounds hArity P g).mpr (fun v ↦ h.inj g (v false) (v true))
    | surjectivity g tags =>
      exact (realize_surjectivity hRel T bounds hArity P g tags).mpr (fun v ↦
        h.surj g (fun a ↦ ⟨tags a, v a⟩))

end Axiomatization

section Reconstruction

variable {Sig : MultiSignature.{0}} {lam : Cardinal} {ι : Type}
variable (hRel : IsPurelyRelational Sig) (T : ι → InfSentence Sig lam)
variable {P : ModelPresheaf hRel T} (hP : AxiomConditions hRel T P)

private def repSetoid (s : Sig.SortIdx) : Setoid (Rep hRel T P s) where
  r := Rep.same hRel T
  iseqv := ⟨Rep.same_refl hRel T, Rep.same_symm hRel T, hP.trans s⟩

private abbrev classOf {s : Sig.SortIdx} (a : Rep hRel T P s) : Quotient (repSetoid hRel T hP s) :=
  Quotient.mk _ a

private theorem same_iff_classOf {s : Sig.SortIdx} (a b : Rep hRel T P s) :
    Rep.same hRel T a b ↔ classOf hRel T hP a = classOf hRel T hP b :=
  ⟨@Quotient.sound _ (repSetoid hRel T hP s) a b, Quotient.exact⟩

private def reconstructed : MultiStruc Sig where
  carrier s := Quotient (repSetoid hRel T hP s)
  interpOp f := (hRel.false f).elim
  interpRel r a := ∃ b : ∀ i, Rep hRel T P (Sig.relArgSort r i),
    (∀ i, classOf hRel T hP (b i) = a i) ∧ Rep.related hRel T r b

private def quotientInterpretation : Interpretation hRel T P (reconstructed hRel T hP) where
  decode _ := classOf hRel T hP
  onto _ := Quotient.mk_surjective
  eq_iff := same_iff_classOf hRel T hP
  rel_iff r a := by
    constructor
    · exact fun ha ↦ ⟨a, fun _ ↦ rfl, ha⟩
    · rintro ⟨b, hb, h⟩
      exact hP.congr r b a (fun i ↦ (same_iff_classOf hRel T hP (b i) (a i)).mpr (hb i)) h

private def epsilonAt (g : SmallModel hRel T) (x : P.obj (op g)) :
    MultiHom (model hRel T g) (reconstructed hRel T hP) where
  toFun s a := classOf hRel T hP (evaluateAt hRel T x ⟨s, a⟩)
  map_op f := (hRel.false f).elim
  map_rel r a h := by
    refine ⟨fun i ↦ evaluateAt hRel T x ⟨_, a i⟩, fun _ ↦ rfl,
      ⟨⟨g, fun _ ↦ 𝟙 g, h⟩, x, fun i ↦ ?_⟩⟩
    simp

private def epsilon : P ⟶ nerveObj hRel T (reconstructed hRel T hP) where
  app g := TypeCat.ofHom (epsilonAt hRel T hP g.unop)
  naturality {g h} p := by
    apply ConcreteCategory.hom_ext
    intro x
    apply MultiHom.ext
    funext s a
    let f : MultiHom (model hRel T h.unop) (model hRel T g.unop) := p.unop
    apply (same_iff_classOf hRel T hP
      (evaluateAt hRel T (P.map p x) ⟨s, a⟩)
      (evaluateAt hRel T x ⟨s, f.toFun s a⟩)).mp
    exact ⟨⟨g.unop, p.unop, 𝟙 _, rfl⟩, x, rfl, by simp⟩

private theorem epsilonAt_bijective (g : SmallModel hRel T) :
    Function.Bijective (epsilonAt hRel T hP g) := by
  constructor
  · intro x y h
    refine hP.inj g x y fun a ↦ (same_iff_classOf hRel T hP _ _).mpr ?_
    exact congrFun (congrFun (congrArg MultiHom.toFun h) a.1) a.2
  · intro f
    choose ys hys using fun a : Elements hRel T g ↦
      (quotientInterpretation hRel T hP).onto a.1 (f.toFun a.1 a.2)
    have hy (ra : Facts hRel T g) :
        Rep.related hRel T ra.1 (fun i ↦ ys ⟨_, ra.2.1 i⟩) := by
      apply ((quotientInterpretation hRel T hP).rel_iff _ _).mpr
      change (reconstructed hRel T hP).interpRel ra.1 (fun i ↦ classOf hRel T hP (ys ⟨_, ra.2.1 i⟩))
      have eq : (fun i ↦ classOf hRel T hP (ys ⟨_, ra.2.1 i⟩)) =
          (fun i ↦ f.toFun _ (ra.2.1 i)) := funext fun i ↦ hys ⟨_, ra.2.1 i⟩
      rw [eq]
      exact f.map_rel _ _ ra.2.2
    obtain ⟨x, hx⟩ := hP.surj g ys hy
    refine ⟨x, MultiHom.ext (funext fun s ↦ funext fun a ↦ ?_)⟩
    exact ((same_iff_classOf hRel T hP _ _).mp (hx ⟨s, a⟩)).trans (hys ⟨s, a⟩)

private def reconstructedIso : P ≅ nerveObj hRel T (reconstructed hRel T hP) := by
  letI (g : (SmallModel hRel T)ᵒᵖ) : IsIso ((epsilon hRel T hP).app g) :=
    (isIso_iff_bijective _).mpr (epsilonAt_bijective hRel T hP g.unop)
  letI := NatIso.isIso_of_isIso_app (epsilon hRel T hP)
  exact asIso (epsilon hRel T hP)

variable [Fact lam.IsRegular]
variable (hArity : ∀ r : Sig.Rel, #(Sig.relArity r) < lam)

private def nerveInterpretation (X : (ModProp T).FullSubcategory) :
    Interpretation hRel T (nerveObj hRel T X.obj) X.obj where
  decode _ := Rep.eval hRel T
  onto := Rep.eval_surjective hRel T X
  eq_iff := Rep.same_nerve hRel T X
  rel_iff := Rep.related_nerve hRel T hArity X

include hArity in
private theorem nerveConditions (X : (ModProp T).FullSubcategory) :
    AxiomConditions hRel T (nerveObj hRel T X.obj) := by
  let I := nerveInterpretation hRel T hArity X
  constructor
  · intro s a b c hab hbc
    exact (I.eq_iff a c).mpr (((I.eq_iff a b).mp hab).trans ((I.eq_iff b c).mp hbc))
  · intro r a b hab ha
    apply (I.rel_iff r b).mpr
    have eq : (fun i ↦ I.decode _ (a i)) = (fun i ↦ I.decode _ (b i)) :=
      funext fun i ↦ (I.eq_iff (a i) (b i)).mp (hab i)
    rw [← eq]
    exact (I.rel_iff r a).mp ha
  · intro g x y h
    exact MultiHom.ext (funext fun s ↦ funext fun a ↦ (I.eq_iff _ _).mp (h ⟨s, a⟩))
  · intro g ys hy
    let x : MultiHom (model hRel T g) X.obj :=
      { toFun := fun s a ↦ I.decode s (ys ⟨s, a⟩)
        map_op := fun f ↦ (hRel.false f).elim
        map_rel := fun r a ha ↦ (I.rel_iff r _).mp (hy ⟨r, a, ha⟩) }
    exact ⟨x, fun a ↦ (I.eq_iff _ _).mpr rfl⟩

omit [Fact lam.IsRegular] in
private theorem presheaf_models_iso {P Q : ModelPresheaf hRel T} (e : P ≅ Q)
    {χ : Cardinal} (φ : InfSentence (PS hRel T) χ) :
    φ.Models (presheafToStruc P) ↔ φ.Models (presheafToStruc Q) := by
  let ev (g : SmallModel hRel T) := (e.app (op g)).toEquiv
  have h := realize_equiv (presheafToStruc P) (presheafToStruc Q) ev
    (fun f a ↦ (ConcreteCategory.congr_hom (e.hom.naturality f.2.2.op) (a PUnit.unit)).symm)
    (fun r ↦ PEmpty.elim r) φ (fun v ↦ PEmpty.elim v)
  have eq (a : Assignment (emptyPCtx hRel T) (presheafToStruc Q)) :
      a = (fun v ↦ PEmpty.elim v) := funext fun v ↦ PEmpty.elim v
  exact h.symm.trans (Iff.of_eq (congrArg (fun a ↦ φ.Realize a) (eq _)))

private theorem nerve_models {χ : Cardinal} (bounds : TagBounds hRel T χ)
    (X : (ModProp T).FullSubcategory) :
    ∀ j, (axioms hRel T bounds hArity j).Models (presheafToStruc (nerveObj hRel T X.obj)) :=
  (axioms_iff hRel T bounds hArity _).mpr
    ⟨nerveConditions hRel T hArity X, fun i ↦
      (realize_theorySentence hRel T bounds hArity (nerveInterpretation hRel T hArity X) i).mpr
        (X.property i)⟩

/-- Proposition XIII.2.6: the translated theory defines the replete essential image. -/
private theorem essentialImage_iff_models {χ : Cardinal} (bounds : TagBounds hRel T χ)
    (P : ModelPresheaf hRel T) :
    (restrictedYoneda hRel T).essImage P ↔
      ∀ j, (axioms hRel T bounds hArity j).Models (presheafToStruc P) := by
  constructor
  · rintro ⟨X, ⟨e⟩⟩ j
    exact (presheaf_models_iso hRel T e _).mp (nerve_models hRel T hArity bounds X j)
  · intro h
    obtain ⟨hc, hT⟩ := (axioms_iff hRel T bounds hArity P).mp h
    let X : (ModProp T).FullSubcategory :=
      ⟨reconstructed hRel T hc, fun i ↦
        (realize_theorySentence hRel T bounds hArity (quotientInterpretation hRel T hc) i).mp (hT i)⟩
    exact ⟨X, ⟨(reconstructedIso hRel T hc).symm⟩⟩

end Reconstruction

/-- Section XIII.2: a complete category of models of a small purely relational theory
is locally presentable. Restricted Yoneda embeds it into small presheaves, where the
tag translation lets us apply `LPAC.Problem13.problem13_presheaf`. -/
theorem isLocallyPresentable_of_purelyRelational
    (Sig : MultiSignature.{0}) (hRel : IsPurelyRelational Sig)
    (lam : Cardinal.{0}) [Fact lam.IsRegular]
    (hArity : ∀ r : Sig.Rel, Cardinal.mk (Sig.relArity r) < lam)
    (ι : Type 0) (T : ι → InfSentence Sig lam)
    (hComp : HasLimitsOfSize.{0, 0}
      (ObjectProperty.FullSubcategory (fun A : MultiStruc Sig ↦ ∀ i : ι, (T i).Models A))) :
    IsLocallyPresentable.{0}
      (ObjectProperty.FullSubcategory (fun A : MultiStruc Sig ↦ ∀ i : ι, (T i).Models A)) := by
  let G := SmallModel hRel T
  let N := restrictedYoneda hRel T
  let D := N.essImage
  have : N.Full := restrictedYoneda_full hRel T hArity
  have : N.Faithful := restrictedYoneda_faithful hRel T
  obtain ⟨χ, hχ, bounds⟩ := exists_tagBounds hRel T hArity
  have hB1 (J : Type) [SmallCategory J] : D.IsClosedUnderLimitsOfShape J :=
    nerve_closedUnderLimits hRel T J
  obtain ⟨κ, hκ, _, hLP⟩ := LPAC.Problem13.problem13_presheaf G D hB1 χ
    (AxiomIndex hRel T) (axioms hRel T bounds hArity) (essentialImage_iff_models hRel T hArity bounds)
  have : IsLocallyPresentable.{0} D.FullSubcategory := ⟨κ, hκ, hLP⟩
  exact N.toEssImage.asEquivalence.symm.isLocallyPresentable

/-- Main theorem matching `LPAC.Challenges.Problem13Main.problem13_main` (`Theorem XIII.1.1`). -/
theorem problem13_main
    (Sig : MultiSignature.{0})
    (lam : Cardinal.{0}) [Fact lam.IsRegular]
    (ι : Type 0) (T : ι → InfSentence Sig lam) :
    let ModProp : ObjectProperty (MultiStruc Sig) :=
      fun A ↦ ∀ i : ι, (T i).Models A
    HasLimitsOfSize.{0, 0} ModProp.FullSubcategory →
    IsLocallyPresentable.{0} ModProp.FullSubcategory := by
  intro ModProp hComp
  obtain ⟨Sig', hRel, lam', hlam', hArity, ι', T', ⟨e⟩⟩ := exists_relational_equiv Sig lam ι T
  have hComp' : HasLimitsOfSize.{0, 0}
      (ObjectProperty.FullSubcategory (fun B : MultiStruc Sig' ↦ ∀ j : ι', (T' j).Models B)) :=
    Adjunction.has_limits_of_equivalence e.inverse
  have hLP' := isLocallyPresentable_of_purelyRelational Sig' hRel lam' hArity ι' T' hComp'
  exact e.symm.isLocallyPresentable

end


end LPAC.Problem13Main
