import LPAC.Solutions.Problem13.SubalgebraPower

open CategoryTheory CategoryTheory.Limits Cardinal LPAC.Defs

namespace LPAC.Problem13

open Set

noncomputable section

private abbrev Ctx (G : Type) [SmallCategory G] := SortedCtx (presheafSignature G)
private abbrev Formula {G : Type} [SmallCategory G] (χ : Cardinal) :=
  InfFormula (presheafSignature G) χ
private abbrev PresheafOp (G : Type) [SmallCategory G] := Σ a b : G, a ⟶ b

section SkolemClosure

variable {G : Type} [SmallCategory G] {χ : Cardinal} [Fact χ.IsRegular]

/-- Occurrences of subformulas, including the root, indexed in `Type 0`. -/
private def SubIdx {Γ : Ctx G} (φ : Formula χ Γ) : Type := by
  induction φ with
  | eq | rel => exact PUnit
  | not _ child => exact Option child
  | or _ _ children => exact Option (Σ i, children i)
  | exists' _ _ _ child => exact Option child

private def subformula {Γ : Ctx G} (φ : Formula χ Γ) :
    SubIdx φ → Σ Δ : Ctx G, Formula χ Δ := by
  induction φ with
  | eq t u => exact fun _ ↦ ⟨_, .eq t u⟩
  | rel r args => exact fun _ ↦ ⟨_, .rel r args⟩
  | not ψ child =>
      exact fun k ↦ match k with | none => ⟨_, .not ψ⟩ | some j => child j
  | or h ψ children =>
      exact fun k ↦ match k with | none => ⟨_, .or h ψ⟩ | some ⟨i, j⟩ => children i j
  | exists' h ws ψ child =>
      exact fun k ↦ match k with | none => ⟨_, .exists' h ws ψ⟩ | some j => child j

private theorem extend_small {Γ : Ctx G} {W : Type} {ws : W → G}
    (hΓ : #Γ.Var < χ) (hW : #W < χ) : #(Γ.extend W ws).Var < χ := by
  change #(Γ.Var ⊕ W) < χ
  rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
  exact Cardinal.add_lt_of_lt (Fact.out : χ.IsRegular).aleph0_le hΓ hW

private theorem subformula_small {Γ : Ctx G} (φ : Formula χ Γ) (hΓ : #Γ.Var < χ)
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

private abbrev Carrier (B : Gᵒᵖ ⥤ Type) := ∀ g : G, Set (B.obj (Opposite.op g))
private abbrev Tuple (B : Gᵒᵖ ⥤ Type) (Γ : Ctx G) :=
  Assignment Γ (presheafToStruc B)
private abbrev Subtuple {B : Gᵒᵖ ⥤ Type} (M : Carrier B) (Γ : Ctx G) :=
  ∀ x : Γ.Var, M (Γ.sortOf x)

private abbrev appendTuple {B : Gᵒᵖ ⥤ Type} {Γ : Ctx G} {W : Type} {ws : W → G}
    (a : Tuple B Γ) (b : ∀ w, B.obj (Opposite.op (ws w))) :
    Tuple B (Γ.extend W ws) :=
  fun x ↦ match x with | .inl v => a v | .inr w => b w

omit [Fact χ.IsRegular] in
private theorem realize_exists {B : Gᵒᵖ ⥤ Type} {Γ : Ctx G} {W : Type} {ws : W → G}
    (h : #W < χ) (ψ : Formula χ (Γ.extend W ws)) (a : Tuple B Γ) :
    (InfFormula.exists' h ws ψ).Realize a ↔
      ∃ b : ∀ w, B.obj (Opposite.op (ws w)), ψ.Realize (appendTuple a b) := by
  rw [InfFormula.Realize.eq_5 Γ a W h ws ψ]
  refine exists_congr fun b ↦ Iff.of_eq ?_
  apply congrArg (fun v ↦ ψ.Realize v)
  funext x
  cases x <;> rfl

/-- A possibly partial operation with a tuple of outputs. A Skolem rule is defined
exactly when its existential formula has a witness in the ambient presheaf. -/
private structure ClosureRule (B : Gᵒᵖ ⥤ Type) where
  input : Ctx G
  output : Ctx G
  domain : Tuple B input → Prop
  value : ∀ a, domain a → Tuple B output

private def ClosedUnder {B : Gᵒᵖ ⥤ Type} (M : Carrier B) (r : ClosureRule B) : Prop :=
  ∀ (a : Subtuple M r.input) (h : r.domain (fun x ↦ (a x).1)) (w : r.output.Var),
    r.value (fun x ↦ (a x).1) h w ∈ M (r.output.sortOf w)

private def totalRule {B : Gᵒᵖ ⥤ Type} (input : Ctx G) (g : G)
    (f : Tuple B input → B.obj (Opposite.op g)) : ClosureRule B :=
  ⟨input, ⟨PUnit, fun _ ↦ g⟩, fun _ ↦ True, fun a _ _ ↦ f a⟩

private def restrictionRule (B : Gᵒᵖ ⥤ Type) (p : PresheafOp G) : ClosureRule B :=
  totalRule ⟨PUnit, fun _ ↦ p.2.1⟩ p.1 (fun a ↦ B.map p.2.2.op (a PUnit.unit))

private noncomputable def skolemRule (B : Gᵒᵖ ⥤ Type) {Γ : Ctx G}
    (φ : Formula χ Γ) : ClosureRule B :=
  match φ with
  | .exists' _ ws ψ =>
      ⟨Γ, ⟨_, ws⟩, fun a ↦ ∃ b, ψ.Realize (appendTuple a b), fun _ h ↦ h.choose⟩
  | _ => ⟨Γ, SortedCtx.empty _, fun _ ↦ True, fun _ _ x ↦ PEmpty.elim x⟩

omit [Fact χ.IsRegular] in
private theorem skolemRule_input (B : Gᵒᵖ ⥤ Type) {Γ : Ctx G} (φ : Formula χ Γ) :
    (skolemRule B φ).input = Γ := by
  cases φ <;> rfl

private theorem skolemRule_output_small (B : Gᵒᵖ ⥤ Type) {Γ : Ctx G} (φ : Formula χ Γ) :
    #(skolemRule B φ).output.Var < χ := by
  have h : #PEmpty.{1} < χ := by
    rw [Cardinal.mk_pempty]
    exact Cardinal.aleph0_pos.trans_le (Fact.out : χ.IsRegular).aleph0_le
  cases φ <;> assumption

private def subpresheaf {B : Gᵒᵖ ⥤ Type} (M : Carrier B)
    (hM : ∀ p, ClosedUnder M (restrictionRule B p)) : Gᵒᵖ ⥤ Type where
  obj g := M g.unop
  map {g g'} p := TypeCat.ofHom fun x ↦
    ⟨B.map p x.1, hM ⟨g'.unop, g.unop, p.unop⟩ (fun _ ↦ x) trivial PUnit.unit⟩
  map_id _ := by ext x; exact ConcreteCategory.congr_hom (B.map_id _) x.1
  map_comp p q := by ext x; exact ConcreteCategory.congr_hom (B.map_comp p q) x.1

private def subpresheafInclusion {B : Gᵒᵖ ⥤ Type} (M : Carrier B)
    (hM : ∀ p, ClosedUnder M (restrictionRule B p)) : subpresheaf M hM ⟶ B where
  app _ := TypeCat.ofHom Subtype.val
  naturality _ _ _ := rfl

private theorem eval_subpresheaf {B : Gᵒᵖ ⥤ Type} {M : Carrier B}
    (hM : ∀ p, ClosedUnder M (restrictionRule B p)) {Γ : Ctx G}
    (a : Subtuple M Γ) {g : (presheafSignature G).SortIdx}
    (t : MultiTerm (presheafSignature G) Γ g) :
    ((t.eval (A := presheafToStruc (subpresheaf M hM)) a : M g)).1 =
      t.eval (A := presheafToStruc B) (fun x ↦ (a x).1) := by
  induction t with
  | var => rfl
  | app p args ih =>
      obtain ⟨g, g', p⟩ := p
      exact congrArg (B.map p.op) (ih PUnit.unit)

omit [Fact χ.IsRegular] in
private theorem realize_subpresheaf {B : Gᵒᵖ ⥤ Type} {M : Carrier B}
    (hM : ∀ p, ClosedUnder M (restrictionRule B p)) {Γ : Ctx G} (φ : Formula χ Γ)
    (hφ : ∀ k : SubIdx φ, ClosedUnder M (skolemRule B (subformula φ k).2))
    (a : Subtuple M Γ) :
    φ.Realize (A := presheafToStruc (subpresheaf M hM)) a ↔
      φ.Realize (A := presheafToStruc B) (fun x ↦ (a x).1) := by
  induction φ with
  | eq t u =>
      change t.eval (A := presheafToStruc (subpresheaf M hM)) a =
          u.eval (A := presheafToStruc (subpresheaf M hM)) a ↔
        t.eval (A := presheafToStruc B) (fun x ↦ (a x).1) =
          u.eval (A := presheafToStruc B) (fun x ↦ (a x).1)
      exact Subtype.val_injective.eq_iff.symm.trans
        (Iff.of_eq (congrArg₂ Eq (eval_subpresheaf hM a t) (eval_subpresheaf hM a u)))
  | rel r _ => exact PEmpty.elim r
  | not ψ ih => exact (ih (fun k ↦ hφ (some k)) a).not
  | or h ψ ih => exact exists_congr fun i ↦ ih i (fun k ↦ hφ (some ⟨i, k⟩)) a
  | @exists' Γ W hW ws ψ ih =>
      refine (realize_exists (B := subpresheaf M hM) hW ψ a).trans
        (Iff.trans ?_ (realize_exists (B := B) hW ψ (fun x ↦ (a x).1)).symm)
      have body := fun (b : ∀ w, M (ws w)) ↦
        ih (fun k ↦ hφ (some k)) (appendTuple (B := subpresheaf M hM) (ws := ws) a b)
      have append_coe (b : ∀ w, M (ws w)) :
          (fun x ↦ (appendTuple (B := subpresheaf M hM) (ws := ws) a b x).1) =
            appendTuple (B := B) (fun x ↦ (a x).1) (fun w ↦ (b w).1) := by
        funext x
        cases x <;> rfl
      constructor
      · rintro ⟨b, hb⟩
        exact ⟨fun w ↦ (b w).1, append_coe b ▸ (body b).mp hb⟩
      · intro hex
        let b : ∀ w, M (ws w) := fun w ↦ ⟨hex.choose w, hφ none a hex w⟩
        exact ⟨b, (body b).mpr (append_coe b ▸ hex.choose_spec)⟩

private theorem empty_small : #(SortedCtx.empty (presheafSignature G)).Var < χ := by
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

variable {B : Gᵒᵖ ⥤ Type} {R : Type}

private abbrev Application (rules : R → ClosureRule B) (M : Carrier B) :=
  Σ r, Σ _a : {a : Subtuple M (rules r).input // (rules r).domain (fun x ↦ (a x).1)},
    (rules r).output.Var

private def ruleOutput (rules : R → ClosureRule B) (M : Carrier B)
    (p : Application rules M) : Σ g, B.obj (Opposite.op g) :=
  ⟨(rules p.1).output.sortOf p.2.2,
    (rules p.1).value (fun x ↦ (p.2.1.1 x).1) p.2.1.2 p.2.2⟩

private def closureStep (rules : R → ClosureRule B) (M : Carrier B) : Carrier B :=
  fun g ↦ M g ∪ ((fun x : B.obj (Opposite.op g) ↦
    (⟨g, x⟩ : Σ g, B.obj (Opposite.op g))) ⁻¹' Set.range (ruleOutput rules M))

private theorem subset_closureStep (rules : R → ClosureRule B) (M : Carrier B) (g : G) :
    M g ⊆ closureStep rules M g := Set.subset_union_left

private theorem card_closureStep (rules : R → ClosureRule B) {ν : Cardinal}
    (hν : ℵ₀ ≤ ν) (hR : #R ≤ ν)
    (hin : ∀ r, #(rules r).input.Var ≤ ν) (hout : ∀ r, #(rules r).output.Var ≤ ν)
    {M : Carrier B} (hM : ∀ g, #(M g) ≤ 2 ^ ν) (g : G) :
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
    {o : Ordinal.{0}} (ho : Order.IsSuccLimit o) (g : G) :
    closureStages rules seed o g = ⋃ i : o.ToType, closureStages rules seed i g := by
  simp only [closureStages, Ordinal.limitRecOn_limit _ _ _ _ ho]

private theorem stages_mono (rules : R → ClosureRule B) (seed : Carrier B)
    (g : G) {a b : Ordinal.{0}} (hab : a ≤ b) :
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
  have hmem (g : G) (x : B.obj (Opposite.op g)) :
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
  let g : G := (rules r).output.sortOf w
  let value : B.obj (Opposite.op g) := (rules r).value (fun x ↦ (a x).1) ha w
  have hvalue : value ∈ closureStep rules (stage o) g :=
    Or.inr ⟨⟨r, ⟨a', ha⟩, w⟩, rfl⟩
  have hvalue' : value ∈ stage (o + 1) g :=
    (congrArg (fun M : Carrier B ↦ value ∈ M g) (closureStages_succ rules seed o)).mpr hvalue
  exact (hmem g value).mpr ⟨next, hnext_eq.symm ▸ hvalue'⟩

private abbrev FragmentIdx {ι : Type} (S : ι → InfSentence (presheafSignature G) χ) :=
  Σ i, SubIdx (S i)

private noncomputable def closureBase {ι : Type} (S : ι → InfSentence (presheafSignature G) χ)
    (lam : Cardinal) (O : Type) : Cardinal :=
  max χ (max #G (max #(PresheafOp G) (max #(FragmentIdx S) (max lam #O))))

/-- Lemma III.4.1 with additional closure rules. The cardinal bound depends on
their index type, so it can be chosen before the ambient presheaf and rules. -/
private theorem exists_closed_elementary {ι : Type} (S : ι → InfSentence (presheafSignature G) χ)
    (lam : Cardinal) {O : Type} (extra : O → ClosureRule B)
    (hin : ∀ o, #(extra o).input.Var < χ) (hout : ∀ o, #(extra o).output.Var < χ)
    (seed : Carrier B) (hseed : ∀ g, #(seed g) ≤ lam) :
    ∃ (M : Carrier B) (hM : ∀ p, ClosedUnder M (restrictionRule B p)),
      (∀ g, seed g ⊆ M g) ∧ (∀ g, #(M g) ≤ 2 ^ closureBase S lam O) ∧
      #(Σ g, M g) ≤ 2 ^ closureBase S lam O ∧
      (∀ o, ClosedUnder M (extra o)) ∧
      (∀ i, (S i).Models (presheafToStruc (subpresheaf M hM)) ↔
        (S i).Models (presheafToStruc B)) := by
  let ν := closureBase S lam O
  have hχ : χ ≤ ν := by simp [ν, closureBase]
  have hν := (Fact.out : χ.IsRegular).aleph0_le.trans hχ
  have hG : #G ≤ ν := by simp [ν, closureBase, le_max_iff]
  have hP : #(PresheafOp G) ≤ ν := by simp [ν, closureBase, le_max_iff]
  have hS : #(FragmentIdx S) ≤ ν := by simp [ν, closureBase, le_max_iff]
  have hO : #O ≤ ν := by simp [ν, closureBase, le_max_iff]
  have hlam : lam ≤ ν := by simp [ν, closureBase, le_max_iff]
  let R := PresheafOp G ⊕ (FragmentIdx S ⊕ O)
  let rules : R → ClosureRule B := fun r ↦ match r with
    | .inl p => restrictionRule B p
    | .inr (.inl ⟨i, k⟩) => skolemRule B (subformula (S i) k).2
    | .inr (.inr o) => extra o
  have hR : #R ≤ ν := by
    simp only [R, Cardinal.mk_sum, Cardinal.lift_id]
    exact (add_le_add hP ((add_le_add hS hO).trans_eq (Cardinal.add_eq_self hν))).trans_eq
      (Cardinal.add_eq_self hν)
  have h1 : #PUnit.{1} < χ := by
    simpa using Cardinal.one_lt_aleph0.trans_le (Fact.out : χ.IsRegular).aleph0_le
  have hinput (r : R) : #(rules r).input.Var < χ := by
    rcases r with p | (⟨i, k⟩ | o)
    · exact h1
    · change #(skolemRule B (subformula (S i) k).2).input.Var < χ
      rw [skolemRule_input]
      exact subformula_small (S i) empty_small k
    · exact hin o
  have houtput (r : R) : #(rules r).output.Var < χ := by
    rcases r with p | (⟨i, k⟩ | o)
    · exact h1
    · exact skolemRule_output_small _ _
    · exact hout o
  let M := closureStages rules seed χ.ord
  have hM (r : R) : ClosedUnder M (rules r) := closureStages_closed rules seed hinput r
  have hsize : ∀ g, #(M g) ≤ 2 ^ ν :=
    stages_small rules seed hν hχ hR hinput houtput
      (fun g ↦ (hseed g).trans (hlam.trans (Cardinal.cantor ν).le)) _ le_rfl
  refine ⟨M, fun p ↦ hM (.inl p), ?_, hsize,
    card_sigma_le (hν.trans (Cardinal.cantor ν).le) (hG.trans (Cardinal.cantor ν).le) hsize,
    fun o ↦ hM (.inr (.inr o)), fun i ↦ ?_⟩
  · intro g
    change seed g ⊆ closureStages rules seed χ.ord g
    simpa only [closureStages_zero] using
      stages_mono rules seed g (a := 0) (b := χ.ord) bot_le
  · have h := realize_subpresheaf (fun p ↦ hM (.inl p)) (S i)
      (fun k ↦ hM (.inr (.inl ⟨i, k⟩))) (fun x ↦ PEmpty.elim x)
    have heq : (fun x : (SortedCtx.empty (presheafSignature G)).Var ↦
        ((PEmpty.elim x : M ((SortedCtx.empty (presheafSignature G)).sortOf x))).1) =
        (fun x ↦ PEmpty.elim x) := by
      funext x
      exact PEmpty.elim x
    exact h.trans (Iff.of_eq (congrArg (fun a ↦ (S i).Realize a) heq))

end SkolemClosure

/-- Downward Löwenheim–Skolem for `L_{χ,χ}(Σ_G)` (`Lemma III.4.1` / `Lemma XIII.2.1`):
given a small fragment of `L_{χ,χ}(Σ_G)`-sentences and a cardinal bound `lam` on sortwise seeds,
there is a UNIFORM cardinal bound `μ` (independent of `B`) such that for any presheaf `B` and
sortwise seeds of size `≤ lam`, there is a subpresheaf `M ⊆ B` of sortwise size `≤ μ`
containing the seeds and agreeing with `B` on all sentences in `S`. -/
theorem exists_small_elementary_subpresheaf
    (G : Type 0) [SmallCategory G]
    (χ : Cardinal.{0}) [Fact χ.IsRegular]
    (ι : Type 0) (S : ι → InfSentence (presheafSignature G) χ)
    (lam : Cardinal.{0}) :
    ∃ μ : Cardinal.{0},
      ∀ (B : Gᵒᵖ ⥤ Type 0)
        (seed : ∀ g : G, Set (B.obj (Opposite.op g))),
        (∀ g, Cardinal.mk (seed g) ≤ lam) →
        ∃ (M : Gᵒᵖ ⥤ Type 0) (e : M ⟶ B),
          (∀ g, Function.Injective (e.app (Opposite.op g))) ∧
          (∀ g x, x ∈ seed g → x ∈ Set.range (e.app (Opposite.op g))) ∧
          (∀ g, Cardinal.mk (M.obj (Opposite.op g)) ≤ μ) ∧
          (∀ i : ι, (S i).Models (presheafToStruc M) ↔ (S i).Models (presheafToStruc B)) := by
  refine ⟨2 ^ closureBase S lam PEmpty, fun B seed hseed ↦ ?_⟩
  obtain ⟨M, hM, hsub, hsize, _, _, hS⟩ :=
    exists_closed_elementary S lam (B := B) (O := PEmpty) PEmpty.elim
      (fun o ↦ PEmpty.elim o) (fun o ↦ PEmpty.elim o) seed hseed
  refine ⟨subpresheaf M hM, subpresheafInclusion M hM, fun _ ↦ Subtype.val_injective,
    fun g x hx ↦ ⟨⟨x, hsub g hx⟩, rfl⟩, hsize, hS⟩

section ReducedPowers

variable {G : Type} [SmallCategory G] {χ : Cardinal}
variable {I : Type} (F : Filter I) {X : Type}

private def totalClass (r : I → X) : ReducedProdType F (fun _ ↦ X) :=
  Quotient.mk _ ⟨Set.univ, Filter.univ_mem, fun i ↦ r i⟩

private theorem totalClass_eq_iff (r t : I → X) :
    totalClass F r = totalClass F t ↔ {i : I | r i = t i} ∈ F := by
  constructor
  · intro h
    have he := Quotient.exact h
    exact Filter.mem_of_superset he fun _ ⟨_, _, heq⟩ ↦ heq
  · intro h
    apply Quotient.sound
    exact Filter.mem_of_superset h fun _ hi ↦ ⟨Set.mem_univ _, Set.mem_univ _, hi⟩

/-- Remark XIII.1.3. A partial section supplies its own default value on a
proper filter. This construction also handles sorts with no elements. -/
private theorem exists_totalRepresentative [F.NeBot] (b : ReducedProdType F (fun _ ↦ X)) :
    ∃ r : I → X, totalClass F r = b := by
  classical
  induction b using Quotient.inductionOn with
  | _ s =>
    obtain ⟨i₀, hi₀⟩ := Filter.nonempty_of_mem s.dom_mem
    let r : I → X := fun i ↦ if hi : i ∈ s.dom then s.val ⟨i, hi⟩ else s.val ⟨i₀, hi₀⟩
    refine ⟨r, Quotient.sound (Filter.mem_of_superset s.dom_mem fun i hi ↦ ?_)⟩
    exact ⟨Set.mem_univ i, hi, dite_eq_left hi⟩

private def representative [F.NeBot] (b : ReducedProdType F (fun _ ↦ X)) : I → X :=
  (exists_totalRepresentative F b).choose

private theorem totalClass_representative [F.NeBot] (b : ReducedProdType F (fun _ ↦ X)) :
    totalClass F (representative F b) = b :=
  (exists_totalRepresentative F b).choose_spec

private abbrev OpIdx (A : Gᵒᵖ ⥤ Type) (χ : Cardinal) :=
  Σ (s : Shape G χ) (g : G), PresheafTuple A s → A.obj (Opposite.op g)

private abbrev shapeCtx (s : Shape G χ) : Ctx G := ⟨s.1.1, s.1.2⟩

variable {A : Gᵒᵖ ⥤ Type} [F.NeBot]

private def reducedOperation (o : OpIdx A χ)
    (b : PresheafTuple (reducedProdPresheaf F (fun _ ↦ A)) o.1) :
    (reducedProdPresheaf F (fun _ ↦ A)).obj (Opposite.op o.2.1) :=
  totalClass F (fun i ↦ o.2.2 (fun k ↦ representative F (b k) i))

/-- The operation is independent of the representatives of the input tuple. -/
private theorem reducedOperation_eq (hF : IsFilterComplete χ F) (o : OpIdx A χ)
    (b : PresheafTuple (reducedProdPresheaf F (fun _ ↦ A)) o.1)
    (r : ∀ k : o.1.1.1, I → A.obj (Opposite.op (o.1.1.2 k)))
    (hr : ∀ k, totalClass F (r k) = b k) :
    totalClass F (fun i ↦ o.2.2 (fun k ↦ r k i)) = reducedOperation F o b := by
  apply (totalClass_eq_iff F _ _).mpr
  let E (k : o.1.1.1) := {i : I | r k i = representative F (b k) i}
  have hE (k : o.1.1.1) : E k ∈ F :=
    (totalClass_eq_iff F _ _).mp ((hr k).trans (totalClass_representative F (b k)).symm)
  refine Filter.mem_of_superset (hF _ o.1.2 E hE) fun i hi ↦ ?_
  exact congrArg o.2.2 (funext (Set.mem_iInter.mp hi))

/-- On any filter-large set, restriction of representatives is injective. -/
private theorem restrict_injective (J : Set I) (hJ : J ∈ F) (g : G) :
    Function.Injective (fun b : (reducedProdPresheaf F (fun _ ↦ A)).obj (Opposite.op g) ↦
      fun j : J ↦ representative F b j.1) := by
  intro b c heq
  have h := (totalClass_eq_iff F (representative F b) (representative F c)).mpr
    (Filter.mem_of_superset hJ fun i hi ↦ congrFun heq ⟨i, hi⟩)
  exact (totalClass_representative F b).symm.trans (h.trans (totalClass_representative F c))

private def reducedRule (o : OpIdx A χ) :
    ClosureRule (reducedProdPresheaf F (fun _ ↦ A)) :=
  totalRule (shapeCtx o.1) o.2.1 (reducedOperation F o)

variable [Fact χ.IsRegular]

private theorem reducedSubpresheaf_iso_image
    {M : Carrier (reducedProdPresheaf F (fun _ ↦ A))}
    (hM : ∀ p, ClosedUnder M (restrictionRule (reducedProdPresheaf F (fun _ ↦ A)) p))
    (hclosed : ∀ o : OpIdx A χ, ClosedUnder M (reducedRule F o))
    (J : Set I) (hJ : J ∈ F)
    (agree : ∀ (o : OpIdx A χ) (b : Subtuple M (shapeCtx o.1)) (j : J),
      o.2.2 (fun k ↦ representative F (b k).1 j.1) =
        representative F (reducedOperation F o (fun k ↦ (b k).1)) j.1) :
    ∃ H : AllOpSubalgebra A χ J, Nonempty (subpresheaf M hM ≅ H.toPresheaf) := by
  classical
  let embed (g : G) (b : M g) : J → A.obj (Opposite.op g) :=
    fun j ↦ representative F b.1 j.1
  let applyOp (o : OpIdx A χ) (b : Subtuple M (shapeCtx o.1)) : M o.2.1 :=
    ⟨reducedOperation F o (fun k ↦ (b k).1), hclosed o b trivial PUnit.unit⟩
  let H : AllOpSubalgebra A χ J :=
    { carrier := fun g ↦ Set.range (embed g)
      closed_op := by
        intro s g f t ht
        choose b hb using ht
        let o : OpIdx A χ := ⟨s, g, f⟩
        refine ⟨applyOp o b, ?_⟩
        funext j
        exact (agree o b j).symm.trans (congrArg f (funext fun k ↦ congrFun (hb k) j)) }
  have hinj (g : G) : Function.Injective (embed g) := fun _ _ h ↦
    Subtype.ext (restrict_injective (A := A) F J hJ g h)
  refine ⟨H, ⟨NatIso.ofComponents
    (fun g : Gᵒᵖ ↦ (Equiv.ofInjective (embed g.unop) (hinj g.unop)).toIso) ?_⟩⟩
  intro g g' p
  ext b
  apply Subtype.ext
  funext j
  have hχ : (1 : Cardinal) < χ :=
    Cardinal.one_lt_aleph0.trans_le (Fact.out : χ.IsRegular).aleph0_le
  let : Nonempty χ.out := Cardinal.mk_ne_zero_iff.mp (by
    rw [Cardinal.mk_out]
    exact ne_of_gt (zero_lt_one.trans hχ))
  let x₀ : χ.out := Classical.arbitrary _
  let s : Shape G χ := ⟨⟨{x₀}, fun _ ↦ g.unop⟩, by simpa using hχ⟩
  let o : OpIdx A χ :=
    ⟨s, g'.unop, fun t ↦ A.map p (t ⟨x₀, Set.mem_singleton x₀⟩)⟩
  let B := reducedProdPresheaf F (fun _ ↦ A)
  have hmap : B.map p b.1 = reducedOperation F o (fun _ ↦ b.1) := by
    change B.map p b.1 = B.map p (totalClass F (representative F b.1))
    exact congrArg (B.map p) (totalClass_representative F b.1).symm
  exact (congrArg (fun c ↦ representative F c j.1) hmap).trans (agree o (fun _ ↦ b) j).symm

end ReducedPowers

/-- Stage 2 (`Lemma XIII.4.1` in `latex/chapters/13.tex`):
For every `A ∈ D`, there exists a cardinal `κ_A` such that for every nonempty `I : Type 0`
and every proper `κ_A`-complete filter `F` on `I`, the reduced power `reducedProdPresheaf F (fun _ ↦ A)`
belongs to `D`. -/
theorem reduced_power_mem
    (G : Type 0) [SmallCategory G]
    (D : ObjectProperty (Gᵒᵖ ⥤ Type 0))
    [D.IsClosedUnderIsomorphisms]
    (hB1 : ∀ (J : Type 0) [SmallCategory J], D.IsClosedUnderLimitsOfShape J)
    (χ : Cardinal.{0}) [Fact χ.IsRegular]
    (ι : Type 0) (S : ι → InfSentence (presheafSignature G) χ)
    (hB2 : ∀ P : Gᵒᵖ ⥤ Type 0, D P ↔ ∀ i : ι, (S i).Models (presheafToStruc P))
    (A : Gᵒᵖ ⥤ Type 0) (hA : D A) :
    ∃ κA : Cardinal.{0}, ∀ (I : Type 0) [Nonempty I] (F : Filter I) [F.NeBot],
      IsFilterComplete κA F →
      D (reducedProdPresheaf F (fun _ ↦ A)) := by
  let ν := closureBase S 0 (OpIdx A χ)
  let μ : Cardinal := 2 ^ ν
  have hχν : χ ≤ ν := by simp [ν, closureBase]
  have hν := (Fact.out : χ.IsRegular).aleph0_le.trans hχν
  have hμ := hν.trans (Cardinal.cantor ν).le
  have hχμ := hχν.trans (Cardinal.cantor ν).le
  have hO : #(OpIdx A χ) ≤ ν := by simp [ν, closureBase, le_max_iff]
  refine ⟨Order.succ μ, fun I _ F _ hF ↦ ?_⟩
  let B := reducedProdPresheaf F (fun _ ↦ A)
  obtain ⟨M, hM, _, hsize, _, hclosed, hS⟩ :=
    exists_closed_elementary S 0 (B := B) (reducedRule F)
      (fun o ↦ o.1.2)
      (fun _ ↦ by
        change #PUnit.{1} < χ
        simpa using Cardinal.one_lt_aleph0.trans_le (Fact.out : χ.IsRegular).aleph0_le)
      (fun _ ↦ ∅) (fun _ ↦ by simp)
  let P := Σ o : OpIdx A χ, Subtuple M (shapeCtx o.1)
  have hP : #P ≤ μ := card_sigma_le hμ (hO.trans (Cardinal.cantor ν).le) fun o ↦
    card_tuple_le hν (o.1.2.le.trans hχν) (fun k ↦ hsize (o.1.1.2 k))
  have hFχ : IsFilterComplete χ F :=
    fun W hW E hE ↦ hF W (hW.trans_le (hχμ.trans (Order.le_succ μ))) E hE
  let E (p : P) : Set I :=
    {i | p.1.2.2 (fun k ↦ representative F (p.2 k).1 i) =
      representative F (reducedOperation F p.1 (fun k ↦ (p.2 k).1)) i}
  have hE (p : P) : E p ∈ F := by
    apply (totalClass_eq_iff F _ _).mp
    exact (reducedOperation_eq F hFχ p.1 (fun k ↦ (p.2 k).1) _
      (fun k ↦ totalClass_representative F (p.2 k).1)).trans
      (totalClass_representative F _).symm
  let J := ⋂ p, E p
  have hJ : J ∈ F := hF P (hP.trans_lt (Order.lt_succ μ)) E hE
  let : Nonempty J := (Filter.nonempty_of_mem hJ).to_subtype
  obtain ⟨H, ⟨e⟩⟩ := reducedSubpresheaf_iso_image F hM hclosed J hJ
    (fun o b j ↦ Set.mem_iInter.mp j.2 ⟨o, b⟩)
  have hH := subalgebra_power_mem G D hB1 χ ι S hB2 A hA J H
  have hD : D (subpresheaf M hM) := D.prop_of_iso e.symm hH
  exact (hB2 B).mpr fun i ↦ (hS i).mp ((hB2 _).mp hD i)

end

end LPAC.Problem13
