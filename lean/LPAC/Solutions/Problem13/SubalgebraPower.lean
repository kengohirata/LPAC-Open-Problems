import LPAC.Solutions.Problem13.Defs

open CategoryTheory CategoryTheory.Limits Cardinal LPAC.Defs

namespace LPAC.Problem13

open Set

private abbrev Cell {E V : Type} (p : E → V) (v : V) : Type :=
  {e : E // p e = v}

private def SameCells {E V : Type} (δ : Cardinal) (p q : E → V) : Prop :=
  ∀ v, min #(Cell p v) δ = min #(Cell q v) δ

private theorem sum_le_of_le {I : Type} {δ : Cardinal} (hδ : ℵ₀ ≤ δ)
    (hI : #I ≤ δ) (f : I → Cardinal) (hf : ∀ i, f i ≤ δ) :
    Cardinal.sum f ≤ δ := by
  calc
    Cardinal.sum f ≤ #I * ⨆ i, f i := Cardinal.sum_le_mk_mul_iSup f
    _ ≤ δ * δ := mul_le_mul' hI (ciSup_le' hf)
    _ = δ := Cardinal.mul_eq_self hδ

private theorem union_le_of_le {E I : Type} {δ : Cardinal} (hδ : ℵ₀ ≤ δ)
    (hI : #I ≤ δ) (s : I → Set E) (hs : ∀ i, #(s i) ≤ δ) :
    #(⋃ i, s i) ≤ δ :=
  Cardinal.mk_iUnion_le_sum_mk.trans (sum_le_of_le hδ hI _ hs)

/-- Split one target cell. In a large cell, reserve a block for every value,
including the default, so that the default has at least `δ` occurrences. -/
private theorem splitCell {X Y Z : Type} {δ : Cardinal}
    (hδ : δ.IsRegular) (hZ : #Z < δ) (defaultValue : Z)
    (hXY : min #X δ = min #Y δ) (t : X → Z) :
    ∃ (z₀ : Z) (w : Y → Z),
      (∀ z, min #(Cell t z) δ = min #(Cell w z) δ) ∧ #( {y : Y | w y ≠ z₀} ) ≤ δ := by
  classical
  by_cases hx : #X < δ
  · have hy : #Y < δ := by
      by_contra! hy
      rw [min_eq_left hx.le, min_eq_right hy] at hXY
      exact hx.ne hXY
    rw [min_eq_left hx.le, min_eq_left hy.le] at hXY
    let e : Y ≃ X := (Cardinal.eq.mp hXY.symm).some
    refine ⟨defaultValue, t ∘ e, fun z ↦ ?_, (Cardinal.mk_subtype_le _).trans hy.le⟩
    exact congrArg (fun c ↦ min c δ)
      (Cardinal.mk_preimage_equiv e {x : X | t x = z}).symm
  · have hx' : δ ≤ #X := le_of_not_gt hx
    have hy : δ ≤ #Y := by
      rw [min_eq_right hx'] at hXY
      exact hXY.le.trans (min_le_left _ _)
    have hlarge : ∃ z, δ ≤ #(Cell t z) := by
      by_contra! h
      have hs := Cardinal.sum_lt_of_isRegular hδ hZ h
      have he : Cardinal.sum (fun z ↦ #(Cell t z)) = #X := by
        rw [← Cardinal.mk_sigma]
        exact Cardinal.mk_congr (Equiv.sigmaFiberEquiv t)
      exact hx (he ▸ hs)
    obtain ⟨z₀, hz₀⟩ := hlarge
    let c (z : Z) : Cardinal := min #(Cell t z) δ
    let Blocks := Σ z, (c z).out
    have hBlocks : #Blocks ≤ δ := by
      rw [Cardinal.mk_sigma]
      exact sum_le_of_le hδ.aleph0_le hZ.le _ fun z ↦ by
        rw [Cardinal.mk_out]
        exact min_le_right _ _
    let i : Blocks ↪ Y := (Cardinal.le_def _ _ |>.mp (hBlocks.trans hy)).some
    let w : Y → Z := Function.extend i Sigma.fst (fun _ ↦ z₀)
    have hwi (b : Blocks) : w (i b) = b.1 :=
      i.injective.extend_apply Sigma.fst _ b
    have hex {y : Y} (h : w y ≠ z₀) : ∃ b, i b = y := by
      by_contra hn
      exact h (Function.extend_apply' Sigma.fst _ y hn)
    refine ⟨z₀, w, fun z ↦ ?_, ?_⟩
    · have lower : c z ≤ #(Cell w z) := by
        rw [← Cardinal.mk_out (c z)]
        exact Cardinal.mk_le_of_injective
          (f := fun b : (c z).out ↦ (⟨i ⟨z, b⟩, hwi ⟨z, b⟩⟩ : Cell w z))
          (fun _ _ h ↦ by cases i.injective (congrArg Subtype.val h); rfl)
      change c z = min #(Cell w z) δ
      refine le_antisymm (le_min lower (min_le_right _ _)) ?_
      by_cases hz : z = z₀
      · subst z
        change min #(Cell w z₀) δ ≤ min #(Cell t z₀) δ
        rw [min_eq_right hz₀]
        exact min_le_right _ _
      · have pre (y : Cell w z) : ∃ b : (c z).out, i ⟨z, b⟩ = y.1 := by
          obtain ⟨⟨v, b⟩, hb⟩ := hex (y.2.trans_ne hz)
          have hv : v = z := (hwi ⟨v, b⟩).symm.trans (hb ▸ y.2)
          subst v
          exact ⟨b, hb⟩
        have upper := Cardinal.mk_le_of_injective
          (f := fun y ↦ (pre y).choose) (fun a b h ↦ Subtype.ext <|
            (pre a).choose_spec.symm.trans ((congrArg (fun k ↦ i ⟨z, k⟩) h).trans
              (pre b).choose_spec))
        rw [Cardinal.mk_out] at upper
        exact (min_le_left _ _).trans upper
    · exact (Cardinal.mk_le_mk_of_subset (t := Set.range i) (fun _ h ↦ hex h)).trans
        (Cardinal.mk_range_le.trans hBlocks)

private def pairedCell {E V Z : Type} (p : E → V) (t : E → Z) (v : V) (z : Z) :
    Cell (fun e ↦ (p e, t e)) (v, z) ≃ Cell (fun e : Cell p v ↦ t e.1) z where
  toFun e := ⟨⟨e.1, congrArg Prod.fst e.2⟩, congrArg Prod.snd e.2⟩
  invFun e := ⟨e.1.1, Prod.ext e.1.2 e.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Extend matching tuples by a new block of values, with a bounded set of
exceptions to a default chosen as a function of the old tuple. -/
private theorem extendCells {E V Z : Type} [Nonempty E] {δ : Cardinal}
    (hδ : δ.IsRegular) (hV : #V ≤ δ) (hZ : #Z < δ)
    {p q : E → V} (hpq : SameCells δ p q) (t : E → Z) :
    ∃ (z₀ : V → Z) (w : E → Z),
      SameCells δ (fun e ↦ (p e, t e)) (fun e ↦ (q e, w e)) ∧
        #({e : E | w e ≠ z₀ (q e)}) ≤ δ := by
  classical
  -- A coordinate of the witness supplies a default even when sorts may be empty.
  choose z₀ w hw hbad using fun v ↦
    splitCell hδ hZ (t (Classical.arbitrary E)) (hpq v) (fun e : Cell p v ↦ t e.1)
  let w' (e : E) : Z := w (q e) ⟨e, rfl⟩
  have hw' (v : V) (e : Cell q v) : w' e.1 = w v e := by
    obtain ⟨e, rfl⟩ := e
    rfl
  refine ⟨z₀, w', ?_, ?_⟩
  · rintro ⟨v, z⟩
    rw [Cardinal.mk_congr (pairedCell p t v z), Cardinal.mk_congr (pairedCell q w' v z)]
    have he : (fun e : Cell q v ↦ w' e.1) = w v := funext (hw' v)
    rw [he]
    exact hw v z
  · let bad (v : V) := {e : Cell q v // w v e ≠ z₀ v}
    calc
      #({e : E | w' e ≠ z₀ (q e)}) ≤ #(Σ v, bad v) :=
        Cardinal.mk_le_of_injective
          (f := fun e ↦ ⟨q e.1, ⟨⟨e.1, rfl⟩, e.2⟩⟩)
          (fun _ _ h ↦ Subtype.ext (congrArg (fun a : Σ v, bad v ↦ a.2.1.1) h))
      _ ≤ δ := by
        rw [Cardinal.mk_sigma]
        exact sum_le_of_le hδ.aleph0_le hV _ hbad

section Presheaves

variable {G : Type} [SmallCategory G]
variable {A : Gᵒᵖ ⥤ Type} {J : Type} {χ : Cardinal} [Fact χ.IsRegular]

private abbrev Deviations {X Y : Type} (f g : X → Y) : Set X :=
  {x | f x ≠ g x}

private def thickening (H : AllOpSubalgebra A χ J) (U : Type) (δ : Cardinal) :
    Gᵒᵖ ⥤ Type where
  obj g := {f : J × U → A.obj g // ∃ h : H.toPresheaf.obj g, #(Deviations f (h.1 ∘ Prod.fst)) ≤ δ}
  map {g g'} p := TypeCat.ofHom fun f ↦
    ⟨fun e ↦ A.map p (f.1 e), by
      obtain ⟨h, hh⟩ := f.2
      refine ⟨H.toPresheaf.map p h, (Cardinal.mk_le_mk_of_subset ?_).trans hh⟩
      exact fun _ hn he ↦ hn (congrArg (A.map p) he)⟩
  map_id _ := by ext f e; simp
  map_comp _ _ := by ext f e; simp

private def powerProjection (B : Gᵒᵖ ⥤ Type) {E : Type} (e : E) :
    powerPresheaf B E ⟶ B where
  app _ := TypeCat.ofHom fun f ↦ f e
  naturality _ _ _ := rfl

private def thickeningInclusion (H : AllOpSubalgebra A χ J) (U : Type) (δ : Cardinal) :
    thickening H U δ ⟶ powerPresheaf A (J × U) where
  app _ := TypeCat.ofHom Subtype.val
  naturality _ _ _ := rfl

private theorem power_mem (D : ObjectProperty (Gᵒᵖ ⥤ Type)) (B : Gᵒᵖ ⥤ Type)
    (E : Type) [D.IsClosedUnderLimitsOfShape (Discrete E)] (hB : D B) :
    D (powerPresheaf B E) := by
  let F : Fan (fun _ : E ↦ B) := Fan.mk (powerPresheaf B E) (powerProjection B)
  let lift (s : Fan (fun _ : E ↦ B)) : s.pt ⟶ powerPresheaf B E :=
    { app := fun g ↦ TypeCat.ofHom fun x e ↦ (s.proj e).app g x
      naturality := fun g g' p ↦ by
        ext x
        funext e
        exact ConcreteCategory.congr_hom ((s.proj e).naturality p) x }
  apply D.prop_of_isLimit (c := F) _ (fun _ ↦ hB)
  refine Fan.IsLimit.mk F lift (fun _ _ ↦ rfl) ?_
  intro s m hm
  ext g x
  funext e
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (hm e) g) x

private abbrev Ctx (G : Type) [SmallCategory G] := SortedCtx (presheafSignature G)

private abbrev At {B : Gᵒᵖ ⥤ Type} {E : Type} {Γ : Ctx G}
    (π : E → (B ⟶ A)) (a : Assignment Γ (presheafToStruc B)) (e : E) :
    Assignment Γ (presheafToStruc A) :=
  fun x ↦ (π e).app _ (a x)

private theorem eval_coordinate {B : Gᵒᵖ ⥤ Type} (η : B ⟶ A) {Γ : Ctx G}
    (a : Assignment Γ (presheafToStruc B)) {s : (presheafSignature G).SortIdx}
    (t : MultiTerm (presheafSignature G) Γ s) :
    η.app (Opposite.op s) (t.eval a) =
      t.eval (A := presheafToStruc A) (fun x ↦ η.app _ (a x)) := by
  induction t with
  | var => rfl
  | app f args ih =>
      obtain ⟨g, g', p⟩ := f
      change η.app (Opposite.op g) (B.map p.op ((args PUnit.unit).eval a)) =
        A.map p.op ((args PUnit.unit).eval (A := presheafToStruc A) (fun x ↦ η.app _ (a x)))
      rw [← ih PUnit.unit]
      exact ConcreteCategory.congr_hom (η.naturality p.op) _

private theorem eval_eq_iff {B : Gᵒᵖ ⥤ Type} {E : Type} (π : E → (B ⟶ A))
    (hπ : ∀ g : G, Function.Injective (fun x : B.obj (Opposite.op g) ↦
      fun e ↦ (π e).app (Opposite.op g) x))
    {Γ : Ctx G} (a : Assignment Γ (presheafToStruc B)) {s : (presheafSignature G).SortIdx}
    (t t' : MultiTerm (presheafSignature G) Γ s) :
    t.eval a = t'.eval a ↔
      ∀ v, Nonempty (Cell (At π a) v) → t.eval v = t'.eval v := by
  constructor
  · rintro h v ⟨⟨e, rfl⟩⟩
    rw [← eval_coordinate (π e) a t, ← eval_coordinate (π e) a t', h]
  · intro h
    apply hπ s
    funext e
    change (π e).app (Opposite.op s) (t.eval a) = (π e).app (Opposite.op s) (t'.eval a)
    rw [eval_coordinate (π e) a t, eval_coordinate (π e) a t']
    exact h (At π a e) ⟨⟨e, rfl⟩⟩

private theorem SameCells.nonempty_iff {E V : Type} {δ : Cardinal} (hδ : 0 < δ)
    {p q : E → V} (h : SameCells δ p q) (v : V) :
    Nonempty (Cell p v) ↔ Nonempty (Cell q v) := by
  simpa only [← Cardinal.mk_ne_zero_iff, ← pos_iff_ne_zero,
    lt_min_iff, hδ, and_true] using
    (show 0 < min #(Cell p v) δ ↔ 0 < min #(Cell q v) δ from by rw [h v])

private abbrev Append {B : Gᵒᵖ ⥤ Type} {Γ : Ctx G} {K : Type} {ws : K → G}
    (a : Assignment Γ (presheafToStruc B)) (b : ∀ k, B.obj (Opposite.op (ws k))) :
    Assignment (Γ.extend K ws) (presheafToStruc B) :=
  fun x ↦ match x with | .inl v => a v | .inr k => b k

omit [Fact χ.IsRegular] in
private theorem realize_exists_append {B : Gᵒᵖ ⥤ Type} {Γ : Ctx G} {K : Type}
    {ws : K → G} (hK : #K < χ) (ψ : InfFormula (presheafSignature G) χ (Γ.extend K ws))
    (a : Assignment Γ (presheafToStruc B)) :
    (InfFormula.exists' hK ws ψ).Realize a ↔
      ∃ b : ∀ k, B.obj (Opposite.op (ws k)), ψ.Realize (Append a b) := by
  rw [InfFormula.Realize.eq_5 Γ a K hK ws ψ]
  refine exists_congr fun b ↦ Iff.of_eq ?_
  apply congrArg (fun a ↦ ψ.Realize a)
  funext x
  cases x <;> rfl

private def splitAssignment {Γ : Ctx G} {K : Type} {ws : K → G} :
    Assignment (Γ.extend K ws) (presheafToStruc A) ≃
      Assignment Γ (presheafToStruc A) × (∀ k, A.obj (Opposite.op (ws k))) where
  toFun v := (fun x ↦ v (.inl x), fun k ↦ v (.inr k))
  invFun v := Append v.1 v.2
  left_inv v := by funext x; cases x <;> rfl
  right_inv _ := rfl

private theorem sameCells_append {B C : Gᵒᵖ ⥤ Type} {E K : Type} {δ : Cardinal}
    (π : E → (B ⟶ A)) (π' : E → (C ⟶ A)) {Γ : Ctx G} {ws : K → G}
    (a : Assignment Γ (presheafToStruc B)) (a' : Assignment Γ (presheafToStruc C))
    (b : ∀ k, B.obj (Opposite.op (ws k))) (b' : ∀ k, C.obj (Opposite.op (ws k)))
    (h : SameCells δ (fun e ↦ (At π a e, fun k ↦ (π e).app _ (b k)))
      (fun e ↦ (At π' a' e, fun k ↦ (π' e).app _ (b' k)))) :
    SameCells δ (At π (Append a b)) (At π' (Append a' b')) := by
  intro v
  let split := splitAssignment (A := A) (Γ := Γ) (ws := ws)
  have card (p : E → Assignment (Γ.extend K ws) (presheafToStruc A)) :
      #(Cell p v) = #(Cell (split ∘ p) (split v)) :=
    Cardinal.mk_congr (Equiv.subtypeEquivRight fun _ ↦ split.injective.eq_iff.symm)
  rw [card, card]
  exact h (split v)

private theorem closed_context_op (H : AllOpSubalgebra A χ J) {Γ : Ctx G}
    (hΓ : #Γ.Var < χ) {g : G} (f : Assignment Γ (presheafToStruc A) → A.obj (Opposite.op g))
    (a : Assignment Γ (presheafToStruc H.toPresheaf)) :
    (fun j ↦ f (fun x ↦ (a x).1 j)) ∈ H.carrier g := by
  classical
  let i : Γ.Var ↪ χ.out := (Cardinal.le_def _ _ |>.mp (by simpa using hΓ.le)).some
  let e : Γ.Var ≃ Set.range i := Equiv.ofInjective i i.injective
  let s : Shape G χ := ⟨⟨Set.range i, fun k ↦ Γ.sortOf (e.symm k)⟩,
    (Cardinal.mk_congr e).symm.trans_lt hΓ⟩
  let op : PresheafTuple A s → A.obj (Opposite.op g) :=
    fun v ↦ f (fun x ↦ e.symm_apply_apply x ▸ v (e x))
  have h := H.closed_op s g op (fun k ↦ (a (e.symm k)).1) (fun k ↦ (a (e.symm k)).2)
  have heq (j : J) : op (fun k ↦ (a (e.symm k)).1 j) = f (fun x ↦ (a x).1 j) := by
    unfold op
    apply congrArg f
    funext x
    exact (show ∀ (y : Γ.Var) (hy : y = x), (hy ▸ (a y).1 j) = (a x).1 j from
      fun y hy ↦ by subst y; rfl) _ _
  exact (funext heq) ▸ h

private theorem tuple_cardinal_le (τ : Cardinal) (hτ : ℵ₀ ≤ τ)
    (hA : ∀ g : G, #(A.obj (Opposite.op g)) ≤ τ)
    {I : Type} (s : I → G) (hI : #I ≤ τ) :
    #(∀ i, A.obj (Opposite.op (s i))) ≤ 2 ^ τ := by
  calc
    #(∀ i, A.obj (Opposite.op (s i))) = Cardinal.prod (fun i ↦ #(A.obj (Opposite.op (s i)))) :=
      Cardinal.mk_pi _
    _ ≤ Cardinal.prod (fun _ : I ↦ τ) := Cardinal.prod_le_prod _ _ fun i ↦ hA (s i)
    _ = τ ^ #I := Cardinal.prod_const' _ _
    _ ≤ (2 ^ τ) ^ #I := Cardinal.power_le_power_right (Cardinal.cantor τ).le
    _ ≤ (2 ^ τ) ^ τ := Cardinal.power_le_power_left
      (ne_of_gt (Cardinal.aleph0_pos.trans_le hτ |>.trans (Cardinal.cantor τ))) hI
    _ = 2 ^ τ := by rw [← Cardinal.power_mul, Cardinal.mul_eq_self hτ]

variable {U : Type} {δ : Cardinal}

private abbrev fullEval (e : J × U) : powerPresheaf A (J × U) ⟶ A :=
  powerProjection A e

private abbrev thickEval (H : AllOpSubalgebra A χ J) (e : J × U) :
    thickening H U δ ⟶ A :=
  thickeningInclusion H U δ ≫ fullEval e

private theorem forthAssignment [Nonempty J] [Nonempty U] (H : AllOpSubalgebra A χ J)
    (hδ : δ.IsRegular) (hχδ : χ ≤ δ) {Γ : Ctx G} (hΓ : #Γ.Var < χ)
    {K : Type} {ws : K → G} (hV : #(Assignment Γ (presheafToStruc A)) ≤ δ)
    (hZ : #(∀ k, A.obj (Opposite.op (ws k))) < δ)
    (a : Assignment Γ (presheafToStruc (powerPresheaf A (J × U))))
    (a' : Assignment Γ (presheafToStruc (thickening H U δ)))
    (h : SameCells δ (At fullEval a) (At (thickEval H) a'))
    (b : ∀ k, (powerPresheaf A (J × U)).obj (Opposite.op (ws k))) :
    ∃ b' : ∀ k, (thickening H U δ).obj (Opposite.op (ws k)),
      SameCells δ (At fullEval (Append a b)) (At (thickEval H) (Append a' b')) := by
  classical
  obtain ⟨z₀, w, hw, hbad⟩ := extendCells hδ hV hZ h (fun e k ↦ b k e)
  choose a₀ ha₀ using fun x ↦ (a' x).2
  -- Away from both exceptional sets, the new tuple is computed from the pullbacks.
  let D₁ := ⋃ x, Deviations (a' x).1 ((a₀ x).1 ∘ Prod.fst)
  let D₂ := {e | w e ≠ z₀ (At (thickEval H) a' e)}
  have hD₁ : #D₁ ≤ δ := union_le_of_le hδ.aleph0_le (hΓ.le.trans hχδ) _ ha₀
  have hD : #(D₁ ∪ D₂ : Set (J × U)) ≤ δ := by
    calc
      _ ≤ #D₁ + #D₂ := Cardinal.mk_union_le _ _
      _ ≤ δ + δ := add_le_add hD₁ hbad
      _ = δ := Cardinal.add_eq_self hδ.aleph0_le
  let b₀ (k : K) : H.toPresheaf.obj (Opposite.op (ws k)) :=
    ⟨fun j ↦ z₀ (fun x ↦ (a₀ x).1 j) k, closed_context_op H hΓ (fun v ↦ z₀ v k) a₀⟩
  let b' (k : K) : (thickening H U δ).obj (Opposite.op (ws k)) :=
    ⟨fun e ↦ w e k, ⟨b₀ k, (Cardinal.mk_le_mk_of_subset (t := D₁ ∪ D₂) (by
      intro e he
      by_contra hn
      have h₁ : e ∉ D₁ := fun hm ↦ hn (Or.inl hm)
      have h₂ : w e = z₀ (At (thickEval H) a' e) :=
        not_ne_iff.mp (fun hm ↦ hn (Or.inr hm))
      have heq : At (thickEval H) a' e = fun x ↦ (a₀ x).1 e.1 := by
        funext x
        exact not_ne_iff.mp (fun hm ↦ h₁ (Set.mem_iUnion.mpr ⟨x, hm⟩))
      exact he (congrFun (h₂.trans (congrArg z₀ heq)) k))).trans hD⟩⟩
  exact ⟨b', sameCells_append fullEval (thickEval H) a a' b b' hw⟩

private theorem realize_thickening [Nonempty J] [Nonempty U] (H : AllOpSubalgebra A χ J)
    (hδ : δ.IsRegular) (hχδ : χ ≤ δ)
    (bound : ∀ {I : Type} (s : I → G), #I < χ → #(∀ i, A.obj (Opposite.op (s i))) < δ)
    {Γ : Ctx G} (φ : InfFormula (presheafSignature G) χ Γ)
    (hΓ : #Γ.Var < χ)
    (a : Assignment Γ (presheafToStruc (powerPresheaf A (J × U))))
    (a' : Assignment Γ (presheafToStruc (thickening H U δ)))
    (h : SameCells δ (At fullEval a) (At (thickEval H) a')) :
    φ.Realize a ↔ φ.Realize a' := by
  induction φ with
  | @eq Γ g t t' =>
      refine (eval_eq_iff fullEval (fun _ ↦ Function.injective_id) a t t').trans
        (Iff.trans ?_ (eval_eq_iff (thickEval H) (fun _ ↦ Subtype.val_injective) a' t t').symm)
      exact forall_congr' fun v ↦
        imp_congr (h.nonempty_iff (Cardinal.aleph0_pos.trans_le hδ.aleph0_le) v) Iff.rfl
  | rel r _ => exact PEmpty.elim r
  | not ψ ih =>
      exact (ih hΓ a a' h).not
  | or _ ψ ih =>
      exact exists_congr fun i ↦ ih i hΓ a a' h
  | @exists' Γ K hK ws ψ ih =>
      have hΓ' : #(Γ.extend K ws).Var < χ := by
        change #(Γ.Var ⊕ K) < χ
        rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
        exact Cardinal.add_lt_of_lt (Fact.out : χ.IsRegular).aleph0_le hΓ hK
      rw [realize_exists_append hK ψ a, realize_exists_append hK ψ a']
      constructor
      · rintro ⟨b, hb⟩
        obtain ⟨b', h'⟩ :=
          forthAssignment H hδ hχδ hΓ (bound Γ.sortOf hΓ).le (bound ws hK) a a' h b
        exact ⟨b', (ih hΓ' (Append a b) (Append a' b') h').mp hb⟩
      · rintro ⟨b', hb'⟩
        obtain ⟨_, w, hw, _⟩ := extendCells hδ (bound Γ.sortOf hΓ).le (bound ws hK)
          (fun v ↦ (h v).symm) (fun e k ↦ (b' k).1 e)
        let b (k : K) : (powerPresheaf A (J × U)).obj (Opposite.op (ws k)) := fun e ↦ w e k
        have h' := sameCells_append (thickEval H) fullEval a' a b' b hw
        exact ⟨b, (ih hΓ' (Append a b) (Append a' b') (fun v ↦ (h' v).symm)).mpr hb'⟩

private def inflate (H : AllOpSubalgebra A χ J) : H.toPresheaf ⟶ thickening H U δ where
  app _ := TypeCat.ofHom fun h ↦ ⟨h.1 ∘ Prod.fst, ⟨h, by simp [Deviations]⟩⟩
  naturality _ _ _ := rfl

private def permute (H : AllOpSubalgebra A χ J) (σ : Equiv.Perm U) :
    thickening H U δ ⟶ thickening H U δ where
  app _ := TypeCat.ofHom fun f ↦
    let e := (Equiv.refl J).prodCongr σ
    ⟨f.1 ∘ e, by
      obtain ⟨h, hh⟩ := f.2
      refine ⟨h, ?_⟩
      change #(e ⁻¹' Deviations f.1 (h.1 ∘ Prod.fst)) ≤ δ
      rwa [Cardinal.mk_preimage_equiv]⟩
  naturality _ _ _ := rfl

private theorem constant_of_fixed (H : AllOpSubalgebra A χ J) {g : Gᵒᵖ}
    (f : (thickening H U δ).obj g)
    (hf : ∀ σ : Equiv.Perm U, (permute H σ).app g f = f) (j : J) (u u' : U) :
    f.1 (j, u) = f.1 (j, u') := by
  classical
  have h := congrArg (fun x : (thickening H U δ).obj g ↦ x.1 (j, u)) (hf (Equiv.swap u u'))
  change f.1 (j, Equiv.swap u u' u) = f.1 (j, u) at h
  simpa only [Equiv.swap_apply_left] using h.symm

private theorem deflate_mem (H : AllOpSubalgebra A χ J) (hU : δ < #U) (u₀ : U)
    {g : Gᵒᵖ} (f : (thickening H U δ).obj g)
    (hf : ∀ σ : Equiv.Perm U, (permute H σ).app g f = f) :
    (fun j ↦ f.1 (j, u₀)) ∈ H.carrier g.unop := by
  obtain ⟨h, hh⟩ := f.2
  have heq : (fun j ↦ f.1 (j, u₀)) = h.1 := by
    funext j
    by_contra hn
    have hle : #U ≤ #(Deviations f.1 (h.1 ∘ Prod.fst)) :=
      Cardinal.mk_le_of_injective
        (f := fun u ↦ ⟨(j, u), fun he ↦ hn ((constant_of_fixed H f hf j u₀ u).trans he)⟩)
        fun _ _ he ↦ congrArg (fun x : Deviations f.1 (h.1 ∘ Prod.fst) ↦ x.1.2) he
    exact hU.not_ge (hle.trans hh)
  exact heq.symm ▸ h.2

private theorem subalgebra_mem_of_thickening
    (D : ObjectProperty (Gᵒᵖ ⥤ Type))
    [D.IsClosedUnderLimitsOfShape (Discrete (Equiv.Perm U))]
    [D.IsClosedUnderLimitsOfShape WalkingParallelPair]
    (H : AllOpSubalgebra A χ J) (hU : δ < #U) (u₀ : U)
    (hW : D (thickening H U δ)) : D H.toPresheaf := by
  let W := thickening H U δ
  let Δ : W ⟶ powerPresheaf W (Equiv.Perm U) :=
    { app := fun _ ↦ TypeCat.ofHom fun f _ ↦ f
      naturality := fun _ _ _ ↦ rfl }
  let Θ : W ⟶ powerPresheaf W (Equiv.Perm U) :=
    { app := fun g ↦ TypeCat.ofHom fun f σ ↦ (permute H σ).app g f
      naturality := fun g g' p ↦ by
        ext f
        funext σ
        exact ConcreteCategory.congr_hom ((permute H σ).naturality p).symm f }
  let F : Fork Δ Θ := Fork.ofι (inflate H) rfl
  have fixed (s : Fork Δ Θ) (g : Gᵒᵖ) (x : s.pt.obj g) (σ : Equiv.Perm U) :
      (permute H σ).app g (s.ι.app g x) = s.ι.app g x :=
    (congrFun (ConcreteCategory.congr_hom (NatTrans.congr_app s.condition g) x) σ).symm
  let lift (s : Fork Δ Θ) : s.pt ⟶ H.toPresheaf :=
    { app := fun g ↦ TypeCat.ofHom fun x ↦
        ⟨fun j ↦ (s.ι.app g x).1 (j, u₀), deflate_mem H hU u₀ _ (fixed s g x)⟩
      naturality := fun g g' p ↦ by
        ext x
        apply Subtype.ext
        funext j
        exact congrArg (fun f : W.obj g' ↦ f.1 (j, u₀))
          (ConcreteCategory.congr_hom (s.ι.naturality p) x) }
  have hF : IsLimit F := by
    refine Fork.IsLimit.mk F lift ?_ ?_
    · intro s
      ext g x
      apply Subtype.ext
      funext e
      exact constant_of_fixed H _ (fixed s g x) e.1 u₀ e.2
    · intro s m hm
      ext g x
      apply Subtype.ext
      funext j
      exact congrArg (fun f : W.obj g ↦ f.1 (j, u₀))
        (ConcreteCategory.congr_hom (NatTrans.congr_app hm g) x)
  exact D.prop_of_isLimit hF (fun j ↦ by
    cases j
    · exact hW
    · exact power_mem D W (Equiv.Perm U) hW)

end Presheaves

/-- Stage 1 (`Lemma XIII.3.1` in `latex/chapters/13.tex`):
Given `D ⊆ (Gᵒᵖ ⥤ Type 0)` satisfying (B1) and (B2), for every `A ∈ D`, every nonempty
index type `J : Type 0`, and every `Σ_A⁺`-subalgebra `H ⊆ (A^+)^J`, its presheaf reduct
`H.toPresheaf` belongs to `D`. -/
theorem subalgebra_power_mem
    (G : Type 0) [SmallCategory G]
    (D : ObjectProperty (Gᵒᵖ ⥤ Type 0))
    [D.IsClosedUnderIsomorphisms]
    (hB1 : ∀ (J : Type 0) [SmallCategory J], D.IsClosedUnderLimitsOfShape J)
    (χ : Cardinal.{0}) [Fact χ.IsRegular]
    (ι : Type 0) (S : ι → InfSentence (presheafSignature G) χ)
    (hB2 : ∀ P : Gᵒᵖ ⥤ Type 0, D P ↔ ∀ i : ι, (S i).Models (presheafToStruc P))
    (A : Gᵒᵖ ⥤ Type 0) (hA : D A)
    (J : Type 0) [Nonempty J]
    (H : AllOpSubalgebra A χ J) :
    D H.toPresheaf := by
  classical
  let τ := max χ (⨆ g : G, #(A.obj (Opposite.op g)))
  let ρ : Cardinal := 2 ^ τ
  let δ := Order.succ ρ
  have hχτ : χ ≤ τ := le_max_left _ _
  have hτ : ℵ₀ ≤ τ := (Fact.out : χ.IsRegular).aleph0_le.trans hχτ
  have hρ : τ < ρ := Cardinal.cantor τ
  have hρδ : ρ < δ := Order.lt_succ ρ
  have hδ : δ.IsRegular := Cardinal.isRegular_succ (hτ.trans hρ.le)
  have bound {I : Type} (s : I → G) (hI : #I < χ) :
      #(∀ i, A.obj (Opposite.op (s i))) < δ :=
    (tuple_cardinal_le τ hτ
      (fun g ↦ (le_ciSup Cardinal.bddAbove_of_small g).trans (le_max_right _ _))
      s (hI.le.trans hχτ)).trans_lt hρδ
  let U := (Order.succ δ).out
  have hU : δ < #U := by
    rw [Cardinal.mk_out]
    exact Order.lt_succ δ
  let : Nonempty U := Cardinal.mk_ne_zero_iff.mp
    (ne_of_gt ((Cardinal.aleph0_pos.trans_le hδ.aleph0_le).trans hU))
  let P := powerPresheaf A (J × U)
  let W := thickening H U δ
  let _ := hB1 (Discrete (J × U))
  have hP : D P := power_mem D A (J × U) hA
  let Γ₀ := SortedCtx.empty (presheafSignature G)
  let aP : Assignment Γ₀ (presheafToStruc P) := fun x ↦ PEmpty.elim x
  let aW : Assignment Γ₀ (presheafToStruc W) := fun x ↦ PEmpty.elim x
  have hEmpty : #Γ₀.Var < χ := by
    change #PEmpty < χ
    rw [Cardinal.mk_pempty]
    exact Cardinal.aleph0_pos.trans_le (Fact.out : χ.IsRegular).aleph0_le
  have hCells : SameCells δ (At fullEval aP) (At (thickEval H) aW) := by
    have heq : At fullEval aP = At (thickEval H) aW := by
      funext e x
      exact PEmpty.elim x
    rw [heq]
    exact fun _ ↦ rfl
  have hW : D W := by
    apply (hB2 W).mpr
    intro i
    exact (realize_thickening H hδ (hχτ.trans (hρ.trans hρδ).le) bound
      (S i) hEmpty aP aW hCells).mp ((hB2 P).mp hP i)
  let _ := hB1 (Discrete (Equiv.Perm U))
  let _ := hB1 WalkingParallelPair
  exact subalgebra_mem_of_thickening D H hU (Classical.arbitrary U) hW

end LPAC.Problem13
