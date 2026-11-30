import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.PathCategory.Basic
import Mathlib.CategoryTheory.Yoneda
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import Mathlib.SetTheory.Ordinal.Arithmetic

open CategoryTheory CategoryTheory.Limits Cardinal

namespace LPAC.Problem04Lower

/-!
# Problem IV Lower Bound: No uncountable strongly inaccessible cardinal ⇒ `¬ P_4`

Formalizes `Lemma IV.4.1` (ordinal coding) and `Proposition IV.4.1` (5-sort finite quiver
counterexample in `G ⥤ Type 0`) of `latex/chapters/04.tex`.
-/

open Ordinal Set

noncomputable section

/-! The five-color ordinal coding. -/

private abbrev Ord := Ordinal.{0}

private def fundamental (ξ : Ord) : Iio ξ.cof.ord → Iio ξ :=
  (Ordinal.exists_isFundamentalSeq (o := ξ) rfl).choose

private theorem fundamental_spec (ξ : Ord) :
    Ordinal.IsFundamentalSeq (fundamental ξ) :=
  (Ordinal.exists_isFundamentalSeq (o := ξ) rfl).choose_spec

private def cofinalBits (ξ : Ord) : Set Ord :=
  Set.range fun i => (fundamental ξ i).val

private theorem cofinalBits_separate {ξ η : Ord} (h : ξ < η)
    (hc : ξ.cof.ord = η.cof.ord) :
    cofinalBits ξ ≠ cofinalBits η ∩ Iio ξ := by
  classical
  intro he
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := (fundamental_spec η).isCofinal_range ⟨ξ, h⟩
  have hex (i : Iio ξ.cof.ord) :
      ∃ j : Iio η.cof.ord, (fundamental η j).val = (fundamental ξ i).val := by
    have hm : (fundamental ξ i).val ∈ cofinalBits η ∩ Iio ξ :=
      he ▸ Set.mem_range_self i
    exact hm.1
  choose f hf using hex
  have hfk (i : Iio ξ.cof.ord) : (f i).val < k.val := by
    have hh : fundamental η (f i) < fundamental η k := by
      change (fundamental η (f i)).val < (fundamental η k).val
      rw [hf]
      exact (fundamental ξ i).prop.trans_le hk
    exact (fundamental_spec η).strictMono.lt_iff_lt.mp hh
  let e : Iio ξ.cof.ord ↪ Iio k.val :=
    ⟨fun i => ⟨(f i).val, hfk i⟩, by
      intro i j hij
      apply (fundamental_spec ξ).strictMono.injective
      apply Subtype.ext
      exact (hf i).symm.trans ((congrArg (fun z : Iio η.cof.ord => (fundamental η z).val)
        (Subtype.ext (congrArg (fun z : Iio k.val => z.val) hij))).trans (hf j))⟩
  have hle := Cardinal.mk_le_of_injective e.injective
  simp only [Ordinal.cardinalMk_Iio, Cardinal.card_ord, Cardinal.lift_le] at hle
  have hk' : k.val < ξ.cof.ord := hc.symm ▸ k.prop
  exact (Cardinal.lt_ord.mp hk').not_ge hle

private def boundedCardinalBits (ρ : Cardinal.{0}) (hρ : ℵ₀ ≤ ρ) :
    Iic ((2 : Cardinal.{0}) ^ ρ) ↪ Set (Iio ρ.ord) :=
  Classical.choice ((Cardinal.le_def _ _).mp (by
    let e : Iic ((2 : Cardinal.{0}) ^ ρ) ↪ Iio (((2 : Cardinal.{0}) ^ ρ).ord + 1) :=
      ⟨fun κ => ⟨κ.val.ord, (Cardinal.ord_le_ord.mpr κ.prop).trans_lt
        (lt_add_one _)⟩,
        fun _ _ h => Subtype.ext (Cardinal.ord_injective (congrArg Subtype.val h))⟩
    refine (Cardinal.mk_le_of_injective e.injective).trans ?_
    have hpow : ℵ₀ ≤ (2 : Cardinal.{0}) ^ ρ :=
      hρ.trans (Cardinal.cantor ρ).le
    simp [Cardinal.mk_set, Ordinal.card_add, Cardinal.add_one_eq hpow, Cardinal.lift_power]))

private def powerBits (ρ : Cardinal.{0}) (hρ : ℵ₀ ≤ ρ)
    (κ : Iic ((2 : Cardinal.{0}) ^ ρ)) : Set Ord :=
  Subtype.val '' boundedCardinalBits ρ hρ κ

private theorem powerBits_subset {ρ : Cardinal.{0}} {hρ : ℵ₀ ≤ ρ}
    {κ : Iic ((2 : Cardinal.{0}) ^ ρ)} :
    powerBits ρ hρ κ ⊆ Iio ρ.ord := by
  rintro _ ⟨a, _, rfl⟩
  exact a.prop

private theorem powerBits_injective (ρ : Cardinal.{0}) (hρ : ℵ₀ ≤ ρ) :
    Function.Injective (powerBits ρ hρ) :=
  (Set.image_injective.mpr Subtype.val_injective).comp (boundedCardinalBits ρ hρ).injective

private abbrev NoInacc :=
  ∀ κ : Cardinal.{0}, ℵ₀ < κ → κ.IsRegular →
    ∃ ρ : Cardinal.{0}, ρ < κ ∧ κ ≤ 2 ^ ρ

private theorem regularBound (H : NoInacc) {ξ : Ord}
    (h0 : ξ ≠ 0) (h1 : ξ ≠ 1) (hω : ξ ≠ ω) (hc : ¬ ξ.cof.ord < ξ) :
    ξ.card.ord = ξ ∧ ∃ ρ : Cardinal.{0}, ℵ₀ ≤ ρ ∧ ρ.ord < ξ ∧ ξ.card ≤ 2 ^ ρ := by
  have he : ξ.cof.ord = ξ := (Ordinal.ord_cof_le ξ).antisymm (le_of_not_gt hc)
  have hi : ξ.card.ord = ξ :=
    (Cardinal.ord_card_le ξ).antisymm (he.ge.trans (Cardinal.ord_le_ord.mpr (Ordinal.cof_le_card ξ)))
  have hcard : ξ.cof = ξ.card := Cardinal.ord_injective (he.trans hi.symm)
  have hωle : ω ≤ ξ := by
    by_contra! h
    have hsmall : ξ.cof < ℵ₀ := hcard ▸ Ordinal.card_lt_aleph0.mpr h
    have hle : ξ ≤ 1 := by
      rw [← he]
      simpa using Cardinal.ord_le_ord.mpr (Ordinal.cof_lt_aleph0_iff.mp hsmall)
    have h01 : ξ = 0 ∨ ξ = 1 := by
      rcases hle.eq_or_lt with heq | hlt
      · exact Or.inr heq
      · exact Or.inl (by simpa using hlt)
    exact h01.elim h0 h1
  have hκ : ℵ₀ < ξ.card := by
    have hlt : ω < ξ := lt_of_le_of_ne hωle (Ne.symm hω)
    rwa [← hi, ← Cardinal.ord_aleph0, Cardinal.ord_lt_ord] at hlt
  obtain ⟨ρ, hρ, hp⟩ := H ξ.card hκ ⟨hκ.le, by rw [hi, hcard]⟩
  refine ⟨hi, max ℵ₀ ρ, le_max_left _ _, ?_, hp.trans
    (Cardinal.power_le_power_left (by simp) (le_max_right _ _))⟩
  rw [← hi, Cardinal.ord_lt_ord]
  exact max_lt hκ hρ

private inductive CodeCase (ξ : Ord)
  | zero (h : ξ = 0)
  | one (h : ξ = 1)
  | omega (h : ξ = ω)
  | cofinal (h : ξ.cof.ord < ξ)
  | power (ρ : Cardinal.{0}) (infinite : ℵ₀ ≤ ρ) (bound : ρ.ord < ξ)
      (large : ξ.card ≤ 2 ^ ρ) (initial : ξ.card.ord = ξ)

private def codeCase (H : NoInacc) (ξ : Ord) : CodeCase ξ := by
  classical
  by_cases h0 : ξ = 0
  · exact .zero h0
  by_cases h1 : ξ = 1
  · exact .one h1
  by_cases hω : ξ = ω
  · exact .omega hω
  by_cases hc : ξ.cof.ord < ξ
  · exact .cofinal hc
  obtain ⟨hi, hb⟩ := regularBound H h0 h1 hω hc
  let bounds : Set Cardinal.{0} := {ρ | ℵ₀ ≤ ρ ∧ ρ.ord < ξ ∧ ξ.card ≤ 2 ^ ρ}
  have hbounds : bounds.Nonempty := hb
  let ρ := wellFounded_lt.min bounds hbounds
  have hρ : ρ ∈ bounds := wellFounded_lt.min_mem bounds hbounds
  exact .power ρ hρ.1 hρ.2.1 hρ.2.2 hi

private structure OrdinalCode where
  color : Ord → Fin 5
  bits : Ord → Fin 2 → Set Ord
  bounded : ∀ ξ j, bits ξ j ⊆ Iio ξ
  separate : ∀ {ξ η}, ξ < η → color ξ = color η →
    (∀ j, bits ξ j = bits η j ∩ Iio ξ) → False

private def caseColor {ξ : Ord} : CodeCase ξ → Fin 5
  | .zero _ => 0
  | .one _ => 1
  | .omega _ => 2
  | .cofinal _ => 3
  | .power .. => 4

private def caseBits {ξ : Ord} (c : CodeCase ξ) (j : Fin 2) : Set Ord :=
  match c with
  | .cofinal _ => if j = 0 then {ξ.cof.ord} else cofinalBits ξ
  | .power ρ hρ _ hκ _ => if j = 0 then {ρ.ord} else powerBits ρ hρ ⟨ξ.card, hκ⟩
  | _ => ∅

private theorem caseBits_bounded {ξ : Ord} (c : CodeCase ξ) (j : Fin 2) :
    caseBits c j ⊆ Iio ξ := by
  cases c with
  | zero | one | omega => exact Set.empty_subset _
  | cofinal h =>
    by_cases hj : j = 0
    · simpa [caseBits, hj] using h
    · simp only [caseBits, ite_eq_right hj]
      rintro _ ⟨i, rfl⟩
      exact (fundamental ξ i).prop
  | power ρ hρ hb hκ hi =>
    by_cases hj : j = 0
    · simpa [caseBits, hj] using hb
    · simp only [caseBits, ite_eq_right hj]
      exact powerBits_subset.trans (Set.Iio_subset_Iio hb.le)

private theorem singleton_marker {a b ξ : Ord}
    (h : ({a} : Set Ord) = {b} ∩ Iio ξ) : a = b := by
  have hm : a ∈ ({b} : Set Ord) ∩ Iio ξ := h ▸ Set.mem_singleton a
  exact hm.1

private theorem case_separate {ξ η : Ord} (h : ξ < η) (a : CodeCase ξ) (b : CodeCase η)
    (hc : caseColor a = caseColor b)
    (hs : ∀ j, caseBits a j = caseBits b j ∩ Iio ξ) : False := by
  cases a <;> cases b <;> simp [caseColor, Fin.ext_iff] at hc
  any_goals (subst_vars; exact h.false)
  case cofinal.cofinal =>
    exact cofinalBits_separate h
      (singleton_marker (by simpa [caseBits] using hs 0))
      (by simpa [caseBits] using hs 1)
  case power.power ρ hρ hb hκ hi σ hσ hb' hκ' hi' =>
    have he : ρ = σ := Cardinal.ord_injective
      (singleton_marker (by simpa [caseBits] using hs 0))
    subst σ
    have hp : powerBits ρ hρ ⟨ξ.card, hκ⟩ = powerBits ρ hρ ⟨η.card, hκ'⟩ := by
      simpa [caseBits, Set.inter_eq_left.mpr
        (powerBits_subset.trans (Set.Iio_subset_Iio hb.le))] using hs 1
    have hh : ξ.card = η.card := congrArg Subtype.val (powerBits_injective ρ hρ hp)
    rw [← hi, ← hi', hh] at h
    exact h.false

private def ordinalCode (H : NoInacc) : OrdinalCode where
  color ξ := caseColor (codeCase H ξ)
  bits ξ := caseBits (codeCase H ξ)
  bounded ξ := caseBits_bounded (codeCase H ξ)
  separate h := case_separate h _ _

/-! The five sorts and the free category on their generating arrows. -/

private inductive SortName
  | Z | W | R | V | D

private instance : Finite SortName :=
  Finite.of_surjective (fun i : Fin 5 =>
    match i.val with
    | 0 => SortName.Z
    | 1 => SortName.W
    | 2 => SortName.R
    | 3 => SortName.V
    | _ => SortName.D) (by
      intro a
      cases a
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩)

private inductive Edge : SortName → SortName → Type
  | p (j : Fin 2) : Edge .Z .W
  | m (j : Fin 2) : Edge .Z .V
  | r : Edge .W .R
  | c : Edge .W .D
  | q : Edge .W .V
  | d (i : Fin 5) : Edge .R .D
  | v : Edge .R .V

private def edgeCode {a b : SortName} : Edge a b → ℕ
  | .p j => j
  | .m j => j
  | .d i => i
  | .r | .c | .q | .v => 0

private instance edgeFinite (a b : SortName) : Finite (Edge a b) := by
  let f (e : Edge a b) : Fin 5 := ⟨edgeCode e, by
    cases e with
    | p j | m j => exact j.isLt.trans (by decide)
    | d i => exact i.isLt
    | r | c | q | v => decide⟩
  apply Finite.of_injective f
  intro e e' h
  have hval : edgeCode e = edgeCode e' := congrArg Fin.val h
  cases e <;> cases e' <;> first | rfl | exact congrArg _ (Fin.ext hval)

private instance : Quiver SortName := ⟨Edge⟩

private def sortRank : SortName → ℕ
  | .Z => 0
  | .W => 1
  | .R => 2
  | .V | .D => 3

private theorem edge_rank {a b : SortName} (e : Edge a b) : sortRank a < sortRank b := by
  cases e <;> decide

private theorem finitePaths (a b : SortName) : Finite (Quiver.Path a b) := by
  suffices ∀ n (b : SortName), sortRank b = n → Finite (Quiver.Path a b) from
    this _ b rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro b hb
    let S := {s : SortName // sortRank s < n}
    have : ∀ s : S, Finite (Quiver.Path a s.val) := fun s => ih _ s.prop _ rfl
    let extend : ({u : Unit // a = b} ⊕ (Σ s : S, Quiver.Path a s.val × Edge s.val b)) →
        Quiver.Path a b
      | Sum.inl ⟨_, h⟩ => h ▸ Quiver.Path.nil
      | Sum.inr ⟨_, p, e⟩ => p.cons e
    apply Finite.of_surjective extend
    intro p
    cases p with
    | nil => exact ⟨Sum.inl ⟨(), rfl⟩, rfl⟩
    | cons p e =>
      exact ⟨Sum.inr ⟨⟨_, hb ▸ edge_rank e⟩, p, e⟩, rfl⟩

private abbrev G := Paths SortName

private abbrev Z : G := .Z
private abbrev W : G := .W
private abbrev R : G := .R
private abbrev V : G := .V
private abbrev D : G := .D

private abbrev p (j : Fin 2) : Z ⟶ W := (Paths.of SortName).map (Edge.p j)
private abbrev m (j : Fin 2) : Z ⟶ V := (Paths.of SortName).map (Edge.m j)
private abbrev r : W ⟶ R := (Paths.of SortName).map Edge.r
private abbrev c : W ⟶ D := (Paths.of SortName).map Edge.c
private abbrev q : W ⟶ V := (Paths.of SortName).map Edge.q
private abbrev d (i : Fin 5) : R ⟶ D := (Paths.of SortName).map (Edge.d i)
private abbrev v : R ⟶ V := (Paths.of SortName).map Edge.v

private abbrev Diagram := G ⥤ Type 0

private def PairOf (F : Diagram) (z : F.obj Z) (w u : F.obj W) : Prop :=
  F.map (p 0) z = w ∧ F.map (p 1) z = u

private structure FiberPairs (F : Diagram) : Prop where
  sameRoot (z : F.obj Z) : F.map r (F.map (p 0) z) = F.map r (F.map (p 1) z)
  existsPair {w u : F.obj W} : F.map r w = F.map r u → ∃ z, PairOf F z w u
  ext {z z' : F.obj Z} :
    F.map (p 0) z = F.map (p 0) z' → F.map (p 1) z = F.map (p 1) z' → z = z'

-- The two projections identify the input to the operation in the row equation.
private def RowCondition (code : OrdinalCode) (F : Diagram) (x : F.obj R)
    (ξ : Ord) (earlier : ∀ α : Ord, α < ξ → F.obj W) (w : F.obj W) : Prop := by
  classical
  exact F.map r w = x ∧ F.map c w = F.map (d (code.color ξ)) x ∧
    ∀ α (ha : α < ξ), ∀ j (z : F.obj Z), PairOf F z w (earlier α ha) →
      F.map (m j) z = if α ∈ code.bits ξ j then F.map q (earlier α ha) else F.map v x

private def RowEquation (code : OrdinalCode) (F : Diagram) (x : F.obj R)
    (t : Ord → F.obj W) (ξ : Ord) (w : F.obj W) : Prop :=
  RowCondition code F x ξ (fun α _ => t α) w

private structure RowFamily (code : OrdinalCode) (F : Diagram) (x : F.obj R)
    (t : Ord → F.obj W) : Prop where
  equation (ξ : Ord) : RowEquation code F x t ξ (t ξ)
  unique {ξ : Ord} {w : F.obj W} : RowEquation code F x t ξ w → w = t ξ

private def InitialRowSegments (code : OrdinalCode) (F : Diagram) (x : F.obj R) : Prop :=
  ∀ ξ : Ord, ∃ s : ∀ ζ : Ord, ζ ≤ ξ → F.obj W,
    ∀ ζ (hζ : ζ ≤ ξ),
      RowCondition code F x ζ (fun α ha => s α (ha.le.trans hζ)) (s ζ hζ) ∧
        ∀ w, RowCondition code F x ζ (fun α ha => s α (ha.le.trans hζ)) w → w = s ζ hζ

private theorem rowSegments_iff {code : OrdinalCode} {F : Diagram} {x : F.obj R} :
    InitialRowSegments code F x ↔ ∃ t, RowFamily code F x t := by
  classical
  constructor
  · intro h
    choose s hs using h
    -- Uniqueness compares any two segments on the shorter segment.
    have agree (ζ ξ : Ord) (hζ : ζ ≤ ξ) (α : Ord) (ha : α ≤ ζ) :
        s ζ α ha = s ξ α (ha.trans hζ) := by
      induction α using WellFoundedLT.induction with
      | ind α ih =>
        apply (hs ξ α (ha.trans hζ)).2
        have hprefix : (fun β (hb : β < α) => s ζ β (hb.le.trans ha)) =
            (fun β (hb : β < α) => s ξ β (hb.le.trans (ha.trans hζ))) :=
          funext fun β => funext fun hb => ih β hb (hb.le.trans ha)
        rw [← hprefix]
        exact (hs ζ α ha).1
    let t (ξ : Ord) := s ξ ξ le_rfl
    have prefix_eq (ξ : Ord) :
        (fun α (_ : α < ξ) => t α) = (fun α (ha : α < ξ) => s ξ α ha.le) :=
      funext fun α => funext fun ha => agree α ξ ha.le α le_rfl
    refine ⟨t, ⟨?_, ?_⟩⟩
    · intro ξ
      unfold RowEquation
      rw [prefix_eq]
      exact (hs ξ ξ le_rfl).1
    · intro ξ w hw
      unfold RowEquation at hw
      rw [prefix_eq] at hw
      exact (hs ξ ξ le_rfl).2 w hw
  · rintro ⟨t, ht⟩ ξ
    exact ⟨fun ζ _ => t ζ, fun ζ _ => ⟨ht.equation ζ, fun _ => ht.unique⟩⟩

private def Model (code : OrdinalCode) : ObjectProperty Diagram :=
  fun F => FiberPairs F ∧ ∀ x : F.obj R, InitialRowSegments code F x

private def ModelWithRows (code : OrdinalCode) : ObjectProperty Diagram :=
  fun F => FiberPairs F ∧ ∀ x : F.obj R, ∃ t, RowFamily code F x t

private theorem model_iff {code : OrdinalCode} {F : Diagram} :
    Model code F ↔ ModelWithRows code F :=
  and_congr_right fun _ => forall_congr' fun _ => rowSegments_iff

private theorem natural {F K : Diagram} (h : F ⟶ K) {a b : G} (e : a ⟶ b) (x : F.obj a) :
    h.app b (F.map e x) = K.map e (h.app a x) :=
  ConcreteCategory.congr_hom (h.naturality e) x

private theorem mapPair {F K : Diagram} (h : F ⟶ K) {z : F.obj Z} {w u : F.obj W}
    (hz : PairOf F z w u) :
    PairOf K (h.app Z z) (h.app W w) (h.app W u) := by
  constructor
  · rw [← natural h, hz.1]
  · rw [← natural h, hz.2]

private theorem mapRow {code : OrdinalCode} {F K : Diagram} (h : F ⟶ K)
    (hF : FiberPairs F) (hK : FiberPairs K)
    {x : F.obj R} {t : Ord → F.obj W} {ξ : Ord} {w : F.obj W}
    (ht : ∀ α, F.map r (t α) = x) (hw : RowEquation code F x t ξ w) :
    RowEquation code K (h.app R x) (fun α => h.app W (t α)) ξ (h.app W w) := by
  refine ⟨by rw [← natural h, hw.1], by rw [← natural h, hw.2.1, natural h], ?_⟩
  intro α ha j z hz
  obtain ⟨z', hz'⟩ := hF.existsPair (hw.1.trans (ht α).symm)
  have hp := mapPair h hz'
  have he := hK.ext (hz.1.trans hp.1.symm) (hz.2.trans hp.2.symm)
  rw [he, ← natural h]
  have heq := hw.2.2 α ha j z' hz'
  split_ifs at heq ⊢ <;> rw [heq, natural h]

private theorem reflectRow {code : OrdinalCode} {F K : Diagram} (h : F ⟶ K)
    (hinj : ∀ a : G, Function.Injective (h.app a))
    {x : F.obj R} {t : Ord → F.obj W} {ξ : Ord} {w : F.obj W}
    (hw : RowEquation code K (h.app R x) (fun α => h.app W (t α)) ξ (h.app W w)) :
    RowEquation code F x t ξ w := by
  refine ⟨hinj R (by rw [natural h]; exact hw.1),
    hinj D (by rw [natural h, natural h]; exact hw.2.1), ?_⟩
  intro α ha j z hz
  have he := hw.2.2 α ha j _ (mapPair h hz)
  apply hinj V
  split_ifs at he ⊢ <;> rw [natural h, natural h] <;> exact he

private theorem mapRows {code : OrdinalCode} {F K : Diagram} (h : F ⟶ K)
    (hF : FiberPairs F) (hK : FiberPairs K) {x : F.obj R}
    {t : Ord → F.obj W} {s : Ord → K.obj W}
    (ht : RowFamily code F x t) (hs : RowFamily code K (h.app R x) s) (ξ : Ord) :
    h.app W (t ξ) = s ξ := by
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    have hh := mapRow h hF hK (fun α => (ht.equation α).1) (ht.equation ξ)
    apply hs.unique
    refine ⟨hh.1, hh.2.1, ?_⟩
    intro α hα j z hz
    have he := hh.2.2 α hα j z
    simp only [ih α hα] at he
    exact he hz

/-! Closure of the models under isomorphisms, limits and directed unions. -/

private theorem modelOfIso {code : OrdinalCode} {F K : Diagram} (e : F ≅ K)
    (hF : ModelWithRows code F) : ModelWithRows code K := by
  have hinj (a : G) : Function.Injective (e.hom.app a) := (e.app a).toEquiv.injective
  have hsurj (a : G) : Function.Surjective (e.hom.app a) := (e.app a).toEquiv.surjective
  have hp : FiberPairs K := by
    constructor
    · intro z
      obtain ⟨z, rfl⟩ := hsurj Z z
      simpa only [← natural e.hom] using congrArg (fun y => e.hom.app R y) (hF.1.sameRoot z)
    · intro w u h
      obtain ⟨w, rfl⟩ := hsurj W w
      obtain ⟨u, rfl⟩ := hsurj W u
      have h' : F.map r w = F.map r u := hinj R (by simpa only [natural] using h)
      obtain ⟨z, hz⟩ := hF.1.existsPair h'
      exact ⟨e.hom.app Z z, mapPair e.hom hz⟩
    · intro z z' h₀ h₁
      obtain ⟨z, rfl⟩ := hsurj Z z
      obtain ⟨z', rfl⟩ := hsurj Z z'
      congr 1
      exact hF.1.ext (hinj W (by simpa only [natural] using h₀))
        (hinj W (by simpa only [natural] using h₁))
  refine ⟨hp, ?_⟩
  intro x
  obtain ⟨x, rfl⟩ := hsurj R x
  obtain ⟨t, ht⟩ := hF.2 x
  refine ⟨fun ξ => e.hom.app W (t ξ),
    ⟨fun ξ => mapRow e.hom hF.1 hp (fun α => (ht.equation α).1) (ht.equation ξ), ?_⟩⟩
  intro ξ w hw
  obtain ⟨w, rfl⟩ := hsurj W w
  exact congrArg (fun y => e.hom.app W y) (ht.unique (reflectRow e.hom hinj hw))

private theorem modelOfLimit {code : OrdinalCode} {J : Type} [SmallCategory J]
    {F : J ⥤ Diagram} (hF : ∀ i, ModelWithRows code (F.obj i))
    (L : Cone F) (hL : IsLimit L) : ModelWithRows code L.pt := by
  classical
  let π (i : J) : L.pt ⟶ F.obj i := L.π.app i
  let E (a : G) := Types.isLimitEquivSections (isLimitOfPreserves ((evaluation G (Type 0)).obj a) hL)
  have joint (a : G) {x y : L.pt.obj a}
      (h : ∀ i, (π i).app a x = (π i).app a y) : x = y :=
    (E a).injective (Subtype.ext (funext h))
  have assemble (a : G) (s : ∀ i, (F.obj i).obj a)
      (hs : ∀ {i j : J} (f : i ⟶ j), (F.map f).app a (s i) = s j) :
      ∃ x : L.pt.obj a, ∀ i, (π i).app a x = s i := by
    let ss : (F ⋙ (evaluation G (Type 0)).obj a).sections := ⟨s, hs⟩
    exact ⟨(E a).symm ss, fun i =>
      Types.isLimitEquivSections_symm_apply (isLimitOfPreserves ((evaluation G (Type 0)).obj a) hL) ss i⟩
  have commute {i j : J} (f : i ⟶ j) (a : G) (x : L.pt.obj a) :
      (F.map f).app a ((π i).app a x) = (π j).app a x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (L.w f) a) x
  have hp : FiberPairs L.pt := by
    constructor
    · intro z
      apply joint R
      intro i
      simpa only [natural] using (hF i).1.sameRoot ((π i).app Z z)
    · intro w u h
      have hex (i : J) : ∃ z, PairOf (F.obj i) z
          ((π i).app W w) ((π i).app W u) :=
        (hF i).1.existsPair (by
          simpa only [natural] using congrArg (fun x => (π i).app R x) h)
      choose z hz using hex
      obtain ⟨zz, hzz⟩ := assemble Z z (by
        intro i j f
        have hm := mapPair (F.map f) (hz i)
        rw [commute f W w, commute f W u] at hm
        exact (hF j).1.ext (hm.1.trans (hz j).1.symm) (hm.2.trans (hz j).2.symm))
      refine ⟨zz, joint W (fun i => ?_), joint W (fun i => ?_)⟩
      · rw [natural, hzz]
        exact (hz i).1
      · rw [natural, hzz]
        exact (hz i).2
    · intro z z' h₀ h₁
      apply joint Z
      intro i
      exact (hF i).1.ext
        (by simpa only [natural] using congrArg (fun w => (π i).app W w) h₀)
        (by simpa only [natural] using congrArg (fun w => (π i).app W w) h₁)
  refine ⟨hp, ?_⟩
  intro x
  choose s hs using fun i => (hF i).2 ((π i).app R x)
  have coherent (ξ : Ord) {i j : J} (f : i ⟶ j) :
      (F.map f).app W (s i ξ) = s j ξ :=
    mapRows (F.map f) (hF i).1 (hF j).1 (hs i) (commute f R x ▸ hs j) ξ
  choose t ht using fun ξ => assemble W (fun i => s i ξ) (fun {_ _} f => coherent ξ f)
  have projectRow (ξ : Ord) (w : L.pt.obj W)
      (hw : ∀ i, RowEquation code (F.obj i) ((π i).app R x) (s i) ξ
        ((π i).app W w)) : RowEquation code L.pt x t ξ w := by
    refine ⟨joint R (fun i => ?_), joint D (fun i => ?_), ?_⟩
    · rw [natural]
      exact (hw i).1
    · rw [natural, natural]
      exact (hw i).2.1
    · intro α ha j z hz
      apply joint V
      intro i
      have hz' := mapPair (π i) hz
      rw [ht] at hz'
      have h := (hw i).2.2 α ha j _ hz'
      split_ifs at h ⊢
      · rw [natural, natural, ht]
        exact h
      · rw [natural, natural]
        exact h
  refine ⟨t, ⟨fun ξ => projectRow ξ (t ξ) (fun i => by rw [ht]; exact (hs i).equation ξ), ?_⟩⟩
  intro ξ w hw
  apply joint W
  intro i
  rw [ht]
  apply (hs i).unique
  have hm := mapRow (π i) hp (hF i).1
    (fun α => (projectRow α (t α) (fun j => by rw [ht]; exact (hs j).equation α)).1) hw
  have hti : (fun α => (π i).app W (t α)) = s i := funext fun α => ht α i
  rwa [hti] at hm

private theorem modelOfDirectedUnion {code : OrdinalCode} {J : Type}
    [Preorder J] [Nonempty J] [IsDirected J (· ≤ ·)] {F : J ⥤ Diagram}
    (hmono : ∀ {i j : J} (h : i ≤ j), Mono (F.map (homOfLE h)))
    (hF : ∀ i, ModelWithRows code (F.obj i)) (L : Cocone F) (hL : IsColimit L) :
    ModelWithRows code L.pt := by
  let ι (i : J) : F.obj i ⟶ L.pt := L.ι.app i
  have stageColimit (a : G) := isColimitOfPreserves ((evaluation G (Type 0)).obj a) hL
  have existsStage (a : G) (x : L.pt.obj a) :
      ∃ (i : J) (y : (F.obj i).obj a), (ι i).app a y = x :=
    Types.jointly_surjective _ (stageColimit a) x
  have hinj (i : J) (a : G) : Function.Injective ((ι i).app a) := by
    intro x y h
    obtain ⟨j, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' (stageColimit a) x y).mp h
    have : Mono (F.map f) := hmono (leOfHom f)
    exact CategoryTheory.injective_of_mono ((F.map f).app a) hf
  have commute {i j : J} (h : i ≤ j) (a : G) (x : (F.obj i).obj a) :
      (ι j).app a ((F.map (homOfLE h)).app a x) = (ι i).app a x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (L.w (homOfLE h)) a) x
  have commonStage (a : G) (x y : L.pt.obj a) :
      ∃ (i : J) (x' y' : (F.obj i).obj a),
        (ι i).app a x' = x ∧ (ι i).app a y' = y := by
    obtain ⟨i, xi, rfl⟩ := existsStage a x
    obtain ⟨j, yj, rfl⟩ := existsStage a y
    obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
    exact ⟨k, (F.map (homOfLE hik)).app a xi, (F.map (homOfLE hjk)).app a yj,
      commute hik a xi, commute hjk a yj⟩
  have hp : FiberPairs L.pt := by
    constructor
    · intro z
      obtain ⟨i, z, rfl⟩ := existsStage Z z
      simpa only [← natural (ι i)] using
        congrArg (fun y => (ι i).app R y) ((hF i).1.sameRoot z)
    · intro w u h
      obtain ⟨i, w, u, rfl, rfl⟩ := commonStage W w u
      obtain ⟨z, hz⟩ := (hF i).1.existsPair
        (hinj i R (by simpa only [natural] using h))
      exact ⟨(ι i).app Z z, mapPair (ι i) hz⟩
    · intro z z' h₀ h₁
      obtain ⟨i, z, z', rfl, rfl⟩ := commonStage Z z z'
      congr 1
      exact (hF i).1.ext (hinj i W (by simpa only [natural] using h₀))
        (hinj i W (by simpa only [natural] using h₁))
  refine ⟨hp, ?_⟩
  intro x
  obtain ⟨i, x, rfl⟩ := existsStage R x
  obtain ⟨t, ht⟩ := (hF i).2 x
  refine ⟨fun ξ => (ι i).app W (t ξ), ⟨fun ξ =>
    mapRow (ι i) (hF i).1 hp (fun α => (ht.equation α).1) (ht.equation ξ), ?_⟩⟩
  intro ξ w hw
  obtain ⟨j, wj, rfl⟩ := existsStage W w
  -- One stage contains the whole family from i and the competing row from j.
  obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
  let fi := F.map (homOfLE hik)
  let wk := (F.map (homOfLE hjk)).app W wj
  have hwk : RowEquation code (F.obj k) (fi.app R x) (fun α => fi.app W (t α)) ξ wk :=
    reflectRow (ι k) (hinj k) (by
      simpa only [fi, wk, commute] using hw)
  obtain ⟨s, hs⟩ := (hF k).2 (fi.app R x)
  have he : (fun α => fi.app W (t α)) = s :=
    funext (mapRows fi (hF i).1 (hF k).1 ht hs)
  have h := hs.unique (he ▸ hwk)
  rw [← commute hjk W wj, ← commute hik W (t ξ)]
  exact congrArg (fun y => (ι k).app W y) (h.trans (congrFun he ξ).symm)

/-! The truncated models and the cardinality obstruction. -/

-- ToType presents the ordinal interval in the small universe of the model.
private def indexOrd {β : Ord} (i : β.ToType) : Ord :=
  (Ordinal.ToType.toOrd i).val

private theorem indexOrd_lt {β : Ord} (i : β.ToType) : indexOrd i < β :=
  (Ordinal.ToType.toOrd i).prop

private theorem indexOrd_injective (β : Ord) :
    Function.Injective (@indexOrd β) :=
  Subtype.val_injective.comp Ordinal.ToType.mk.symm.injective

private theorem indexOrd_exists {α β : Ord} (h : α < β) :
    ∃ i : β.ToType, indexOrd i = α :=
  ⟨Ordinal.ToType.mk ⟨α, h⟩, congrArg Subtype.val
    (Ordinal.ToType.mk.symm_apply_apply (⟨α, h⟩ : Iio β))⟩

private def truncCode (code : OrdinalCode) (β ξ : Ord) :
    Fin 5 × (Fin 2 → Set β.ToType) :=
  (code.color ξ, fun j => {i | indexOrd i ∈ code.bits ξ j})

private abbrev TruncRows (code : OrdinalCode) (β : Ord) :=
  Set.range (truncCode code β)

private def truncRow (code : OrdinalCode) (β ξ : Ord) : TruncRows code β :=
  ⟨truncCode code β ξ, Set.mem_range_self ξ⟩

private theorem codesDisagree (code : OrdinalCode) {ξ η : Ord} (h : ξ < η)
    (hc : code.color ξ = code.color η)
    (hb : ∀ j α, α < ξ → (α ∈ code.bits ξ j ↔ α ∈ code.bits η j)) : False := by
  apply code.separate h hc
  intro j
  ext α
  constructor
  · intro hm
    have ha := code.bounded ξ j hm
    exact ⟨(hb j α ha).mp hm, ha⟩
  · exact fun hm => (hb j α hm.2).mpr hm.1

private theorem truncRow_distinct (code : OrdinalCode) {β ξ η : Ord}
    (h : ξ < η) (hξ : ξ < β) : truncRow code β ξ ≠ truncRow code β η := by
  intro he
  have hc := congrArg (fun w : TruncRows code β => w.val.1) he
  refine codesDisagree code h hc (fun j α hα => ?_)
  obtain ⟨i, rfl⟩ := indexOrd_exists (hα.trans hξ)
  have hb := congrArg (fun w : TruncRows code β => w.val.2 j) he
  change i ∈ (truncRow code β ξ).val.2 j ↔ i ∈ (truncRow code β η).val.2 j
  rw [hb]

private theorem truncRow_eq_index (code : OrdinalCode) {β : Ord} (i : β.ToType) (ξ : Ord)
    (h : truncRow code β (indexOrd i) = truncRow code β ξ) : indexOrd i = ξ := by
  rcases lt_trichotomy (indexOrd i) ξ with hh | hh | hh
  · exact (truncRow_distinct code hh (indexOrd_lt i) h).elim
  · exact hh
  · exact (truncRow_distinct code hh (hh.trans (indexOrd_lt i)) h.symm).elim

private def truncLabel (code : OrdinalCode) (β : Ord) (w : TruncRows code β) :
    Option β.ToType := by
  classical
  exact if h : ∃ i : β.ToType, truncRow code β (indexOrd i) = w then some h.choose else none

private theorem truncLabel_index (code : OrdinalCode) {β : Ord} (i : β.ToType) :
    truncLabel code β (truncRow code β (indexOrd i)) = some i := by
  unfold truncLabel
  have hi : ∃ j : β.ToType, truncRow code β (indexOrd j) = truncRow code β (indexOrd i) :=
    ⟨i, rfl⟩
  rw [dite_eq_left hi]
  congr 1
  exact indexOrd_injective β (truncRow_eq_index code _ _ hi.choose_spec)

private theorem truncLabel_tail (code : OrdinalCode) {β ξ : Ord} (h : β ≤ ξ) :
    truncLabel code β (truncRow code β ξ) = none := by
  unfold truncLabel
  apply dite_eq_right
  rintro ⟨i, hi⟩
  exact (truncRow_distinct code ((indexOrd_lt i).trans_le h) (indexOrd_lt i)) hi

private def truncOperation (code : OrdinalCode) (β : Ord) (j : Fin 2)
    (w t : TruncRows code β) : Option β.ToType := by
  classical
  exact match truncLabel code β t with
  | none => none
  | some i => if i ∈ w.val.2 j then some i else none

private def truncSort (code : OrdinalCode) (β : Ord) : SortName → Type
  | .Z => TruncRows code β × TruncRows code β
  | .W => TruncRows code β
  | .R => PUnit
  | .V => Option β.ToType
  | .D => Fin 5

private def truncated (code : OrdinalCode) (β : Ord) : Diagram :=
  Paths.lift
    { obj := truncSort code β
      map := fun {a b} (e : Edge a b) => match e with
        | .p j => ↾fun z => if j = 0 then z.1 else z.2
        | .m j => ↾fun z => truncOperation code β j z.1 z.2
        | .r => ↾fun _ => PUnit.unit
        | .c => ↾fun w => w.val.1
        | .q => ↾truncLabel code β
        | .d i => ↾fun _ => i
        | .v => ↾fun _ => none }

private theorem truncatedPairs (code : OrdinalCode) (β : Ord) :
    FiberPairs (truncated code β) := by
  constructor
  · intro z
    rfl
  · intro w u _
    exact ⟨(w, u), rfl, rfl⟩
  · intro z z' h₀ h₁
    exact Prod.ext h₀ h₁

private theorem truncatedRows (code : OrdinalCode) (β : Ord) (x : (truncated code β).obj R) :
    RowFamily code (truncated code β) x (truncRow code β) := by
  classical
  constructor
  · intro ξ
    refine ⟨by change PUnit.unit = x; exact Subsingleton.elim _ _, rfl, ?_⟩
    intro α _ j z hz
    have he : z = (truncRow code β ξ, truncRow code β α) := Prod.ext hz.1 hz.2
    subst z
    change truncOperation code β j (truncRow code β ξ) (truncRow code β α) =
      if α ∈ code.bits ξ j then truncLabel code β (truncRow code β α) else none
    by_cases ha : α < β
    · obtain ⟨i, rfl⟩ := indexOrd_exists ha
      simp only [truncOperation, truncLabel_index]
      rfl
    · simp [truncOperation, truncLabel_tail code (le_of_not_gt ha)]
  · intro ξ w hw
    obtain ⟨η, hη⟩ := w.prop
    have he : truncRow code β η = w := Subtype.ext hη
    subst w
    have hc : code.color η = code.color ξ := hw.2.1
    have hb (j : Fin 2) (i : β.ToType) (hi : indexOrd i < ξ) :
        (indexOrd i ∈ code.bits η j ↔ indexOrd i ∈ code.bits ξ j) := by
      have h := hw.2.2 (indexOrd i) hi j
        (truncRow code β η, truncRow code β (indexOrd i)) ⟨rfl, rfl⟩
      change truncOperation code β j (truncRow code β η) (truncRow code β (indexOrd i)) =
        (if indexOrd i ∈ code.bits ξ j then
          truncLabel code β (truncRow code β (indexOrd i)) else none) at h
      simp only [truncOperation, truncLabel_index] at h
      change (if indexOrd i ∈ code.bits η j then some i else none) = _ at h
      by_cases h₁ : indexOrd i ∈ code.bits η j
      · by_cases h₂ : indexOrd i ∈ code.bits ξ j
        · exact iff_of_true h₁ h₂
        · simp [h₁, h₂] at h
      · by_cases h₂ : indexOrd i ∈ code.bits ξ j
        · simp [h₁, h₂] at h
        · exact iff_of_false h₁ h₂
    -- Below the cutoff, separation already occurs in the tested prefix.
    by_cases hξ : ξ < β
    · rcases lt_trichotomy η ξ with hlt | rfl | hgt
      · exfalso
        refine codesDisagree code hlt hc (fun j α ha => ?_)
        obtain ⟨i, rfl⟩ := indexOrd_exists (ha.trans (hlt.trans hξ))
        exact hb j i (ha.trans hlt)
      · rfl
      · exfalso
        refine codesDisagree code hgt hc.symm (fun j α ha => ?_)
        obtain ⟨i, rfl⟩ := indexOrd_exists (ha.trans hξ)
        exact (hb j i ha).symm
    · -- At or above the cutoff, the equation tests every retained bit.
      apply Subtype.ext
      refine Prod.ext hc (funext fun j => Set.ext fun i => ?_)
      exact hb j i ((indexOrd_lt i).trans_le (le_of_not_gt hξ))

private theorem truncatedModel (code : OrdinalCode) (β : Ord) :
    ModelWithRows code (truncated code β) :=
  ⟨truncatedPairs code β, fun x => ⟨truncRow code β, truncatedRows code β x⟩⟩

theorem problem04_lower
    (hNoInacc : ∀ κ : Cardinal.{0}, ℵ₀ < κ → κ.IsRegular → ∃ ρ : Cardinal.{0}, ρ < κ ∧ κ ≤ 2 ^ ρ) :
    ∃ (G : Type 0) (_ : SmallCategory G) (_ : Finite G) (_ : ∀ a b : G, Finite (a ⟶ b))
      (A : ObjectProperty (G ⥤ Type 0)),
      A.IsClosedUnderIsomorphisms ∧
      (∀ (J : Type 0) [SmallCategory J], A.IsClosedUnderLimitsOfShape J) ∧
      (∀ (J : Type 0) [Preorder J] [Nonempty J] [IsDirected J (· ≤ ·)]
        (D : J ⥤ (G ⥤ Type 0)),
        (∀ {i j : J} (h : i ≤ j), Mono (D.map (homOfLE h))) →
        (∀ j : J, A (D.obj j)) →
        ∀ (c : Cocone D), IsColimit c → A c.pt) ∧
      ∃ (X : G ⥤ Type 0),
        ∀ (R : A.FullSubcategory) (η : X ⟶ R.obj),
          ∃ (Y : A.FullSubcategory) (f : X ⟶ Y.obj),
            ∀ (g : R ⟶ Y), η ≫ g.hom ≠ f := by
  let code := ordinalCode hNoInacc
  let A := Model code
  refine ⟨G, inferInstance, inferInstanceAs (Finite SortName), finitePaths, A, ⟨?_⟩, ?_, ?_, ?_⟩
  · intro F K e hF
    exact model_iff.mpr (modelOfIso e (model_iff.mp hF))
  · intro J _
    refine ⟨?_⟩
    rintro F ⟨L⟩
    exact model_iff.mpr (modelOfLimit (fun i => model_iff.mp (L.prop_diag_obj i)) L.cone L.isLimit)
  · intro J _ _ _ F hmono hF L hL
    exact model_iff.mpr (modelOfDirectedUnion hmono (fun i => model_iff.mp (hF i)) L hL)
  · refine ⟨coyoneda.obj (Opposite.op R), ?_⟩
    intro M η
    let x : M.obj.obj R := coyonedaEquiv η
    have hM := model_iff.mp M.property
    obtain ⟨t, ht⟩ := hM.2 x
    let γ := max ℵ₀ (Order.succ #(M.obj.obj W))
    have hγ : #(M.obj.obj W) < γ := (Order.lt_succ _).trans_le (le_max_right _ _)
    let Y : A.FullSubcategory := ⟨truncated code γ.ord, model_iff.mpr (truncatedModel code γ.ord)⟩
    refine ⟨Y, coyonedaEquiv.symm PUnit.unit, ?_⟩
    intro g _
    have hs : RowFamily code Y.obj (g.hom.app R x) (truncRow code γ.ord) :=
      truncatedRows code γ.ord _
    have hmap (i : γ.ord.ToType) :
        g.hom.app W (t (indexOrd i)) = truncRow code γ.ord (indexOrd i) :=
      mapRows g.hom hM.1 Y.property.1 ht hs _
    have hinj : Function.Injective (fun i : γ.ord.ToType => t (indexOrd i)) := by
      intro i j h
      apply indexOrd_injective γ.ord
      apply truncRow_eq_index code i _
      exact (hmap i).symm.trans ((congrArg (fun y => g.hom.app W y) h).trans (hmap j))
    have hle := Cardinal.mk_le_of_injective hinj
    rw [Cardinal.mk_toType, Cardinal.card_ord] at hle
    exact hγ.not_ge hle

end

end LPAC.Problem04Lower
