import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Yoneda
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Sublists
import Mathlib.CategoryTheory.Presentable.Dense
import Mathlib.CategoryTheory.Functor.KanExtension.DenseIff
import Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda
import Mathlib.CategoryTheory.Monad.Limits
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Subfunctor.Equalizer
import Mathlib.SetTheory.Cardinal.Regular
import LPAC.Defs.Measurable

open CategoryTheory CategoryTheory.Limits Cardinal

namespace LPAC.Problem04Upper

/-!
# Problem IV Upper Bound: `M_infty ⇒ P_4` (`Proposition IV.2.2` & `Proposition IV.3.1`)

Completely self-contained proof (0 external assumptions):
1. **Partition theorem `Θ → (ω)^{<ω}_γ` from any measurable cardinal `Θ > γ`**:
   Using a nonprincipal `Θ`-complete ultrafilter `U` on `I := Θ.ord.ToType`, define the recursive
   ultrafilter quantifier `Meas : (k : ℕ) → ((Fin k → I) → Prop) → Prop` (`Meas 0 P := P Fin.elim0`,
   `Meas (k + 1) P := {a : I | Meas k (fun s ↦ P (Fin.cons a s))} ∈ U`).
   `Meas k` is closed under `< Θ`-sized intersections, and for any `g : (Fin k → I) → C` with
   `#C < Θ`, there is a `v : C` with `Meas k (fun s ↦ g s = v)`.
   Picking `β_0 < β_1 < ...` by `ℕ`-recursion (using `ℵ₀ < Θ` to intersect countably many sets
   in `U` at each step) yields a strictly increasing `ω`-sequence simultaneously homogeneous for
   all `m`-ary colorings `c_m`!
2. **Shelah's labeled-tree theorem (Wilson [Theorem 1.1])**:
   Given rooted trees `(T_α)_{α : I}` of height `≤ ω` labeled by `L` with `#L < Θ`:
   Define `IWins α β x y` inductively (`label α x ≠ label β y`, or `∃ x' child of x, ∀ y' child of y,
   IWins α β x' y'`). If `¬ IWins α β (root α) (root β)`, recursion on height yields a height-,
   prefix-, and label-preserving map `T_α → T_β`.
   If `IWins α β (root α) (root β)` for all `α < β`, assign each `(x, y)` its minimal ordinal
   rank `rk α β x y : Ordinal.{0}`, build the ladder `z_k(α_0, ..., α_k) ∈ T_{α_0}` using the
   rank-decreasing witness of `IWins`, color `(α_0, ..., α_k)` by `label α_0 (z_k(α_0, ..., α_k))`,
   and extract a homogeneous `ω`-sequence `β_0 < β_1 < ...` from Step 1 — producing a strictly
   decreasing `ℕ`-sequence of ordinals `rk β_0 β_1 (z_k(β_0..β_k)) (z_k(β_1..β_{k+1}))`,
   contradiction!
3. **Presheaf reduction & Extension Lemma (`Lemma IV.2.1`)**:
   Present `K` (`λ`-locally presentable) via restricted Yoneda `N : K ⥤ (Dᵒᵖ ⥤ Type 0)`
   (`D := SmallModel (isCardinalPresentable K λ).FullSubcategory`), fully faithful, preserving
   all small limits and `λ`-filtered colimits. The replete essential image `A ⊆ Dᵒᵖ ⥤ Type 0`
   of `C` is closed under small limits and `λ`-directed unions of monomorphisms.
   Prove `Lemma IV.2.1` (gluing a family `J` closed under restriction and extension of partial maps into
   a global morphism `j : M ⟶ N` via the pullback `M ×_Z N` over `Z = ⋃_{F ∈ [UM]^{<λ}} N^{J_F}`).
4. **Cardinality bound `|cl_B(S)| < Θ` (`Proposition IV.2.2`)**:
   For `B ∈ A` and `S ⊆ UB` with `#S < λ`, build the labeled tree `T_a` (`a ∈ cl_B(S)`) of
   finite sequences of `< λ`-sized moves, labeled by atomic types (≤ `2^τ < Θ` labels).
   By Step 2 + Step 3, `#(cl_B(S)) < Θ`.
5. **Solution set & reflection (`Proposition IV.3.1`)**:
   For any `X : Dᵒᵖ ⥤ Type 0`, every `f : X ⟶ B` (`B ∈ A`) factors through
   `cl_B(f[UX]) = ⋃_{S ∈ [UX]^{<λ}} cl_B(f[S]) ∈ A`, which has size `≤ max Θ (#[UX]^{<λ})`.
   Apply this to `N.obj X` (or use Freyd AFT `isRightAdjoint_of_preservesLimits_of_solutionSetCondition`)
   to obtain `C.ι.IsRightAdjoint`!
-/

open Filter ConcreteCategory
open scoped List
open Ordinal

-- Step 1. The partition relation from a complete nonprincipal ultrafilter.

private def Meas {I : Type} (U : Ultrafilter I) :
    (k : ℕ) → ((Fin k → I) → Prop) → Prop
  | 0, P => P Fin.elim0
  | k + 1, P => {a | Meas U k fun s => P (Fin.cons a s)} ∈ U

private theorem meas_iInter {I : Type} {U : Ultrafilter I} {Θ : Cardinal}
    (hU : LPAC.Defs.IsCardinalComplete Θ U) {ι : Type} (hι : #ι < Θ) (k : ℕ)
    (P : ι → (Fin k → I) → Prop) (hP : ∀ i, Meas U k (P i)) :
    Meas U k (fun s => ∀ i, P i s) := by
  induction k with
  | zero => exact hP
  | succ k ih =>
    exact mem_of_superset (hU ι hι _ hP) fun a ha =>
      ih (fun i s => P i (Fin.cons a s)) (Set.mem_iInter.mp ha)

private theorem large_fiber {I V : Type} {U : Ultrafilter I} {Θ : Cardinal}
    (hU : LPAC.Defs.IsCardinalComplete Θ U) (hV : #V < Θ) (f : I → V) :
    ∃ v, {a | f a = v} ∈ U := by
  by_contra! h
  have hm := hU V hV (fun v => {a | f a = v}ᶜ)
    (fun v => Ultrafilter.compl_mem_iff_notMem.mpr (h v))
  obtain ⟨a, ha⟩ := Ultrafilter.nonempty_of_mem hm
  exact (Set.mem_iInter.mp ha (f a)) rfl

private theorem meas_color {I V : Type} {U : Ultrafilter I} {Θ : Cardinal}
    (hU : LPAC.Defs.IsCardinalComplete Θ U) (hV : #V < Θ) (k : ℕ)
    (f : (Fin k → I) → V) : ∃ v, Meas U k (fun s => f s = v) := by
  induction k with
  | zero => exact ⟨f Fin.elim0, rfl⟩
  | succ k ih =>
    choose v hv using fun a : I => ih (fun s => f (Fin.cons a s))
    obtain ⟨w, hw⟩ := large_fiber hU hV v
    exact ⟨w, mem_of_superset hw fun a ha => (show v a = w from ha) ▸ hv a⟩

private theorem partition_lists {Θ : Cardinal.{0}} (hΘ : LPAC.Defs.IsMeasurableCardinal Θ)
    {V : Type} (hV : #V < Θ) (c : List Θ.ord.ToType → V) :
    ∃ β : ℕ → Θ.ord.ToType, StrictMono β ∧ ∃ v : ℕ → V,
      ∀ {k : ℕ} (s : Fin k → ℕ), StrictMono s →
        c (List.ofFn fun j => β (s j)) = v k := by
  classical
  let I := Θ.ord.ToType
  have hI : #I = Θ := mk_ord_toType Θ
  obtain ⟨hω, U₀, hU₀, hfree₀⟩ := hΘ
  let e : Θ.out ≃ I := Classical.choice (Cardinal.eq.mp ((mk_out Θ).trans hI.symm))
  let U := U₀.map e
  have hU : LPAC.Defs.IsCardinalComplete Θ U := by
    intro ι hι A hA
    rw [Ultrafilter.mem_map, Set.preimage_iInter]
    exact hU₀ ι hι _ fun i => Ultrafilter.mem_map.mp (hA i)
  have ht (a : I) : Set.Ioi a ∈ U := by
    have hseg : #(Set.Iic a) < Θ := by
      have hs : ℵ₀ ≤ #I := by simpa only [hI] using hω.le
      have ho : (Cardinal.mk I).ord = typeLT I := by
        rw [hI]
        exact (Ordinal.type_toType Θ.ord).symm
      exact (Cardinal.mk_Iic_lt a ho hs).trans_le hI.le
    have h := hU (Set.Iic a) hseg (fun b => ({(b : I)} : Set I)ᶜ) fun b => by
      rw [Ultrafilter.mem_map, Set.preimage_compl, Ultrafilter.compl_mem_iff_notMem]
      have he : e ⁻¹' ({(b : I)} : Set I) = {e.symm b} := by
        ext x
        simp [Equiv.eq_symm_apply]
      simpa only [he] using hfree₀ (e.symm b)
    refine mem_of_superset h fun b hb => Set.mem_Ioi.mpr (lt_of_not_ge fun hba => ?_)
    exact (Set.mem_iInter.mp hb ⟨b, hba⟩) rfl
  choose v hv using fun k => meas_color hU hV k (fun s => c (List.ofFn s))
  let Good (p : List I) := ∀ q, q <+ p → ∀ k,
    Meas U k (fun s => c (q ++ List.ofFn s) = v (q.length + k))
  have empty : Good [] := by
    intro q hq k
    have eq := List.sublist_nil.mp hq
    subst q
    simpa using hv k
  have extend (p : List I) (hp : Good p) :
      ∃ a : I, (∀ b ∈ p, b < a) ∧ Good (p ++ [a]) := by
    let J := {q : List I // q ∈ p.sublists}
    have : Finite J := (List.finite_toSet p.sublists).to_subtype
    have hJ : #(J × ℕ) < Θ := mk_le_aleph0.trans_lt hω
    have hP (i : J × ℕ) :
        {a : I | Meas U i.2 (fun s =>
          c ((i.1.val ++ [a]) ++ List.ofFn s) = v ((i.1.val ++ [a]).length + i.2))} ∈ U := by
      have hh := hp _ (List.mem_sublists.mp i.1.property) (i.2 + 1)
      change {a | Meas U i.2 _} ∈ U at hh
      simpa [List.ofFn_succ, List.append_assoc, Nat.add_assoc, Nat.add_comm 1] using hh
    have hT : (⋂ b : {b // b ∈ p}, Set.Ioi (b : I)) ∈ U := by
      have : Finite {b // b ∈ p} := (List.finite_toSet p).to_subtype
      exact hU _ (mk_le_aleph0.trans_lt hω) _ fun b => ht b
    obtain ⟨a, ha⟩ := Ultrafilter.nonempty_of_mem (inter_mem (hU _ hJ _ hP) hT)
    refine ⟨a, fun b hb => Set.mem_iInter.mp ha.2 ⟨b, hb⟩, ?_⟩
    intro q hq k
    obtain ⟨l, r, rfl, hl, hr⟩ := List.sublist_append_iff.mp hq
    rcases List.sublist_singleton.mp hr with rfl | rfl
    · simpa using hp l hl k
    · exact Set.mem_iInter.mp ha.1 (⟨l, List.mem_sublists.mpr hl⟩, k)
  let pick (p : {p // Good p}) := (extend p.val p.property).choose
  let p : ℕ → {p // Good p} := Nat.rec ⟨[], empty⟩ fun _ q =>
    ⟨q.val ++ [pick q], (extend q.val q.property).choose_spec.2⟩
  let β n := pick (p n)
  have hp (n : ℕ) : (p n).val = List.ofFn (fun j : Fin n => β j) := by
    induction n with
    | zero => simp [p]
    | succ n ih =>
      rw [List.ofFn_succ']
      change (p n).val ++ [β n] = _
      simp [ih]
  have hβ : StrictMono β := by
    intro i j hij
    apply (extend (p j).val (p j).property).choose_spec.1
    rw [hp, List.mem_ofFn]
    exact ⟨⟨i, hij⟩, rfl⟩
  refine ⟨β, hβ, v, ?_⟩
  intro k s hs
  let n := (List.ofFn s).foldr max 0 + 1
  have hn : ∀ j, s j < n := by
    intro j
    have aux (l : List ℕ) : ∀ x ∈ l, x ≤ l.foldr max 0 := by
      induction l with
      | nil => simp
      | cons a l ih =>
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact le_max_left _ _
        · exact (ih x hx).trans (le_max_right _ _)
    exact Nat.lt_succ_of_le (aux _ _ (List.mem_ofFn.mpr ⟨j, rfl⟩))
  let q := List.ofFn (fun j => β (s j))
  have hq : q <+ (p n).val := by
    rw [hp n]
    have hq₁ : q.Pairwise (· < ·) := List.pairwise_ofFn.mpr fun _ _ h => hβ (hs h)
    have hq₂ : (List.ofFn fun j : Fin n => β j).Pairwise (· < ·) :=
      List.pairwise_ofFn.mpr fun _ _ h => hβ h
    apply List.sublist_of_subperm_of_pairwise (r := (· < ·)) _ hq₁ hq₂
    apply List.subperm_of_subset hq₁.nodup
    intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    exact List.mem_ofFn.mpr ⟨⟨s j, hn j⟩, rfl⟩
  have hh := (p n).property q hq 0
  simpa [Meas, q] using hh

private theorem partition_fin {Θ : Cardinal.{0}} (hΘ : LPAC.Defs.IsMeasurableCardinal Θ)
    {V : Type} (hV : #V < Θ) (c : (k : ℕ) → (Fin k → Θ.ord.ToType) → V) :
    ∃ β : ℕ → Θ.ord.ToType, StrictMono β ∧ ∃ v : ℕ → V,
      ∀ {k : ℕ} (s : Fin k → ℕ), StrictMono s → c k (fun j => β (s j)) = v k := by
  let color (p : Σ n, Fin n → Θ.ord.ToType) := c p.1 p.2
  obtain ⟨β, hβ, v, hv⟩ := partition_lists hΘ hV
    (fun l => color (List.equivSigmaTuple l))
  refine ⟨β, hβ, v, fun {k} s hs => ?_⟩
  have h := hv s hs
  change color (List.equivSigmaTuple (List.equivSigmaTuple.symm ⟨k, fun j => β (s j)⟩)) = v k at h
  simpa only [Equiv.apply_symm_apply] using h

-- Step 2. The labeled-tree theorem.

section RankedGame

variable {X Y L : Type} (cx : X → X → Prop) (cy : Y → Y → Prop)
  (lx : X → L) (ly : Y → L)

private inductive IWins : X → Y → Prop
  | mismatch {x y} : lx x ≠ ly y → IWins x y
  | step {x y} (x' : X) : cx x x' → (∀ y', cy y y' → IWins x' y') → IWins x y

private def IWinsRank : Ordinal.{0} → X → Y → Prop :=
  wellFounded_lt.fix fun γ next x y =>
    lx x ≠ ly y ∨ ∃ x', cx x x' ∧ ∀ y', cy y y' → ∃ γ', ∃ h : γ' < γ, next γ' h x' y'

private theorem iwinsRank_iff (γ : Ordinal.{0}) (x : X) (y : Y) :
    IWinsRank cx cy lx ly γ x y ↔ lx x ≠ ly y ∨
      ∃ x', cx x x' ∧ ∀ y', cy y y' → ∃ γ' < γ, IWinsRank cx cy lx ly γ' x' y' := by
  unfold IWinsRank
  rw [WellFounded.fix_eq]
  simp only [exists_prop]

private theorem iwins_has_rank {x : X} {y : Y} (h : IWins cx cy lx ly x y) :
    ∃ γ, IWinsRank cx cy lx ly γ x y := by
  induction h with
  | mismatch h => exact ⟨0, (iwinsRank_iff cx cy lx ly _ _ _).mpr (Or.inl h)⟩
  | @step x y x' hx _ ih =>
    choose r hr using fun b : {b // cy y b} => ih b.val b.property
    refine ⟨⨆ b, r b + 1, (iwinsRank_iff cx cy lx ly _ _ _).mpr (Or.inr ⟨x', hx, ?_⟩)⟩
    exact fun b hb => ⟨r ⟨b, hb⟩, Ordinal.lt_iSup_add_one r ⟨b, hb⟩, hr ⟨b, hb⟩⟩

private theorem iwins_of_rank (γ : Ordinal.{0}) {x : X} {y : Y}
    (h : IWinsRank cx cy lx ly γ x y) : IWins cx cy lx ly x y := by
  induction γ using WellFoundedLT.induction generalizing x y with
  | ind γ ih =>
    rcases (iwinsRank_iff cx cy lx ly γ x y).mp h with hne | ⟨x', hx, hnext⟩
    · exact IWins.mismatch hne
    · refine IWins.step x' hx fun y' hy => ?_
      obtain ⟨γ', hlt, hw⟩ := hnext y' hy
      exact ih γ' hlt hw

private noncomputable def rank {x : X} {y : Y} (h : IWins cx cy lx ly x y) : Ordinal.{0} :=
  WellFoundedLT.min {γ | IWinsRank cx cy lx ly γ x y} (iwins_has_rank cx cy lx ly h)

private theorem rank_move {x : X} {y : Y} (h : IWins cx cy lx ly x y) (he : lx x = ly y) :
    ∃ x', cx x x' ∧ ∀ y', cy y y' → ∃ h' : IWins cx cy lx ly x' y',
      rank cx cy lx ly h' < rank cx cy lx ly h := by
  have hr : IWinsRank cx cy lx ly (rank cx cy lx ly h) x y :=
    wellFounded_lt.prop_min (iwins_has_rank cx cy lx ly h)
  rcases (iwinsRank_iff cx cy lx ly _ _ _).mp hr with hne | ⟨x', hx', hh⟩
  · exact (hne he).elim
  refine ⟨x', hx', fun y' hy => ?_⟩
  obtain ⟨γ', hlt, hw⟩ := hh y' hy
  refine ⟨iwins_of_rank cx cy lx ly γ' hw, lt_of_le_of_lt (le_of_not_gt ?_) hlt⟩
  exact wellFounded_lt.not_lt_min {γ | IWinsRank cx cy lx ly γ x' y'} hw

end RankedGame

-- Lists store the most recent move first, so taking a child is a cons.
private def child {S : Type} (x y : List S) : Prop := ∃ m, y = m :: x

private theorem hom_of_not_iwins {S T L : Type} (l : List S → L) (r : List T → L)
    (h : ¬ IWins child child l r [] []) :
    ∃ φ : List S → List T, φ [] = [] ∧
      (∀ x x', child x x' → child (φ x) (φ x')) ∧ ∀ x, l x = r (φ x) := by
  classical
  have next {x y} (hn : ¬ IWins child child l r x y) (m : S) :
      ∃ y', child y y' ∧ ¬ IWins child child l r (m :: x) y' := by
    by_contra! hh
    exact hn (IWins.step (m :: x) ⟨m, rfl⟩ hh)
  let f : (x : List S) → {y : List T // ¬ IWins child child l r x y} :=
    List.rec ⟨[], h⟩ fun m _ fy =>
      ⟨(next fy.property m).choose, (next fy.property m).choose_spec.2⟩
  refine ⟨fun x => (f x).val, rfl, ?_, fun x => not_not.mp fun hn => (f x).property (.mismatch hn)⟩
  rintro x _ ⟨m, rfl⟩
  exact (next (f x).property m).choose_spec.1

private noncomputable def ladder {I L : Type} [Preorder I] {S : I → Type}
    (lab : (i : I) → List (S i) → L) :
    (k : ℕ) → (s : Fin (k + 1) → I) → Option (List (S (s 0)))
  | 0, _ => some []
  | k + 1, s => by
    classical
    exact if StrictMono s then
      match ladder lab k (Fin.init s), ladder lab k (Fin.tail s) with
      | some x, some y =>
        if hw : IWins child child (lab (s 0)) (lab (s 1)) x y then
          if he : lab (s 0) x = lab (s 1) y then
            some (rank_move child child _ _ hw he).choose
          else none
        else none
      | _, _ => none
    else none

private theorem labeled_trees {Θ : Cardinal.{0}} (hΘ : LPAC.Defs.IsMeasurableCardinal Θ)
    {L : Type} (hL : #L < Θ) {S : Θ.ord.ToType → Type}
    (lab : (i : Θ.ord.ToType) → List (S i) → L) :
    ∃ i j, i < j ∧ ∃ φ : List (S i) → List (S j), φ [] = [] ∧
      (∀ x x', child x x' → child (φ x) (φ x')) ∧ ∀ x, lab i x = lab j (φ x) := by
  classical
  by_contra! bad
  have roots {i j} (hij : i < j) : IWins child child (lab i) (lab j) [] [] :=
    not_not.mp fun hn => by
      obtain ⟨φ, hφ, hchild, hl⟩ := hom_of_not_iwins _ _ hn
      obtain ⟨x, hx⟩ := bad i j hij φ hφ hchild
      exact hx (hl x)
  let c : (k : ℕ) → (Fin k → Θ.ord.ToType) → Option L
    | 0, _ => none
    | k + 1, s => (ladder lab k s).map (lab (s 0))
  have hc : #(Option L) < Θ := by
    rw [mk_option]
    exact add_one_lt_of_lt hΘ.1.le hL
  obtain ⟨β, hβ, v, hv⟩ := partition_fin hΘ hc c
  let window (k i : ℕ) (j : Fin (k + 1)) := β (i + j)
  have win_tail (k i : ℕ) : Fin.tail (window (k + 1) i) = window k (i + 1) := by
    funext j
    change β (i + (j.val + 1)) = β (i + 1 + j.val)
    congr 1
    omega
  have win_mono (k i : ℕ) : StrictMono (window k i) :=
    fun _ _ h => hβ (Nat.add_lt_add_left h i)
  have win_color (k i : ℕ) :
      (ladder lab k (window k i)).map (lab (β i)) = v (k + 1) := by
    exact hv (fun j : Fin (k + 1) => i + j.val) (fun _ _ h => Nat.add_lt_add_left h _)
  let Good (k : ℕ) (x : (i : ℕ) → List (S (β i))) :=
    (∀ i, ladder lab k (window k i) = some (x i)) ∧
    ∀ i, IWins child child (lab (β i)) (lab (β (i + 1))) (x i) (x (i + 1))
  have extend {k x} (hx : Good k x) :
      ∃ y, ∃ hy : Good (k + 1) y,
        rank child child _ _ (hy.2 0) < rank child child _ _ (hx.2 0) := by
    -- The next level chooses the first player's move from every adjacent pair.
    have he (i : ℕ) : lab (β i) (x i) = lab (β (i + 1)) (x (i + 1)) := by
      have a := win_color k i
      have b := win_color k (i + 1)
      rw [hx.1 i] at a
      rw [hx.1 (i + 1)] at b
      exact Option.some.inj (a.trans b.symm)
    let y i := (rank_move child child _ _ (hx.2 i) (he i)).choose
    have hy (i : ℕ) : child (x i) (y i) :=
      (rank_move child child _ _ (hx.2 i) (he i)).choose_spec.1
    have hw (i : ℕ) := (rank_move child child _ _ (hx.2 i) (he i)).choose_spec.2
      (y (i + 1)) (hy (i + 1))
    refine ⟨y, ?_, (hw 0).choose_spec⟩
    refine ⟨fun i => ?_, fun i => (hw i).choose⟩
    unfold ladder
    rw [ite_eq_left (win_mono (k + 1) i)]
    -- Convert the two windows before inspecting their ladder values.
    have hi := hx.1 i
    have hj := hx.1 (i + 1)
    change ladder lab k (Fin.init (window (k + 1) i)) = some (x i) at hi
    -- The tail index and its node type are transported together.
    have ht : ladder lab k (Fin.tail (window (k + 1) i)) = some (x (i + 1)) := by
      have eq {a b : Fin (k + 1) → Θ.ord.ToType} (h : a = b) :
          HEq (ladder lab k a) (ladder lab k b) := by
        cases h
        rfl
      exact (eq_of_heq (eq (a := Fin.tail (window (k + 1) i)) (b := window k (i + 1)) (win_tail k i))).trans hj
    rw [hi, ht]
    change (if hw : IWins child child (lab (β i)) (lab (β (i + 1))) (x i) (x (i + 1)) then
      if he : lab (β i) (x i) = lab (β (i + 1)) (x (i + 1)) then
        some (rank_move child child _ _ hw he).choose else none else none) = some (y i)
    rw [dite_eq_left (hx.2 i), dite_eq_left (he i)]
  let xs : (k : ℕ) → {x // Good k x} := Nat.rec
    ⟨fun _ => [], fun _ => rfl, fun i => roots (hβ (Nat.lt_succ_self i))⟩
    (fun _ x => ⟨(extend x.property).choose, (extend x.property).choose_spec.1⟩)
  let r (k : ℕ) := rank child child _ _ ((xs k).property.2 0)
  obtain ⟨m, hm, hmin⟩ := (wellFounded_lt (α := Ordinal.{0})).has_min (Set.range r)
    ⟨r 0, ⟨0, rfl⟩⟩
  obtain ⟨k, rfl⟩ := hm
  exact hmin (r (k + 1)) ⟨k + 1, rfl⟩ (extend (xs k).property).choose_spec.2

-- Step 3. Generated subpresheaves and extension of partial maps.

section Presheaves

variable {D : Type} [SmallCategory D]

private abbrev Elements (B : D ⥤ Type) := Σ d, B.obj d

private def elementsMap {B M : D ⥤ Type} (f : B ⟶ M) : Elements B → Elements M :=
  fun x => ⟨x.1, f.app x.1 x.2⟩

private def support {B : D ⥤ Type} (G : Subfunctor B) : Set (Elements B) :=
  {x | x.2 ∈ G.obj x.1}

private def supportEquiv {B : D ⥤ Type} (G : Subfunctor B) :
    Elements G.toFunctor ≃ support G where
  toFun x := ⟨⟨x.1, x.2.val⟩, x.2.property⟩
  invFun x := ⟨x.val.1, ⟨x.val.2, x.property⟩⟩
  left_inv := by rintro ⟨_, _, _⟩; rfl
  right_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl

private abbrev SmallSets (κ : Cardinal.{0}) (X : Type) := {S : Set X // #S < κ}

private instance smallSetsFiltered (κ : Cardinal.{0}) [Fact κ.IsRegular] (X : Type) :
    IsCardinalFiltered (SmallSets κ X) κ := by
  apply isCardinalFiltered_preorder
  intro J f hJ
  refine ⟨⟨⋃ j, (f j).val, (card_iUnion_lt_iff_forall_of_isRegular Fact.out hJ).mpr
    fun j => (f j).property⟩, ?_⟩
  exact fun j => Set.subset_iUnion (fun i => (f i).val) j

private def smallSingleton {X : Type} (κ : Cardinal.{0}) [Fact κ.IsRegular] (x : X) :
    SmallSets κ X :=
  ⟨{x}, by rw [mk_singleton]; exact one_lt_aleph0.trans_le (Fact.out : κ.IsRegular).aleph0_le⟩

private def smallPair {X : Type} (κ : Cardinal.{0}) [Fact κ.IsRegular] (x y : X) :
    SmallSets κ X :=
  ⟨{x, y}, (mk_insert_le).trans_lt (by
    rw [mk_singleton]
    rw [one_add_one_eq_two]
    exact (ofNat_lt_aleph0 (n := 2)).trans_le (Fact.out : κ.IsRegular).aleph0_le)⟩

private def cl (A : ObjectProperty (D ⥤ Type)) (B : D ⥤ Type) (S : Set (Elements B)) :
    Subfunctor B :=
  ⨅ G : {G : Subfunctor B // A G.toFunctor ∧ S ⊆ support G}, G.val

private theorem subset_cl (A : ObjectProperty (D ⥤ Type)) (B : D ⥤ Type)
    (S : Set (Elements B)) : S ⊆ support (cl A B S) := by
  intro x hx
  change x.2 ∈ (cl A B S).obj x.1
  rw [cl, Subfunctor.iInf_obj]
  exact Set.mem_iInter.mpr fun G => G.property.2 hx

private theorem cl_le {A : ObjectProperty (D ⥤ Type)} {B : D ⥤ Type}
    {S : Set (Elements B)} {G : Subfunctor B} (hG : A G.toFunctor) (h : S ⊆ support G) :
    cl A B S ≤ G := iInf_le (fun H : {H : Subfunctor B // A H.toFunctor ∧ S ⊆ support H} => H.val) ⟨G, hG, h⟩

private theorem cl_mono (A : ObjectProperty (D ⥤ Type)) (B : D ⥤ Type)
    {S T : Set (Elements B)} (h : S ⊆ T) : cl A B S ≤ cl A B T :=
  le_iInf fun G => cl_le G.property.1 (h.trans G.property.2)

private theorem iInf_mem {A : ObjectProperty (D ⥤ Type)}
    (hLim : ∀ (J : Type) [SmallCategory J], A.IsClosedUnderLimitsOfShape J)
    {B : D ⥤ Type} (hB : A B) {J : Type} (G : J → Subfunctor B)
    (hG : ∀ j, A (G j).toFunctor) : A (⨅ j, G j).toFunctor := by
  let W := ⨅ j, G j
  let c : WidePullbackCone (fun j => (G j).ι) :=
    WidePullbackCone.mk W.ι (fun j => Subfunctor.homOfLe (iInf_le G j)) (by simp)
  have lift (t : WidePullbackCone (fun j => (G j).ι)) : Subfunctor.range t.base ≤ W := by
    apply le_iInf
    intro j
    rw [← t.condition j, Subfunctor.range_comp]
    intro d x hx
    obtain ⟨y, _, rfl⟩ := hx
    exact y.property
  have hc : IsLimit c := by
    apply WidePullbackCone.IsLimit.mk c (fun t => Subfunctor.lift t.base (lift t))
    · exact fun t => rfl
    · intro t j
      apply (cancel_mono (G j).ι).mp
      change (Subfunctor.lift t.base (lift t) ≫ Subfunctor.homOfLe (iInf_le G j)) ≫ (G j).ι =
        t.π j ≫ (G j).ι
      rw [Category.assoc, Subfunctor.homOfLe_ι, t.condition j]
      rfl
    · intro t m hm _
      exact (cancel_mono W.ι).mp hm
  let := hLim (WidePullbackShape J)
  exact A.prop_of_isLimit hc (fun j => match j with | none => hB | some j => hG j)

private theorem cl_mem {A : ObjectProperty (D ⥤ Type)}
    (hLim : ∀ (J : Type) [SmallCategory J], A.IsClosedUnderLimitsOfShape J)
    {B : D ⥤ Type} (hB : A B) (S : Set (Elements B)) : A (cl A B S).toFunctor :=
  iInf_mem hLim hB _ fun j => j.property.1

private abbrev DirectedUnionClosed (A : ObjectProperty (D ⥤ Type)) (κ : Cardinal.{0}) [Fact κ.IsRegular] :=
  ∀ (J : Type) [Preorder J] [IsCardinalFiltered J κ] (F : J ⥤ D ⥤ Type),
    (∀ {i j : J} (f : i ⟶ j), Mono (F.map f)) →
    (∀ j, A (F.obj j)) → ∀ (c : Cocone F), IsColimit c → A c.pt

private def subfunctorDiagram {B : D ⥤ Type} {J : Type} [Preorder J]
    (G : J → Subfunctor B) (hG : Monotone G) : J ⥤ D ⥤ Type where
  obj j := (G j).toFunctor
  map f := Subfunctor.homOfLe (hG (leOfHom f))
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

private theorem iSup_mem {κ : Cardinal.{0}} [Fact κ.IsRegular]
    {A : ObjectProperty (D ⥤ Type)} (hDir : DirectedUnionClosed A κ)
    {B : D ⥤ Type} {J : Type} [Preorder J] [IsCardinalFiltered J κ]
    (G : J → Subfunctor B) (hG : Monotone G) (hA : ∀ j, A (G j).toFunctor) :
    A (⨆ j, G j).toFunctor := by
  have := isFiltered_of_isCardinalFiltered J κ
  let F := subfunctorDiagram G hG
  let c : Cocone F :=
    { pt := (⨆ j, G j).toFunctor
      ι := { app := fun j => Subfunctor.homOfLe (le_iSup G j)
             naturality := by intros; ext; rfl } }
  refine hDir J F (fun f => inferInstanceAs (Mono (Subfunctor.homOfLe (hG (leOfHom f)))))
    hA c ?_
  apply evaluationJointlyReflectsColimits
  intro d
  apply Types.FilteredColimit.isColimitOf'
  · rintro ⟨x, hx⟩
    change x ∈ (⨆ j, G j).obj d at hx
    rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hx
    obtain ⟨j, hj⟩ := hx
    exact ⟨j, ⟨x, hj⟩, rfl⟩
  · intro j x y h
    refine ⟨j, 𝟙 j, ?_⟩
    exact Subtype.ext (congrArg (fun u : (⨆ j, G j).toFunctor.obj d => u.val) h)

private def powerPresheaf (N : D ⥤ Type) (J : Type) : D ⥤ Type where
  obj d := J → N.obj d
  map f := ↾fun x j => N.map f (x j)
  map_id d := by ext x j; simp
  map_comp f g := by ext x j; simp

private def powerEval (N : D ⥤ Type) {J : Type} (j : J) : powerPresheaf N J ⟶ N where
  app _ := ↾fun x => x j

private theorem power_mem {A : ObjectProperty (D ⥤ Type)}
    (hLim : ∀ (J : Type) [SmallCategory J], A.IsClosedUnderLimitsOfShape J)
    {N : D ⥤ Type} (hN : A N) (J : Type) : A (powerPresheaf N J) := by
  let c : Fan (fun _ : J => N) := Fan.mk _ (powerEval N)
  have hc : IsLimit c := by
    refine Fan.IsLimit.mk c
      (fun t => { app := fun d => ↾fun x j => t.proj j |>.app d x
                  naturality := by
                    intro d d' f
                    ext x
                    funext j
                    exact NatTrans.naturality_apply (t.proj j) f x }) ?_ ?_
    · exact fun _ _ => rfl
    · intro t m hm
      ext d x
      funext j
      exact congr_hom (NatTrans.congr_app (hm j) d) x
  have := hLim (Discrete J)
  exact A.prop_of_isLimit hc (fun _ => hN)

private abbrev PartialTable {M N : D ⥤ Type} {κ : Cardinal.{0}}
    (F : SmallSets κ (Elements M)) := (x : F.val) → N.obj x.val.1

private def restrictTable {M N : D ⥤ Type} {κ : Cardinal.{0}}
    {F G : SmallSets κ (Elements M)} (h : F ≤ G) (q : PartialTable (N := N) G) :
    PartialTable (N := N) F := fun x => q ⟨x.val, h x.property⟩

private theorem hom_eq_on_generators {A : ObjectProperty (D ⥤ Type)}
    [A.IsClosedUnderIsomorphisms]
    (hLim : ∀ (J : Type) [SmallCategory J], A.IsClosedUnderLimitsOfShape J)
    {M N : D ⥤ Type} (hM : A M) (hN : A N) {S : Set (Elements M)}
    (gen : ∀ G : Subfunctor M, A G.toFunctor → S ⊆ support G → G = ⊤)
    (f g : M ⟶ N) (h : ∀ s ∈ S, f.app s.1 s.2 = g.app s.1 s.2) : f = g := by
  let T : Subfunctor M := ⊤
  have hT : A T.toFunctor := A.prop_of_iso (asIso T.ι).symm hM
  let G := Subfunctor.equalizer (T.ι ≫ f) (T.ι ≫ g)
  have hG : A G.toFunctor := by
    have := hLim WalkingParallelPair
    exact A.prop_of_isLimit (Subfunctor.equalizer.forkIsLimit _ _)
      (fun d => match d with | .zero => hT | .one => hN)
  have htop : G = ⊤ := gen G hG fun s hs => ⟨Set.mem_univ _, h s hs⟩
  ext d x
  have hx : x ∈ G.obj d := by rw [htop]; exact Set.mem_univ _
  exact hx.2

set_option backward.isDefEq.respectTransparency false in
private theorem extension_lemma {κ : Cardinal.{0}} [Fact κ.IsRegular]
    {A : ObjectProperty (D ⥤ Type)}
    (hLim : ∀ (J : Type) [SmallCategory J], A.IsClosedUnderLimitsOfShape J)
    (hDir : DirectedUnionClosed A κ) [A.IsClosedUnderIsomorphisms] {M N : D ⥤ Type} (hM : A M) (hN : A N)
    (S : Set (Elements M)) (t : (s : S) → N.obj s.val.1)
    (generates : ∀ G : Subfunctor M, A G.toFunctor → S ⊆ support G → G = ⊤)
    (J : (F : SmallSets κ (Elements M)) → PartialTable (N := N) F → Prop)
    (nonempty : ∀ F, ∃ q, J F q)
    (restricts : ∀ {F G} (h : F ≤ G) {q}, J G q → J F (restrictTable h q))
    (extendTable : ∀ {F G} (h : F ≤ G) {q}, J F q → ∃ q', J G q' ∧ restrictTable h q' = q)
    (natural : ∀ F q, J F q → ∀ {d d'} (f : d ⟶ d') (x : M.obj d)
      (hx : (⟨d, x⟩ : Elements M) ∈ F.val) (hy : (⟨d', M.map f x⟩ : Elements M) ∈ F.val),
      N.map f (q ⟨⟨d, x⟩, hx⟩) = q ⟨⟨d', M.map f x⟩, hy⟩)
    (fixed : ∀ F q, J F q → ∀ (s : S) (hs : s.val ∈ F.val), q ⟨s.val, hs⟩ = t s) :
    ∃! j : M ⟶ N, ∀ F q, J F q → ∀ x : F.val, j.app x.val.1 x.val.2 = q x := by
  classical
  let I := SmallSets κ (Elements M)
  -- Restriction is surjective, so precomposition embeds tables into the next stage.
  let Q (F : I) := {q // J F q}
  let res {F G : I} (h : F ≤ G) (q : Q G) : Q F :=
    ⟨restrictTable h q.val, restricts h q.property⟩
  have surj {F G : I} (h : F ≤ G) : Function.Surjective (res h) := by
    intro q
    obtain ⟨q', hq', he⟩ := extendTable h q.property
    exact ⟨⟨q', hq'⟩, Subtype.ext he⟩
  let T : I ⥤ D ⥤ Type :=
    { obj := fun F => powerPresheaf N (Q F)
      map := fun f => { app := fun _ => ↾fun p q => p (res (leOfHom f) q) }
      map_id := by intro F; ext d p; rfl
      map_comp := by intro a b c f g; ext d p; rfl }
  have mono_app {F G : I} (f : F ⟶ G) (d : D) :
      Function.Injective ((T.map f).app d) := by
    intro p q h
    funext x
    obtain ⟨y, rfl⟩ := surj (leOfHom f) x
    exact congrFun h y
  let Z := colimit T
  have hZ : A Z := by
    apply hDir _ T _ (fun F => power_mem hLim hN (Q F)) _ (colimit.isColimit T)
    intro F G f
    exact (NatTrans.mono_iff_mono_app _).mpr fun d => (mono_iff_injective _).mpr (mono_app f d)
  have := isFiltered_of_isCardinalFiltered I κ
  have inj (F : I) (d : D) : Function.Injective ((colimit.ι T F).app d) := by
    intro p q hpq
    let E := (evaluation D (Type 0)).obj d
    have hc := isColimitOfPreserves E (colimit.isColimit T)
    have he : ((E.mapCocone (colimit.cocone T)).ι.app F) p =
        ((E.mapCocone (colimit.cocone T)).ι.app F) q := hpq
    obtain ⟨G, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' hc p q).mp he
    exact mono_app f d hf
  have commute {F G : I} (h : F ≤ G) (d : D) (p : Q F → N.obj d) :
      (colimit.ι T G).app d (fun q => p (res h q)) = (colimit.ι T F).app d p :=
    congr_hom (NatTrans.congr_app (colimit.w T (homOfLE h)) d) p
  let F₀ : I := ⟨∅, by simp; exact aleph0_pos.trans_le (Fact.out : κ.IsRegular).aleph0_le⟩
  let Δ : N ⟶ Z :=
    (show N ⟶ T.obj F₀ from { app := fun _ => ↾fun x _ => x }) ≫ colimit.ι T F₀
  have constant (F : I) (d : D) (y : N.obj d) :
      Δ.app d y = (colimit.ι T F).app d (fun _ => y) :=
    (commute (show F₀ ≤ F from Set.empty_subset _) d (fun _ => y)).symm
  have : Mono Δ := (NatTrans.mono_iff_mono_app _).mpr fun d =>
    (mono_iff_injective _).mpr fun x y h => by
      obtain ⟨q, hq⟩ := nonempty F₀
      exact congrFun (inj F₀ d h) ⟨q, hq⟩
  let F₁ (x : Elements M) := smallSingleton κ x
  let table (x : Elements M) (q : Q (F₁ x)) : N.obj x.1 :=
    q.val ⟨x, Set.mem_singleton _⟩
  have singleton_le (x : Elements M) {F : I} (h : x ∈ F.val) : F₁ x ≤ F :=
    Set.singleton_subset_iff.mpr h
  let e : M ⟶ Z :=
    { app := fun d => ↾fun x => (colimit.ι T (F₁ ⟨d, x⟩)).app d (table ⟨d, x⟩)
      naturality := by
        intro d d' f
        ext x
        let x₀ : Elements M := ⟨d, x⟩
        let x₁ : Elements M := ⟨d', M.map f x⟩
        let F := smallPair κ x₀ x₁
        have h₀ : x₀ ∈ F.val := Set.mem_insert _ _
        have h₁ : x₁ ∈ F.val := Set.mem_insert_of_mem _ (Set.mem_singleton _)
        change (colimit.ι T (F₁ x₁)).app d' (table x₁) =
          Z.map f ((colimit.ι T (F₁ x₀)).app d (table x₀))
        rw [← commute (singleton_le x₁ h₁) d', ← commute (singleton_le x₀ h₀) d]
        rw [← NatTrans.naturality_apply (colimit.ι T F) f]
        congr 1
        funext q
        exact (natural F q.val q.property f x h₀ h₁).symm }
  have agree (s : S) : e.app s.val.1 s.val.2 = Δ.app s.val.1 (t s) := by
    rw [constant (F₁ s.val)]
    change (colimit.ι T (F₁ s.val)).app s.val.1 (table s.val) = _
    congr 1
    funext q
    exact fixed _ q.val q.property s (Set.mem_singleton _)
  -- The pullback contains the generators, so its first projection covers all of M.
  let p : pullback e Δ ⟶ M := pullback.fst _ _
  have hP : A (pullback e Δ) := by
    have := hLim WalkingCospan
    exact A.prop_limit (cospan e Δ)
      (fun d => match d with | .left => hM | .right => hN | .one => hZ)
  let G := Subfunctor.range p
  have hG : A G.toFunctor := by
    exact A.prop_of_iso (asIso (Subfunctor.toRange p)) hP
  have heq : G = ⊤ := generates G hG fun s hs => by
    let E := (evaluation D (Type 0)).obj s.1
    have hp := (IsPullback.of_hasPullback e Δ).map E
    obtain ⟨v, hv, _⟩ := Types.exists_of_isPullback hp s.2 (t ⟨s, hs⟩) (agree ⟨s, hs⟩)
    exact ⟨v, hv⟩
  let lift : M ⟶ G.toFunctor :=
    Subfunctor.lift (𝟙 M) (by rw [heq]; exact le_top)
  let k := lift ≫ (asIso (Subfunctor.toRange p)).inv
  have hk : k ≫ p = 𝟙 M := by
    change (lift ≫ (asIso (Subfunctor.toRange p)).inv) ≫ p = _
    calc
      _ = lift ≫ (asIso (Subfunctor.toRange p)).inv ≫
          (Subfunctor.toRange p ≫ G.ι) :=
        (Category.assoc _ _ _).trans
          (congrArg (fun a => lift ≫ (asIso (Subfunctor.toRange p)).inv ≫ a)
            (Subfunctor.toRange_ι p).symm)
      _ = lift ≫ G.ι := by
        change lift ≫ (asIso (Subfunctor.toRange p)).inv ≫
          (asIso (Subfunctor.toRange p)).hom ≫ G.ι = _
        rw [Iso.inv_hom_id_assoc]
      _ = _ := rfl
  let j := k ≫ pullback.snd e Δ
  have hj : j ≫ Δ = e := by
    change (k ≫ pullback.snd e Δ) ≫ Δ = e
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hk, Category.id_comp]
  have agrees (F q) (hq : J F q) (x : F.val) : j.app x.val.1 x.val.2 = q x := by
    have eq := congr_hom (NatTrans.congr_app hj x.val.1) x.val.2
    change Δ.app x.val.1 (j.app x.val.1 x.val.2) =
      (colimit.ι T (F₁ x.val)).app x.val.1 (table x.val) at eq
    rw [constant (F₁ x.val)] at eq
    exact congrFun (inj _ _ eq) (res (singleton_le x.val x.property) ⟨q, hq⟩)
  refine ⟨j, agrees, fun j' hj' => hom_eq_on_generators hLim hM hN generates j' j ?_⟩
  intro s _
  obtain ⟨q, hq⟩ := nonempty (F₁ s)
  let x : (F₁ s).val := ⟨s, Set.mem_singleton s⟩
  exact (hj' (F₁ s) q hq x).trans (agrees (F₁ s) q hq x).symm

private theorem cl_generates {A : ObjectProperty (D ⥤ Type)}
    {B : D ⥤ Type} (S : Set (Elements B)) (G : Subfunctor (cl A B S).toFunctor)
    (hG : A G.toFunctor) [A.IsClosedUnderIsomorphisms]
    (hS : S ⊆ support (G.image (cl A B S).ι)) : G = ⊤ := by
  let p := G.ι ≫ (cl A B S).ι
  have hr : Subfunctor.range p = G.image (cl A B S).ι := by
    rw [Subfunctor.range_comp, Subfunctor.range_ι]
  have ha : A (G.image (cl A B S).ι).toFunctor := by
    rw [← hr]
    exact A.prop_of_iso (asIso (Subfunctor.toRange p)) hG
  have hle := cl_le ha hS
  apply top_unique
  intro d x _
  obtain ⟨y, hy, he⟩ := hle d x.property
  exact (Subtype.ext he : y = x) ▸ hy

-- Step 4. Atomic labels and a uniform bound on small generated subpresheaves.

private abbrev Move (κ : Cardinal.{0}) (M : D ⥤ Type) :=
  Σ F : SmallSets κ κ.out, F.val → Elements M

private abbrev Position (κ : Cardinal.{0}) := ℕ × κ.out

private noncomputable def moveEntry {κ : Cardinal.{0}} {M : D ⥤ Type}
    (m : Move κ M) (p : κ.out) : Option (Elements M) := by
  classical
  exact if h : p ∈ m.1.val then some (m.2 ⟨p, h⟩) else none

private noncomputable def entry {κ : Cardinal.{0}} {M : D ⥤ Type}
    (x : List (Move κ M)) (p : Position κ) : Option (Elements M) :=
  x[p.1]?.bind fun m => moveEntry m p.2

private theorem move_covers {κ : Cardinal.{0}} {M : D ⥤ Type}
    (F : SmallSets κ (Elements M)) :
    ∃ m : Move κ M, ∀ x : F.val, ∃ i, moveEntry m i = some x.val := by
  classical
  let f : F.val ↪ κ.out :=
    Classical.choice ((Cardinal.le_def _ _).mp (F.property.le.trans_eq (mk_out κ).symm))
  let H : SmallSets κ κ.out := ⟨Set.range f, mk_range_le.trans_lt F.property⟩
  let e : F.val ≃ H.val := Equiv.ofInjective f f.injective
  refine ⟨⟨H, fun i => (e.symm i).val⟩, fun x => ⟨f x, ?_⟩⟩
  have hx : f x ∈ H.val := ⟨x, rfl⟩
  simp only [moveEntry, dite_eq_left hx, Option.some.injEq]
  exact congrArg Subtype.val (e.symm_apply_apply x)

private abbrev Arrows (D : Type) [SmallCategory D] := Σ d d' : D, d ⟶ d'

private def restrictionGraph (M : D ⥤ Type) (f : Arrows D) (x y : Elements M) : Prop :=
  ∃ u : M.obj f.1, x = ⟨f.1, u⟩ ∧ y = ⟨f.2.1, M.map f.2.2 u⟩

private abbrev Atomic (κ : Cardinal.{0}) (D : Type) [SmallCategory D] (S : Type) :=
  (Position κ × D) ⊕ (Position κ × Position κ) ⊕
    (Position κ × Option S) ⊕ ((Arrows D × Position κ × Position κ) ⊕ ℕ)

private noncomputable def sizeBound (κ : Cardinal.{0}) (D : Type) [SmallCategory D] : Cardinal.{0} :=
  max ℵ₀ (max κ (#D + #(Arrows D)))

private theorem atomic_bound {κ : Cardinal.{0}} {S : Type} (hS : #S < κ)
    : #(Set (Atomic κ D S)) ≤ 2 ^ sizeBound κ D := by
  let τ := sizeBound κ D
  have hω : ℵ₀ ≤ τ := le_max_left _ _
  have hk : κ ≤ τ := (le_max_left _ _).trans (le_max_right _ _)
  have hd : #D ≤ τ := (le_self_add).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hu : #(Arrows D) ≤ τ :=
    (le_add_self).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hp : ℵ₀ * #κ.out ≤ τ := by
    rw [mk_out]
    exact mul_le_of_le hω hω hk
  have hs : #(Option S) ≤ τ := by
    rw [mk_option]
    exact (add_one_le_of_lt hS).trans hk
  rw [mk_set]
  apply power_le_power_left two_ne_zero
  change #(Atomic κ D S) ≤ τ
  simp only [Atomic, mk_sum, mk_prod, mk_nat, Cardinal.lift_id]
  exact add_le_of_le hω (mul_le_of_le hω hp hd)
    (add_le_of_le hω (mul_le_of_le hω hp hp)
      (add_le_of_le hω (mul_le_of_le hω hp hs)
        (add_le_of_le hω (mul_le_of_le hω hu (mul_le_of_le hω hp hp)) hω)))

-- Depth facts record the empty moves. The sort facts determine the domain of each move.
private def atomicLabel {κ : Cardinal.{0}} {M : D ⥤ Type} {S : Type}
    (named : Option S → Elements M) (x : List (Move κ M)) : Set (Atomic κ D S) :=
  Set.ofPred fun (a : Atomic κ D S) => match a with
    | .inl (p, d) => ∃ u : M.obj d, entry x p = some ⟨d, u⟩
    | .inr (.inl (p, q)) => ∃ u, entry x p = some u ∧ entry x q = some u
    | .inr (.inr (.inl (p, s))) => entry x p = some (named s)
    | .inr (.inr (.inr (.inl (f, p, q)))) =>
      ∃ u v, entry x p = some u ∧ entry x q = some v ∧ restrictionGraph M f u v
    | .inr (.inr (.inr (.inr i))) => i < x.length

private theorem distinguish_named {κ : Cardinal.{0}} [Fact κ.IsRegular]
    {A : ObjectProperty (D ⥤ Type)} [A.IsClosedUnderIsomorphisms]
    (hLim : ∀ (J : Type) [SmallCategory J], A.IsClosedUnderLimitsOfShape J)
    (hDir : DirectedUnionClosed A κ) {M : D ⥤ Type} (hM : A M)
    (S : Set (Elements M)) (gen : ∀ G : Subfunctor M, A G.toFunctor → S ⊆ support G → G = ⊤)
    (a b : Elements M) (φ : List (Move κ M) → List (Move κ M))
    (childφ : ∀ x x', child x x' → child (φ x) (φ x'))
    (labelφ : ∀ x, atomicLabel (fun s : Option S => s.elim a Subtype.val) x =
      atomicLabel (fun s : Option S => s.elim b Subtype.val) (φ x)) : a = b := by
  classical
  let Rel (n : List (Move κ M)) (x y : Elements M) :=
    ∃ p, entry n p = some x ∧ entry (φ n) p = some y
  have paired (n : List (Move κ M)) (p : Position κ) (x : Elements M)
      (h : entry n p = some x) : ∃ y : M.obj x.1, entry (φ n) p = some ⟨x.1, y⟩ := by
    have hm : Sum.inl (p, x.1) ∈ atomicLabel (fun s : Option S => s.elim a Subtype.val) n :=
      ⟨x.2, h⟩
    rw [labelφ] at hm
    exact hm
  have functional {n x y z} (hy : Rel n x y) (hz : Rel n x z) : y = z := by
    obtain ⟨p, hp, hpy⟩ := hy
    obtain ⟨q, hq, hqz⟩ := hz
    have hm : Sum.inr (Sum.inl (p, q)) ∈
        atomicLabel (fun s : Option S => s.elim a Subtype.val) n := ⟨x, hp, hq⟩
    rw [labelφ] at hm
    obtain ⟨u, hu, hv⟩ := hm
    exact (Option.some.inj (hpy.symm.trans hu)).trans (Option.some.inj (hv.symm.trans hqz))
  have rel_cons (n : List (Move κ M)) (m : Move κ M) {x y} (h : Rel n x y) :
      Rel (m :: n) x y := by
    obtain ⟨m', hm'⟩ := childφ n (m :: n) ⟨m, rfl⟩
    obtain ⟨⟨i, p⟩, hp, hq⟩ := h
    refine ⟨(i + 1, p), hp, ?_⟩
    rw [hm']
    exact hq
  let J (F : SmallSets κ (Elements M)) (q : PartialTable (N := M) F) :=
    ∃ n, ∀ x : F.val, Rel n x.val ⟨x.val.1, q x⟩
  have cover (F : SmallSets κ (Elements M)) (n : List (Move κ M)) :
      ∃ (m : Move κ M) (q : PartialTable (N := M) F),
        ∀ x : F.val, Rel (m :: n) x.val ⟨x.val.1, q x⟩ := by
    obtain ⟨m, hm⟩ := move_covers F
    have h (x : F.val) : ∃ y : M.obj x.val.1, Rel (m :: n) x.val ⟨x.val.1, y⟩ := by
      obtain ⟨i, hi⟩ := hm x
      obtain ⟨y, hy⟩ := paired (m :: n) (0, i) x.val hi
      exact ⟨y, (0, i), hi, hy⟩
    choose q hq using h
    exact ⟨m, q, hq⟩
  have constants {n x y} (h : Rel n x y) (s : Option S) (hx : x = s.elim a Subtype.val) :
      y = s.elim b Subtype.val := by
    obtain ⟨p, hp, hq⟩ := h
    have hm : Sum.inr (Sum.inr (Sum.inl (p, s))) ∈
        atomicLabel (fun s : Option S => s.elim a Subtype.val) n := hp.trans (congrArg some hx)
    rw [labelφ] at hm
    exact Option.some.inj (hq.symm.trans hm)
  have restricts {F G} (h : F ≤ G) {q} (hq : J G q) : J F (restrictTable h q) := by
    obtain ⟨n, hn⟩ := hq
    exact ⟨n, fun x => hn ⟨x.val, h x.property⟩⟩
  have extendTable {F G} (h : F ≤ G) {q} (hq : J F q) :
      ∃ q', J G q' ∧ restrictTable h q' = q := by
    obtain ⟨n, hn⟩ := hq
    obtain ⟨m, q', hq'⟩ := cover G n
    refine ⟨q', ⟨m :: n, hq'⟩, ?_⟩
    funext x
    exact eq_of_heq (Sigma.mk.inj_iff.mp (functional (hq' ⟨x.val, h x.property⟩)
      (rel_cons n m (hn x)))).2
  have natural (F q) (hq : J F q) {d d'} (f : d ⟶ d') (x : M.obj d)
      (hx : (⟨d, x⟩ : Elements M) ∈ F.val) (hy : (⟨d', M.map f x⟩ : Elements M) ∈ F.val) :
      M.map f (q ⟨⟨d, x⟩, hx⟩) = q ⟨⟨d', M.map f x⟩, hy⟩ := by
    obtain ⟨n, hn⟩ := hq
    obtain ⟨p, hp, hp'⟩ := hn ⟨⟨d, x⟩, hx⟩
    obtain ⟨r, hr, hr'⟩ := hn ⟨⟨d', M.map f x⟩, hy⟩
    have hm : Sum.inr (Sum.inr (Sum.inr (Sum.inl (⟨d, d', f⟩, p, r)))) ∈
        atomicLabel (fun s : Option S => s.elim a Subtype.val) n :=
      ⟨_, _, hp, hr, x, rfl, rfl⟩
    rw [labelφ] at hm
    obtain ⟨u, v, hu, hv, w, hw₀, hw₁⟩ := hm
    have ew₀ := (Option.some.inj (hp'.symm.trans hu)).trans hw₀
    have ew₁ := (Option.some.inj (hr'.symm.trans hv)).trans hw₁
    have eq := eq_of_heq (Sigma.mk.inj_iff.mp ew₀).2
    exact (congrArg (fun w => M.map f w) eq).trans (eq_of_heq (Sigma.mk.inj_iff.mp ew₁).2).symm
  have fixed (F q) (hq : J F q) (s : S) (hs : s.val ∈ F.val) : q ⟨s.val, hs⟩ = s.val.2 := by
    obtain ⟨n, hn⟩ := hq
    exact eq_of_heq (Sigma.mk.inj_iff.mp (constants (hn ⟨s.val, hs⟩) (some s) rfl)).2
  have nonempty (F : SmallSets κ (Elements M)) : ∃ q, J F q := by
    obtain ⟨m, q, hq⟩ := cover F []
    exact ⟨q, [m], hq⟩
  obtain ⟨j, hj, _⟩ := extension_lemma hLim hDir hM hM S (fun s => s.val.2) gen
    J nonempty restricts extendTable natural fixed
  have hf (x : Elements M) : ∃ n y, Rel n x y ∧ elementsMap j x = y := by
    let F := smallSingleton κ x
    obtain ⟨q, hq⟩ := nonempty F
    obtain ⟨n, hn⟩ := hq
    let xf : F.val := ⟨x, Set.mem_singleton x⟩
    exact ⟨n, ⟨x.1, q xf⟩, hn xf, congrArg (Sigma.mk x.1) (hj F q ⟨n, hn⟩ xf)⟩
  have hid : j = 𝟙 M := hom_eq_on_generators hLim hM hM gen j (𝟙 M) fun s hs => by
    obtain ⟨n, y, h, e⟩ := hf s
    exact eq_of_heq (Sigma.mk.inj_iff.mp (e.trans (constants h (some ⟨s, hs⟩) rfl))).2
  obtain ⟨n, y, h, e⟩ := hf a
  exact ((show elementsMap j a = a by rw [hid]; cases a; rfl).symm.trans e).trans
    (constants h none rfl)

private theorem closure_bound {κ Θ : Cardinal.{0}} [Fact κ.IsRegular]
    (hΘ : LPAC.Defs.IsMeasurableCardinal Θ) (hsize : 2 ^ sizeBound κ D < Θ)
    {A : ObjectProperty (D ⥤ Type)} [A.IsClosedUnderIsomorphisms]
    (hLim : ∀ (J : Type) [SmallCategory J], A.IsClosedUnderLimitsOfShape J)
    (hDir : DirectedUnionClosed A κ) {B : D ⥤ Type} (hB : A B)
    (S : Set (Elements B)) (hS : #S < κ) : #(Elements (cl A B S).toFunctor) < Θ := by
  classical
  let G := cl A B S
  let M := G.toFunctor
  let liftS (s : S) : Elements M := ⟨s.val.1, ⟨s.val.2, subset_cl A B S s.property⟩⟩
  let T : Set (Elements M) := Set.range liftS
  have hT : #T < κ := mk_range_le.trans_lt hS
  have hM : A M := cl_mem hLim hB S
  have gen (H : Subfunctor M) (hH : A H.toFunctor) (h : T ⊆ support H) : H = ⊤ := by
    apply cl_generates S H hH
    intro s hs
    exact ⟨(liftS ⟨s, hs⟩).2, h ⟨⟨s, hs⟩, rfl⟩, rfl⟩
  by_contra! hlarge
  have hl : #Θ.ord.ToType ≤ #(Elements M) := (mk_ord_toType Θ).le.trans hlarge
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hl
  let lab (i : Θ.ord.ToType) :=
    atomicLabel (κ := κ) (fun s : Option T => s.elim (e i) Subtype.val)
  have hL := (atomic_bound (D := D) hT).trans_lt hsize
  obtain ⟨i, j, hij, φ, _, hchild, hlab⟩ := labeled_trees hΘ hL lab
  exact hij.ne (e.injective (distinguish_named hLim hDir hM T gen (e i) (e j) φ hchild hlab))

-- Step 5. A bounded factorization and a small set of presheaf codes.

private theorem bounded_factorization {κ Θ : Cardinal.{0}} [Fact κ.IsRegular]
    (hΘ : LPAC.Defs.IsMeasurableCardinal Θ) (hsize : 2 ^ sizeBound κ D < Θ)
    {A : ObjectProperty (D ⥤ Type)} [A.IsClosedUnderIsomorphisms]
    (hLim : ∀ (J : Type) [SmallCategory J], A.IsClosedUnderLimitsOfShape J)
    (hDir : DirectedUnionClosed A κ) {X B : D ⥤ Type} (hB : A B) (f : X ⟶ B) :
    ∃ M : D ⥤ Type, A M ∧ #(Elements M) ≤ #(SmallSets κ (Elements X)) * Θ ∧
      ∃ g : X ⟶ M, ∃ h : M ⟶ B, g ≫ h = f := by
  let I := SmallSets κ (Elements X)
  let fS (S : I) := elementsMap f '' S.val
  let G (S : I) := cl A B (fS S)
  let M := ⨆ S, G S
  have hG (S : I) : A (G S).toFunctor := cl_mem hLim hB (fS S)
  have hm : A M.toFunctor := iSup_mem hDir G
    (fun _ _ h => cl_mono A B (Set.image_mono h)) hG
  have bound (S : I) : #(support (G S)) < Θ := by
    rw [← mk_congr (supportEquiv (G S))]
    exact closure_bound hΘ hsize hLim hDir hB (fS S)
      (Cardinal.mk_image_le.trans_lt S.property)
  have hsup : support M = ⋃ S, support (G S) := by
    ext x
    change x.2 ∈ M.obj x.1 ↔ x ∈ ⋃ S, support (G S)
    rw [Subfunctor.iSup_obj, Set.mem_iUnion, Set.mem_iUnion]
    rfl
  have hcard : #(Elements M.toFunctor) ≤ #I * Θ := by
    rw [mk_congr (supportEquiv M), hsup]
    apply (mk_iUnion_le _).trans
    have hb : (⨆ S, #(support (G S))) ≤ Θ := ciSup_le' fun S => (bound S).le
    gcongr
  let R := Set.range (elementsMap f)
  have union_eq : M = cl A B R := by
    apply le_antisymm
    · exact iSup_le fun S => cl_mono A B (Set.image_subset_range _ _)
    · apply cl_le hm
      rintro _ ⟨x, rfl⟩
      let S := smallSingleton κ x
      exact le_iSup G S x.1 (subset_cl A B (fS S) ⟨x, Set.mem_singleton _, rfl⟩)
  have hf : Subfunctor.range f ≤ M := by
    rw [union_eq]
    rintro d _ ⟨x, rfl⟩
    exact subset_cl A B R ⟨⟨d, x⟩, rfl⟩
  exact ⟨M.toFunctor, hm, hcard, Subfunctor.lift f hf, M.ι, rfl⟩

private structure PresheafCode (D V : Type) [SmallCategory D] where
  obj : D → Set V
  map : ∀ {d d' : D}, (d ⟶ d') → obj d → obj d'
  map_id : ∀ d x, map (𝟙 d) x = x
  map_comp : ∀ {d d' d'' : D} (f : d ⟶ d') (g : d' ⟶ d'') (x : obj d),
    map (f ≫ g) x = map g (map f x)

private def PresheafCode.toFunctor {V : Type} (Q : PresheafCode D V) : D ⥤ Type where
  obj d := Q.obj d
  map f := ↾Q.map f
  map_id d := by ext x; exact congrArg Subtype.val (Q.map_id d x)
  map_comp f g := by ext x; exact congrArg Subtype.val (Q.map_comp f g x)

private theorem code_of_card_le {M : D ⥤ Type} {b : Cardinal.{0}} (h : #(Elements M) ≤ b) :
    ∃ Q : PresheafCode D b.out, Nonempty (M ≅ Q.toFunctor) := by
  obtain ⟨e⟩ := (Cardinal.le_def (Elements M) b.out).mp (h.trans_eq (mk_out b).symm)
  let emb (d : D) (x : M.obj d) := e ⟨d, x⟩
  let E (d : D) : M.obj d ≃ Set.range (emb d) :=
    Equiv.ofInjective _ fun x y h => eq_of_heq (Sigma.mk.inj_iff.mp (e.injective h)).2
  let Q : PresheafCode D b.out :=
    { obj := fun d => Set.range (emb d)
      map := fun {d d'} f x => E d' (M.map f ((E d).symm x))
      map_id := by intro d x; simp
      map_comp := by intro d d' d'' f g x; simp }
  refine ⟨Q, ⟨NatIso.ofComponents (fun d => (E d).toIso) ?_⟩⟩
  intro d d' f
  ext x
  change E d' (M.map f x) = E d' (M.map f ((E d).symm (E d x)))
  rw [Equiv.symm_apply_apply]

end Presheaves

theorem problem04_upper
    (hM : ∀ ρ : Cardinal.{0}, ∃ Θ : Cardinal.{0}, ρ < Θ ∧ LPAC.Defs.IsMeasurableCardinal Θ)
    (K : Type 1) [Category.{0, 1} K] [IsLocallyPresentable.{0} K]
    (C : ObjectProperty K) [C.IsClosedUnderIsomorphisms]
    (hLim : ∀ (J : Type 0) [SmallCategory J], C.IsClosedUnderLimitsOfShape J)
    (hDirUnion : ∀ (J : Type 0) [Preorder J] [Nonempty J] [IsDirected J (· ≤ ·)]
      (D : J ⥤ K),
      (∀ {i j : J} (h : i ≤ j), Mono (D.map (homOfLE h))) →
      (∀ j : J, C (D.obj j)) →
      ∀ (c : Cocone D), IsColimit c → C c.pt) :
    C.ι.IsRightAdjoint := by
  classical
  obtain ⟨κ, hκ, hK⟩ := IsLocallyPresentable.exists_cardinal K
  let P := isCardinalPresentable K κ
  let D := SmallModel.{0} P.FullSubcategory
  let E := equivSmallModel.{0} P.FullSubcategory
  let Dinc : D ⥤ K := E.inverse ⋙ P.ι
  have : Dinc.IsDense := (Functor.IsDense.comp_left_iff_of_isEquivalence P.ι E.inverse).mpr
    (inferInstanceAs ((isCardinalPresentable K κ).ι.IsDense))
  let N := Presheaf.restrictedYoneda Dinc
  have : N.Full := inferInstanceAs ((Presheaf.restrictedYoneda Dinc).Full)
  have : N.Faithful := inferInstanceAs ((Presheaf.restrictedYoneda Dinc).Faithful)
  have : (Presheaf.restrictedShrinkYoneda.{0} Dinc).IsRightAdjoint :=
    (Presheaf.restrictedShrinkYonedaAdjunction
      (shrinkYoneda.leftKanExtensionUnit Dinc)).isRightAdjoint
  have : N.IsRightAdjoint := Functor.isRightAdjoint_of_iso (Presheaf.restrictedYonedaIso Dinc).symm
  let : Reflective N :=
    { L := N.leftAdjoint
      adj := Adjunction.ofIsRightAdjoint N }
  have : HasLimitsOfSize.{0, 0} K := hasLimits_of_reflective N
  have : HasLimitsOfSize.{0, 0} C.FullSubcategory :=
    ⟨fun J _ => by
      have := hLim J
      infer_instance⟩
  have : PreservesLimitsOfSize.{0, 0} C.ι := by
    constructor
    intro J _
    have := hLim J
    infer_instance
  have preserves (J : Type) [SmallCategory J] [IsCardinalFiltered J κ] :
      PreservesColimitsOfShape J N := by
    apply preservesColimitsOfShape_of_evaluation
    intro d
    have : IsCardinalPresentable (Dinc.obj d.unop) κ := (E.inverse.obj d.unop).property
    exact preservesColimitsOfShape_of_isCardinalPresentable (Dinc.obj d.unop) κ J
  let W := C.ι ⋙ N
  let A := W.essImage
  have lim (J : Type) [SmallCategory J] : A.IsClosedUnderLimitsOfShape J := by
    constructor
    intro B hB
    obtain ⟨p⟩ := hB
    let F := Functor.essImage.liftFunctor p.diag W p.prop_diag_obj
    let e := Functor.essImage.liftFunctorCompIso p.diag W p.prop_diag_obj
    let c := W.mapCone (limit.cone F)
    let hc := (IsLimit.postcomposeHomEquiv e c).symm (isLimitOfPreserves W (limit.isLimit F))
    exact ⟨limit F, ⟨hc.conePointUniqueUpToIso p.isLimit⟩⟩
  have dir : DirectedUnionClosed A κ := by
    intro J _ _ F hm hF c hc
    have := isFiltered_of_isCardinalFiltered J κ
    have : Nonempty J := IsFiltered.nonempty
    have : IsDirectedOrder J := IsFiltered.isDirectedOrder J
    have := preserves J
    let G := Functor.essImage.liftFunctor F W hF
    let e := Functor.essImage.liftFunctorCompIso F W hF
    let H := G ⋙ C.ι
    have hmono {i j : J} (h : i ≤ j) : Mono (H.map (homOfLE h)) := by
      apply N.mono_of_mono_map
      have eq := e.hom.naturality (homOfLE h)
      have := hm (homOfLE h)
      change Mono (W.map (G.map (homOfLE h)))
      exact mono_of_mono_fac eq
    let B : C.FullSubcategory := ⟨colimit H,
      hDirUnion J H hmono (fun j => (G.obj j).property) _ (colimit.isColimit H)⟩
    let q := N.mapCocone (colimit.cocone H)
    let e' := Functor.associator G C.ι N ≪≫ e
    let hq := (IsColimit.precomposeHomEquiv e'.symm q).symm (isColimitOfPreserves N (colimit.isColimit H))
    exact ⟨B, ⟨hq.coconePointUniqueUpToIso hc⟩⟩
  obtain ⟨Θ, hsize, hΘ⟩ := hM (2 ^ sizeBound κ Dᵒᵖ)
  apply isRightAdjoint_of_preservesLimits_of_solutionSetCondition
  intro X
  -- Each bounded target has a code on subsets of b.out.
  let b := #(SmallSets κ (Elements (N.obj X))) * Θ
  let I := {Q : PresheafCode Dᵒᵖ b.out // A Q.toFunctor}
  let obj (p : I) : C.FullSubcategory := p.property.witness
  let iso (p : I) : W.obj (obj p) ≅ p.val.toFunctor := p.property.getIso
  let J := Σ p : I, N.obj X ⟶ p.val.toFunctor
  refine ⟨J, fun p => obj p.1, fun p => N.preimage (p.2 ≫ (iso p.1).inv), ?_⟩
  intro B f
  have hB : A (W.obj B) := ⟨B, ⟨Iso.refl _⟩⟩
  obtain ⟨M, hM, hb, g, h, he⟩ := bounded_factorization hΘ hsize lim dir hB (N.map f)
  obtain ⟨Q, ⟨e⟩⟩ := code_of_card_le hb
  let p : I := ⟨Q, A.prop_of_iso e hM⟩
  refine ⟨⟨p, g ≫ e.hom⟩, W.preimage ((iso p).hom ≫ e.inv ≫ h), ?_⟩
  apply N.map_injective
  rw [Functor.map_comp, Functor.map_preimage]
  change ((g ≫ e.hom) ≫ (iso p).inv) ≫ W.map (W.preimage _) = N.map f
  rw [Functor.map_preimage]
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc] using he

end LPAC.Problem04Upper
