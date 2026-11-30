import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic
import LPAC.Defs.Measurable

/-!
# Coordinate evaluation lemma (`Lemma I.2.1` in `latex/chapters/01.tex`)

Let `Ω : Type 0` be an infinite set (`ℵ₀ ≤ #Ω`), and let `M = Function.End Ω` act on `Ω`
by evaluation and on `I → Ω` by postcomposition (`(m • f) i = m (f i)`).
Then `M`-equivariant maps `EndHom Ω (I → Ω) Ω` are in natural bijection with
`(#Ω)⁺`-complete ultrafilters on `I`. In particular, if there is no measurable cardinal
strictly greater than `#Ω`, then every `M`-equivariant map `(I → Ω) → Ω` is evaluation at
a unique coordinate `i : I`.
-/

namespace LPAC.Shared

open Cardinal LPAC.Defs

/-- Left action of `Function.End Ω` on `Ω` by application. -/
instance endMulAction (Ω : Type 0) : MulAction (Function.End Ω) Ω where
  smul m x := m x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Left action of `Function.End Ω` on `I → Ω` by postcomposition. -/
instance endPiMulAction (Ω I : Type 0) : MulAction (Function.End Ω) (I → Ω) where
  smul m f i := m (f i)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Equivariant map between left `Function.End Ω`-sets. -/
@[ext]
structure EndHom (Ω L₁ L₂ : Type 0) [MulAction (Function.End Ω) L₁] [MulAction (Function.End Ω) L₂] where
  toFun : L₁ → L₂
  map_smul' : ∀ (m : Function.End Ω) (x : L₁), toFun (m • x) = m • toFun x

instance {Ω L₁ L₂ : Type 0} [MulAction (Function.End Ω) L₁] [MulAction (Function.End Ω) L₂] :
    CoeFun (EndHom Ω L₁ L₂) (fun _ ↦ L₁ → L₂) :=
  ⟨EndHom.toFun⟩

/-- Coordinate evaluation `f ↦ f i` as a `Function.End Ω`-equivariant map. -/
def coordEval {Ω I : Type 0} (i : I) : EndHom Ω (I → Ω) Ω where
  toFun f := f i
  map_smul' _ _ := rfl

/-- Step 1 of `Lemma I.2.1`: Every `End(Ω)`-equivariant map `h : (I → Ω) → Ω` takes values in
the range of its argument: `h f ∈ Set.range f`. -/
lemma mem_range_of_endHom {Ω I : Type 0} (hΩ : Nontrivial Ω)
    (h : EndHom Ω (I → Ω) Ω) (f : I → Ω) :
    h f ∈ Set.range f := by
  classical
  by_contra hrange
  obtain ⟨y, hy⟩ := @exists_ne Ω hΩ (h f)
  let m : Function.End Ω := fun x ↦ if x = h f then y else x
  have hm : m • f = f := by
    funext i
    have hi : f i ≠ h f := fun heq ↦ hrange ⟨i, heq⟩
    change m (f i) = f i
    simp [m, hi]
  have heq := h.map_smul' m f
  rw [hm] at heq
  change h f = m (h f) at heq
  exact hy (by simpa [m] using heq.symm)

private noncomputable def characteristic {I Ω : Type 0} (a₀ a₁ : Ω) (A : Set I)
    (i : I) : Ω := by
  classical
  exact if i ∈ A then a₁ else a₀

private theorem characteristic_preimage {I Ω : Type 0} {a₀ a₁ : Ω} (hne : a₀ ≠ a₁)
    (A : Set I) : characteristic a₀ a₁ A ⁻¹' {a₁} = A := by
  classical
  ext i
  by_cases hi : i ∈ A <;> simp [characteristic, hi, hne]

private theorem endHom_selects_preimage {I Ω : Type 0} {a₀ a₁ : Ω} (hne : a₀ ≠ a₁)
    (h : EndHom Ω (I → Ω) Ω) (f : I → Ω) (S : Set Ω) :
    h (characteristic a₀ a₁ (f ⁻¹' S)) = a₁ ↔ h f ∈ S := by
  have heq : h (characteristic a₀ a₁ (f ⁻¹' S)) = characteristic a₀ a₁ S (h f) :=
    h.map_smul' (characteristic a₀ a₁ S) f
  rw [heq]
  change h f ∈ characteristic a₀ a₁ S ⁻¹' {a₁} ↔ h f ∈ S
  rw [characteristic_preimage hne]

private noncomputable def endHomUltrafilter {I Ω : Type 0} (hΩ : Nontrivial Ω)
    (e : Bool × Bool ↪ Ω) {a₀ a₁ : Ω} (hne : a₀ ≠ a₁)
    (h : EndHom Ω (I → Ω) Ω) : Ultrafilter I := by
  classical
  let selected : Set I → Prop := fun A ↦ h (characteristic a₀ a₁ A) = a₁
  have hcompl (A : Set I) : selected Aᶜ ↔ ¬ selected A := by
    have heq : characteristic a₀ a₁ A ⁻¹' ({a₁} : Set Ω)ᶜ = Aᶜ := by
      rw [Set.preimage_compl, characteristic_preimage hne]
    rw [← heq]
    exact endHom_selects_preimage hne h _ _
  have hinter (A B : Set I) : selected (A ∩ B) ↔ selected A ∧ selected B := by
    -- Encode the two membership bits and recover them by the projections.
    let w (i : I) : Ω := e (decide (i ∈ A), decide (i ∈ B))
    let decode : Ω → Bool × Bool := Function.invFun e
    have hdecode (i : I) : decode (w i) = (decide (i ∈ A), decide (i ∈ B)) :=
      Function.leftInverse_invFun e.injective _
    let S : Set Ω := {x | (decode x).1 = true}
    let T : Set Ω := {x | (decode x).2 = true}
    have hS : w ⁻¹' S = A := by
      ext i
      change (decode (w i)).1 = true ↔ i ∈ A
      rw [hdecode]
      simp
    have hT : w ⁻¹' T = B := by
      ext i
      change (decode (w i)).2 = true ↔ i ∈ B
      rw [hdecode]
      simp
    have hST : w ⁻¹' (S ∩ T) = A ∩ B := by
      rw [Set.preimage_inter, hS, hT]
    rw [← hST, ← hS, ← hT]
    exact (endHom_selects_preimage hne h w (S ∩ T)).trans
      ((endHom_selects_preimage hne h w S).symm.and (endHom_selects_preimage hne h w T).symm)
  let F : Filter I :=
    { sets := {A | selected A}
      univ_sets := by
        obtain ⟨i, hi⟩ := mem_range_of_endHom hΩ h (characteristic a₀ a₁ Set.univ)
        change selected Set.univ
        exact hi.symm.trans (by simp [characteristic])
      sets_of_superset := fun {A B} hA hAB ↦
        ((hinter A B).mp ((Set.inter_eq_left.mpr hAB).symm ▸ hA)).2
      inter_sets := fun hA hB ↦ (hinter _ _).mpr ⟨hA, hB⟩ }
  exact Ultrafilter.ofComplNotMemIff F (fun A ↦ (not_congr (hcompl A)).trans not_not)

private theorem mem_endHomUltrafilter_iff {I Ω : Type 0} (hΩ : Nontrivial Ω)
    (e : Bool × Bool ↪ Ω) {a₀ a₁ : Ω} (hne : a₀ ≠ a₁) (h : EndHom Ω (I → Ω) Ω)
    (A : Set I) : A ∈ endHomUltrafilter hΩ e hne h ↔ h (characteristic a₀ a₁ A) = a₁ :=
  Iff.rfl

/-- A large cell in every partition with fewer than `κ` cells gives `κ`-completeness. -/
private theorem complete_of_largeFiber {I : Type 0} {κ : Cardinal.{0}}
    (hκ : ℵ₀ < κ) (U : Ultrafilter I)
    (hpart : ∀ (J : Type 0), #J < κ → ∀ p : I → J, ∃ j, p ⁻¹' {j} ∈ U) :
    IsCardinalComplete κ U := by
  classical
  intro J hJ A hA
  have hOption : #(Option J) < κ := by
    rw [mk_option]
    exact (add_le_max (#J) 1).trans_lt
      (max_lt_iff.mpr ⟨max_lt_iff.mpr ⟨hJ, one_lt_aleph0.trans hκ⟩, hκ⟩)
  -- Assign each point to the first member it misses, or to the intersection.
  let missed (i : I) : Set J := {j | i ∉ A j}
  let wf : WellFounded (@WellOrderingRel J) := WellOrderingRel.isWellOrder.wf
  let p (i : I) : Option J :=
    if hi : (missed i).Nonempty then some (wf.min (missed i) hi) else none
  obtain ⟨cell, hcell⟩ := hpart (Option J) hOption p
  cases cell with
  | none =>
    refine Filter.mem_of_superset (f := (U : Filter I)) hcell ?_
    intro i hi
    change p i = none at hi
    apply Set.mem_iInter.mpr
    intro j
    by_contra hmiss
    have hi' : (missed i).Nonempty := ⟨j, hmiss⟩
    simp [p, hi'] at hi
  | some j =>
    exfalso
    refine Ultrafilter.compl_notMem_iff.mpr (hA j) ?_
    refine Filter.mem_of_superset (f := (U : Filter I)) hcell ?_
    intro i hi
    change p i = some j at hi
    by_cases hi' : (missed i).Nonempty
    · have heq : wf.min (missed i) hi' = j := by simpa [p, hi'] using hi
      exact heq ▸ wf.min_mem (missed i) hi'
    · simp [p, hi'] at hi

/-- Completeness selects exactly one fiber of a map into a sufficiently small type. -/
private theorem existsUnique_largeFiber {I Ω : Type 0} {κ : Cardinal.{0}} {U : Ultrafilter I}
    (hU : IsCardinalComplete κ U) (f : I → Ω) (hΩ : #Ω < κ) :
    ∃! t : Ω, f ⁻¹' {t} ∈ U := by
  classical
  have hex : ∃ t : Ω, f ⁻¹' {t} ∈ U := by
    by_contra! hn
    have hmem := hU Ω hΩ (fun t ↦ (f ⁻¹' {t})ᶜ)
      (fun t ↦ Ultrafilter.compl_mem_iff_notMem.mpr (hn t))
    have hempty : (⋂ t : Ω, (f ⁻¹' {t})ᶜ) = ∅ := by
      ext i
      simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_preimage,
        Set.mem_singleton_iff, Set.mem_empty_iff_false]
      exact iff_false_intro (fun h ↦ h (f i) rfl)
    exact U.empty_notMem (hempty ▸ hmem)
  obtain ⟨t, ht⟩ := hex
  refine ⟨t, ht, fun s hs ↦ ?_⟩
  obtain ⟨i, hi⟩ := U.nonempty_of_mem (Filter.inter_mem (f := (U : Filter I)) hs ht)
  exact (show f i = s from hi.1).symm.trans (show f i = t from hi.2)

private noncomputable def endHomOfUltrafilter {I Ω : Type 0} {U : Ultrafilter I}
    (hU : IsCardinalComplete (Order.succ (#Ω)) U) : EndHom Ω (I → Ω) Ω := by
  let select (f : I → Ω) := (existsUnique_largeFiber hU f (Order.lt_succ _)).exists.choose
  have hselect (f : I → Ω) : f ⁻¹' {select f} ∈ U :=
    (existsUnique_largeFiber hU f (Order.lt_succ _)).exists.choose_spec
  refine ⟨select, fun m f ↦ ?_⟩
  refine (existsUnique_largeFiber hU (m • f) (Order.lt_succ _)).unique (hselect _) ?_
  refine Filter.mem_of_superset (f := (U : Filter I)) (hselect f) ?_
  intro i hi
  exact congrArg m (show f i = select f from hi)

private theorem endHomOfUltrafilter_fiber {I Ω : Type 0} {U : Ultrafilter I}
    (hU : IsCardinalComplete (Order.succ (#Ω)) U) (f : I → Ω) :
    f ⁻¹' {endHomOfUltrafilter hU f} ∈ U :=
  (existsUnique_largeFiber hU f (Order.lt_succ _)).exists.choose_spec

/-- Step 2 of `Lemma I.2.1`: Natural bijection between `End(Ω)`-equivariant maps `(I → Ω) → Ω`
and `(#Ω)⁺`-complete ultrafilters on `I`. -/
noncomputable def endPowHomEquivUltrafilter {Ω : Type 0} (hΩ : ℵ₀ ≤ Cardinal.mk Ω) (I : Type 0) :
    EndHom Ω (I → Ω) Ω ≃
      {U : Ultrafilter I // IsCardinalComplete (Order.succ (Cardinal.mk Ω)) U} := by
  classical
  letI : Infinite Ω := aleph0_le_mk_iff.mp hΩ
  let e : Bool × Bool ↪ Ω := Classical.choice (Cardinal.le_def _ _ |>.mp
    ((mk_lt_aleph0_iff.mpr (inferInstance : Finite (Bool × Bool))).le.trans hΩ))
  let a₀ := e (false, false)
  let a₁ := e (true, true)
  have hne : a₀ ≠ a₁ := fun heq ↦ by simpa using e.injective heq
  let U (h : EndHom Ω (I → Ω) Ω) := endHomUltrafilter (inferInstance : Nontrivial Ω) e hne h
  have hmem (h : EndHom Ω (I → Ω) Ω) (f : I → Ω) (S : Set Ω) :
      f ⁻¹' S ∈ U h ↔ h f ∈ S :=
    mem_endHomUltrafilter_iff _ e hne h _ |>.trans (endHom_selects_preimage hne h f S)
  have hcomplete (h : EndHom Ω (I → Ω) Ω) : IsCardinalComplete (Order.succ (#Ω)) (U h) := by
    apply complete_of_largeFiber (hΩ.trans_lt (Order.lt_succ _))
    intro J hJ p
    obtain ⟨b⟩ := (Cardinal.le_def J Ω).mp (Order.lt_succ_iff.mp hJ)
    obtain ⟨i, hi⟩ := mem_range_of_endHom (inferInstance : Nontrivial Ω) h (b ∘ p)
    refine ⟨p i, ?_⟩
    have heq : (b ∘ p) ⁻¹' {h (b ∘ p)} = p ⁻¹' {p i} := by
      ext j
      change b (p j) = h (b ∘ p) ↔ p j = p i
      rw [← hi]
      exact b.injective.eq_iff
    rw [← heq, hmem]
    rfl
  exact if hI : IsEmpty I then by
    letI : IsEmpty (EndHom Ω (I → Ω) Ω) := ⟨fun h ↦ by
      obtain ⟨i, -⟩ := mem_range_of_endHom (inferInstance : Nontrivial Ω) h (fun _ ↦ a₀)
      exact hI.false i⟩
    letI : IsEmpty {V : Ultrafilter I // IsCardinalComplete (Order.succ (#Ω)) V} :=
      ⟨fun V ↦ by
        have hUniv : Set.univ ∈ V.1 := Filter.univ_mem
        obtain ⟨i, -⟩ := V.1.nonempty_of_mem hUniv
        exact hI.false i⟩
    exact Equiv.equivOfIsEmpty _ _
  else by
    refine ⟨fun h ↦ ⟨U h, hcomplete h⟩, fun V ↦ endHomOfUltrafilter V.2, ?_, ?_⟩
    · intro h
      apply EndHom.ext
      funext f
      exact (existsUnique_largeFiber (hcomplete h) f (Order.lt_succ _)).unique
        (endHomOfUltrafilter_fiber (hcomplete h) f)
        ((hmem h f {h f}).mpr rfl)
    · intro V
      apply Subtype.ext
      apply Ultrafilter.ext
      intro A
      rw [← characteristic_preimage hne A, hmem]
      change endHomOfUltrafilter V.2 (characteristic a₀ a₁ A) = a₁ ↔
        characteristic a₀ a₁ A ⁻¹' {a₁} ∈ V.1
      constructor
      · intro heq
        simpa only [heq] using endHomOfUltrafilter_fiber V.2 (characteristic a₀ a₁ A)
      · intro hA
        exact (existsUnique_largeFiber V.2 (characteristic a₀ a₁ A) (Order.lt_succ _)).unique
          (endHomOfUltrafilter_fiber V.2 (characteristic a₀ a₁ A)) hA

private theorem exists_measurable_of_nonprincipal {I : Type 0} {ρ : Cardinal.{0}}
    (hρ : ℵ₀ ≤ ρ) (U : Ultrafilter I) (hU : IsCardinalComplete (Order.succ ρ) U)
    (hn : IsNonprincipal U) : ∃ ν : Cardinal.{0}, ρ < ν ∧ IsMeasurableCardinal ν := by
  classical
  let partitions : Set Cardinal.{0} :=
    {ν | ∃ (J : Type 0), #J = ν ∧ ∃ p : I → J, ∀ j, p ⁻¹' {j} ∉ U}
  have hpart : partitions.Nonempty := ⟨#I, I, rfl, id, hn⟩
  let ν := wellFounded_lt.min partitions hpart
  obtain ⟨J, hJ, p, hp⟩ := wellFounded_lt.min_mem partitions hpart
  have hsucc : Order.succ ρ ≤ ν := by
    by_contra! hlt
    have hJlt : #J < Order.succ ρ := hJ.symm ▸ hlt
    obtain ⟨j, hmem⟩ := (existsUnique_largeFiber hU p hJlt).exists
    exact hp j hmem
  have hρν : ρ < ν := Order.succ_le_iff.mp hsucc
  have hν : ℵ₀ < ν := hρ.trans_lt hρν
  have hcomplete : IsCardinalComplete ν U := by
    apply complete_of_largeFiber hν
    intro K hK q
    by_contra! hq
    exact (wellFounded_lt.not_lt_min partitions (show #K ∈ partitions from ⟨K, rfl, q, hq⟩)) hK
  obtain ⟨e⟩ := Cardinal.eq.mp (hJ.trans (mk_out ν).symm)
  let q : I → ν.out := e ∘ p
  refine ⟨ν, hρν, hν, U.map q, ?_, ?_⟩
  · intro K hK A hA
    apply Ultrafilter.mem_map.mpr
    rw [Set.preimage_iInter]
    exact hcomplete K hK (fun k ↦ q ⁻¹' A k) (fun k ↦ Ultrafilter.mem_map.mp (hA k))
  · intro a ha
    apply hp (e.symm a)
    have heq : q ⁻¹' {a} = p ⁻¹' {e.symm a} := by
      ext i
      exact e.eq_symm_apply.symm
    rw [← heq]
    exact Ultrafilter.mem_map.mp ha

/-- Step 3 of `Lemma I.2.1`: If there is no measurable cardinal strictly above `#Ω`, then
every `(#Ω)⁺`-complete ultrafilter on `I` is principal, and hence every `End(Ω)`-equivariant map
`(I → Ω) → Ω` is evaluation at a unique coordinate `i : I`. -/
theorem existsUnique_coordEval_of_no_measurable {Ω : Type 0} (hΩ : ℵ₀ ≤ Cardinal.mk Ω)
    (hNoMeas : ¬ ∃ κ : Cardinal.{0}, Cardinal.mk Ω < κ ∧ IsMeasurableCardinal κ)
    (I : Type 0) (h : EndHom Ω (I → Ω) Ω) :
    ∃! i : I, h = coordEval i := by
  classical
  let E := endPowHomEquivUltrafilter hΩ I
  have hprincipal : ∃ i : I, ({i} : Set I) ∈ (E h).1 := by
    by_contra! hn
    exact hNoMeas (exists_measurable_of_nonprincipal hΩ (E h).1 (E h).2 hn)
  obtain ⟨i, hi⟩ := hprincipal
  obtain ⟨j, -, hpure⟩ := Ultrafilter.eq_pure_of_finite_mem (Set.finite_singleton i) hi
  have hcoord : h = coordEval j := by
    apply EndHom.ext
    funext f
    have hI : ¬ IsEmpty I := fun hEmpty ↦ hEmpty.false j
    have hinv : endHomOfUltrafilter (E h).2 = h := calc
      _ = E.symm (E h) := by
        unfold E endPowHomEquivUltrafilter
        rw [dite_eq_right hI]
        rfl
      _ = h := E.symm_apply_apply h
    have hf := endHomOfUltrafilter_fiber (E h).2 f
    rw [hinv, hpure] at hf
    exact (Ultrafilter.mem_pure.mp hf : f j = h f).symm
  refine ⟨j, hcoord, fun k hk ↦ ?_⟩
  let : Infinite Ω := aleph0_le_mk_iff.mp hΩ
  obtain ⟨a₀, a₁, hne⟩ := exists_pair_ne Ω
  by_contra hkj
  have heq := congrArg (fun g : EndHom Ω (I → Ω) Ω ↦ g (characteristic a₀ a₁ {j}))
    (hk.symm.trans hcoord)
  change characteristic a₀ a₁ {j} k = characteristic a₀ a₁ {j} j at heq
  exact hne (by simpa [characteristic, hkj] using heq)

end LPAC.Shared
