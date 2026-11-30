module

public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.SetTheory.Cardinal.Finsupp
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

open CategoryTheory CategoryTheory.Limits Cardinal

namespace LPAC.Problem04Ab

/-!
Every full replete subcategory of abelian groups closed under small limits and countable
ascending unions is reflective. The proof first splits pure subgroups of bounded primary groups
and then uses the bounded and unbounded primes to construct small subgroups in the subcategory.
-/

private abbrev LimitClosed (A : ObjectProperty AddCommGrpCat.{0}) :=
  ∀ (J : Type) [SmallCategory J], A.IsClosedUnderLimitsOfShape J

private abbrev ChainClosed (A : ObjectProperty AddCommGrpCat.{0}) :=
  ∀ (D : ℕ ⥤ AddCommGrpCat.{0}),
    (∀ n, Mono (D.map (homOfLE (Nat.le_succ n)))) →
    (∀ n, A (D.obj n)) → ∀ (c : Cocone D), IsColimit c → A c.pt

private def times {M : Type*} [AddCommGroup M] (n : ℕ) : M →+ M where
  toFun x := n • x
  map_zero' := nsmul_zero _
  map_add' x y := nsmul_add x y n

private abbrev torsion {M : Type*} [AddCommGroup M] (n : ℕ) : AddSubgroup M :=
  (times n).ker

private theorem mem_torsion {M : Type*} [AddCommGroup M] (n : ℕ) (x : M) :
    x ∈ torsion n ↔ n • x = 0 := Iff.rfl

private theorem pow_smul_of_le {M : Type*} [AddCommGroup M] {p k l : ℕ}
    (h : k ≤ l) (x : M) : p ^ l • x = p ^ (l-k) • (p ^ k • x) := by
  rw [smul_smul, ← pow_add, Nat.sub_add_cancel h]

private theorem pow_smul_succ {M : Type*} [AddCommGroup M] (p k : ℕ) (x : M) :
    p ^ k • (p • x) = p ^ (k+1) • x := by rw [pow_succ, mul_smul]

/-! ### Closure under limits and countable unions -/

section Closure

variable {A : ObjectProperty AddCommGrpCat.{0}} [A.IsClosedUnderIsomorphisms]

private theorem prop_equiv {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (e : M ≃+ N) (h : A (AddCommGrpCat.of M)) : A (AddCommGrpCat.of N) :=
  A.prop_of_iso e.toAddCommGrpIso h

omit [A.IsClosedUnderIsomorphisms] in
private theorem prop_product (hLim : LimitClosed A) {I : Type} (G : I → AddCommGrpCat.{0})
    (hG : ∀ i, A (G i)) : A (AddCommGrpCat.of (∀ i, G i)) := by
  let := hLim (Discrete I)
  let c : Fan G := Fan.mk (AddCommGrpCat.of (∀ i, G i))
    (fun i ↦ AddCommGrpCat.ofHom (Pi.evalAddMonoidHom (fun i ↦ G i) i))
  refine A.prop_of_isLimit (c := c) (Fan.IsLimit.mk c
    (fun s ↦ AddCommGrpCat.ofHom (AddMonoidHom.pi fun i ↦ (s.π.app ⟨i⟩).hom))
    (fun _ _ ↦ rfl) ?_) (fun i ↦ hG i.as)
  intro s f hf
  apply AddCommGrpCat.ext
  intro x
  exact funext fun i ↦ ConcreteCategory.congr_hom (hf i) x

omit [A.IsClosedUnderIsomorphisms] in
private theorem prop_zero (hLim : LimitClosed A) {M : Type} [AddCommGroup M] [Subsingleton M] :
    A (AddCommGrpCat.of M) := by
  let := hLim (Discrete PEmpty)
  let c : Fan (fun _ : PEmpty.{1} ↦ AddCommGrpCat.of M) :=
    Fan.mk (AddCommGrpCat.of M) (fun i ↦ i.elim)
  exact A.prop_of_isLimit (c := c)
    (Fan.IsLimit.mk c (fun _ ↦ AddCommGrpCat.ofHom 0) (fun _ i ↦ i.elim)
      (fun _ _ _ ↦ AddCommGrpCat.ext fun x ↦ (show ∀ a b : M, a = b from Subsingleton.elim) _ _)) (fun i ↦ i.as.elim)

private theorem prop_kernel (hLim : LimitClosed A) {G M : AddCommGrpCat.{0}}
    (hG : A G) (hM : A M) (f : G →+ M) :
    A (AddCommGrpCat.of f.ker) := by
  let := hLim WalkingParallelPair
  exact A.prop_of_iso (AddCommGrpCat.kernelIsoKer (AddCommGrpCat.ofHom f))
    (A.prop_of_isLimit (limit.isLimit (parallelPair (AddCommGrpCat.ofHom f) 0))
      (fun j ↦ WalkingParallelPair.casesOn j hG hM))

private theorem prop_retract (hLim : LimitClosed A) {G M : AddCommGrpCat.{0}}
    (hG : A G) (i : M →+ G) (r : G →+ M) (hr : ∀ x, r (i x) = x) : A M := by
  let f := AddMonoidHom.id G - i.comp r
  have hi (x : M) : i x ∈ f.ker := by
    change i x - i (r (i x)) = 0
    rw [hr, sub_self]
  let e : M ≃+ f.ker :=
    { i.codRestrict f.ker hi with
      invFun := fun x ↦ r x
      left_inv := hr
      right_inv := fun x ↦ Subtype.ext (sub_eq_zero.mp x.property).symm }
  exact prop_equiv e.symm (prop_kernel hLim hG hG f)

omit [A.IsClosedUnderIsomorphisms] in
private theorem prop_comap (hLim : LimitClosed A) {G M : AddCommGrpCat.{0}}
    (hG : A G) (hM : A M) (H : AddSubgroup M) (hH : A (AddCommGrpCat.of H))
    (f : G →+ M) : A (AddCommGrpCat.of (H.comap f)) := by
  let c : PullbackCone (AddCommGrpCat.ofHom f) (AddCommGrpCat.ofHom H.subtype) :=
    PullbackCone.mk (AddCommGrpCat.ofHom (H.comap f).subtype)
      (AddCommGrpCat.ofHom ((f.comp (H.comap f).subtype).codRestrict H (fun x ↦ x.property))) (by ext x; rfl)
  let := hLim WalkingCospan
  refine A.prop_of_isLimit (c := c) (PullbackCone.IsLimit.mk c.condition (fun s ↦
    AddCommGrpCat.ofHom (s.fst.hom.codRestrict (H.comap f) (fun x ↦ ?_)))
    (fun _ ↦ rfl) (fun s ↦ ?_) (fun _ _ h _ ↦ ?_)) ?_
  · have he := ConcreteCategory.congr_hom s.condition x
    change f (s.fst x) ∈ H
    rw [show f (s.fst x) = (s.snd x : M) from he]
    exact (s.snd x).property
  · exact AddCommGrpCat.ext fun x ↦ Subtype.ext (ConcreteCategory.congr_hom s.condition x)
  · exact AddCommGrpCat.ext fun x ↦ Subtype.ext (ConcreteCategory.congr_hom h x)
  · rintro (_ | _ | _)
    exacts [hM, hG, hH]

omit [A.IsClosedUnderIsomorphisms] in
private theorem prop_union (hChain : ChainClosed A) {G : Type} [AddCommGroup G]
    (H : ℕ → AddSubgroup G) (hH : Monotone H) (hA : ∀ n, A (AddCommGrpCat.of (H n))) :
    A (AddCommGrpCat.of ↥(⨆ n, H n)) := by
  classical
  let D : ℕ ⥤ AddCommGrpCat.{0} :=
    { obj := fun n ↦ AddCommGrpCat.of (H n)
      map := fun f ↦ AddCommGrpCat.ofHom (AddSubgroup.inclusion (hH (leOfHom f)))
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  let i (n : ℕ) : H n →+ ↥(⨆ j, H j) := AddSubgroup.inclusion (le_iSup H n)
  let c : Cocone D :=
    { pt := AddCommGrpCat.of ↥(⨆ j, H j)
      ι := { app := fun n ↦ AddCommGrpCat.ofHom (i n), naturality := fun _ _ _ ↦ rfl } }
  have stage (x : ↥(⨆ j, H j)) : ∃ n, (x : G) ∈ H n :=
    (AddSubgroup.mem_iSup_of_directed hH.directed_le).mp x.property
  let index (x : ↥(⨆ j, H j)) := (stage x).choose
  let desc (s : Cocone D) (x : ↥(⨆ j, H j)) : s.pt :=
    s.ι.app (index x) ⟨x, (stage x).choose_spec⟩
  have desc_app (s : Cocone D) (x : ↥(⨆ j, H j)) (n : ℕ) (hx : (x : G) ∈ H n) :
      desc s x = s.ι.app n ⟨x, hx⟩ := by
    let k := max (index x) n
    have agree (j : ℕ) (hj : j ≤ k) (hxj : (x : G) ∈ H j) :
        s.ι.app j ⟨x, hxj⟩ = s.ι.app k ⟨x, hH hj hxj⟩ :=
      (ConcreteCategory.congr_hom (s.ι.naturality (homOfLE hj)) ⟨x, hxj⟩).symm
    exact (agree _ (le_max_left ..) _).trans (agree _ (le_max_right ..) _).symm
  refine hChain D (fun n ↦ ?_) hA c (IsColimit.mk (fun s ↦ AddCommGrpCat.ofHom
    { toFun := desc s
      map_zero' := by rw [desc_app s 0 0 (H 0).zero_mem]; exact map_zero (s.ι.app 0).hom
      map_add' := fun x y ↦ ?_ }) (fun s n ↦ ?_) (fun s f hf ↦ ?_))
  · apply (AddCommGrpCat.mono_iff_injective _).mpr
    intro x y he
    exact Subtype.ext (congrArg (fun z : H (n+1) ↦ (z : G)) he)
  · let k := max (index x) (index y)
    have hx : (x : G) ∈ H k := hH (le_max_left ..) (stage x).choose_spec
    have hy : (y : G) ∈ H k := hH (le_max_right ..) (stage y).choose_spec
    rw [desc_app s (x+y) k ((H k).add_mem hx hy), desc_app s x k hx, desc_app s y k hy]
    exact map_add (s.ι.app k).hom ⟨x, hx⟩ ⟨y, hy⟩
  · exact AddCommGrpCat.ext fun x ↦ desc_app s (i n x) n x.property
  · apply AddCommGrpCat.ext
    intro x
    obtain ⟨n, hn⟩ := stage x
    exact (ConcreteCategory.congr_hom (hf n) ⟨x, hn⟩).trans (desc_app s x n hn).symm

end Closure

/-! ### Splitting pure subgroups of bounded primary groups -/

private def PureAt {M : Type*} [AddCommGroup M] (p m : ℕ) (H : AddSubgroup M) : Prop :=
  ∀ k ≤ m, ∀ x ∈ H, ∀ y : M, p ^ k • y = x → ∃ h ∈ H, p ^ k • h = x

private theorem pure_complement {p : ℕ} (hp : p.Prime) (m : ℕ)
    {M : Type} [AddCommGroup M] (hM : ∀ x : M, p ^ m • x = 0)
    (H : AddSubgroup M) (hH : PureAt p m H) : ∃ K : AddSubgroup M, IsCompl H K := by
  induction m generalizing M with
  | zero =>
    refine ⟨⊥, disjoint_bot_right, ?_⟩
    rw [codisjoint_iff, sup_bot_eq]
    exact top_unique fun x _ ↦ (show x = 0 by simpa using hM x) ▸ H.zero_mem
  | succ m ih =>
    let f : M →+ M := times p
    let pM := f.range
    let pf : M →+ pM := f.rangeRestrict
    let pH := H.map pf
    have pM_bound (x : pM) : p ^ m • x = 0 := by
      obtain ⟨y, hy⟩ := x.property
      apply Subtype.ext
      change p ^ m • (x : M) = 0
      rw [← hy, show f y = p • y from rfl, pow_smul_succ]
      exact hM y
    have pH_pure : PureAt p m pH := by
      intro k hk x hx y hy
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨z, hz⟩ := y.property
      have he : p ^ (k+1) • z = p • u := by
        rw [← pow_smul_succ, show p • z = (y : M) from hz]
        exact congrArg Subtype.val hy
      obtain ⟨v, hv, hv'⟩ := hH (k+1) (Nat.succ_le_succ hk) (p • u) (H.nsmul_mem hu p) z he
      exact ⟨pf v, ⟨v, hv, rfl⟩, Subtype.ext ((pow_smul_succ p k v).trans hv')⟩
    obtain ⟨C, hC⟩ := ih pM_bound pH pH_pure
    let K' := C.map pM.subtype
    have K'_disj : Disjoint K' H := by
      rw [disjoint_iff_inf_le]
      intro x hx
      obtain ⟨c, hc, rfl⟩ := hx.1
      obtain ⟨z, hz⟩ := c.property
      obtain ⟨h, hh, he⟩ := hH 1 (by omega) c.val hx.2 z (by change p • z = _ at hz; simpa using hz)
      have hc' : c ∈ pH := ⟨h, hh, Subtype.ext (show p • h = c.val from by simpa using he)⟩
      exact congrArg Subtype.val (AddSubgroup.mem_bot.mp
        (hC.disjoint.le_bot ⟨hc', hc⟩))
    let L := K'.comap f
    have K'_le : K' ≤ L := fun x hx ↦ K'.nsmul_mem hx p
    let candidates : Set (AddSubgroup M) := {K | K' ≤ K ∧ K ≤ L ∧ Disjoint K H}
    have bound (s : Set (AddSubgroup M)) (hs : s ⊆ candidates)
        (hc : IsChain (· ≤ ·) s) (K : AddSubgroup M) (hK : K ∈ s) :
        ∃ u ∈ candidates, ∀ a ∈ s, a ≤ u := by
      have : Nonempty s := ⟨⟨K, hK⟩⟩
      have hd : Directed (· ≤ ·) (fun a : s ↦ a.val) := fun a b ↦ by
        rcases hc.total a.property b.property with hab | hba
        · exact ⟨b, hab, le_rfl⟩
        · exact ⟨a, le_rfl, hba⟩
      refine ⟨⨆ a : s, a.val, ⟨(hs hK).1.trans (le_iSup (fun a : s ↦ a.val) ⟨K, hK⟩),
        iSup_le fun a ↦ (hs a.property).2.1, ?_⟩, fun a ha ↦ le_iSup (fun a : s ↦ a.val) ⟨a, ha⟩⟩
      rw [disjoint_iff_inf_le]
      intro x hx
      obtain ⟨a, ha⟩ := (AddSubgroup.mem_iSup_of_directed hd).mp hx.1
      exact (hs a.property).2.2.le_bot ⟨ha, hx.2⟩
    obtain ⟨K, _, hK⟩ := zorn_le_nonempty₀ candidates bound K' ⟨le_rfl, K'_le, K'_disj⟩
    obtain ⟨hKK, hKL, hKH⟩ := hK.prop
    refine ⟨K, hKH.symm, ?_⟩
    rw [codisjoint_iff]
    apply top_unique
    intro x _
    have hpx : pf x ∈ pH ⊔ C := by rw [hC.sup_eq_top]; trivial
    obtain ⟨_, ⟨h, hh, rfl⟩, c, hc, he⟩ := AddSubgroup.mem_sup.mp hpx
    have hdiff : p • (x - h) = (c : M) := by
      rw [nsmul_sub, sub_eq_iff_eq_add']
      exact (congrArg Subtype.val he).symm
    let w := x - h
    have hwL : w ∈ L := by
      change p • w ∈ K'
      rw [hdiff]
      exact ⟨c, hc, rfl⟩
    suffices hw : w ∈ H ⊔ K by
      have hx : h + w = x := by simp [w, add_sub_cancel]
      exact hx ▸ (H ⊔ K).add_mem ((show H ≤ H ⊔ K from le_sup_left) hh) hw
    by_contra hw
    let K₁ := K ⊔ AddSubgroup.zmultiples w
    have hle : K ≤ K₁ := le_sup_left
    have hw₁ : w ∈ K₁ := (show AddSubgroup.zmultiples w ≤ K₁ from le_sup_right) (AddSubgroup.mem_zmultiples w)
    have hK₁L : K₁ ≤ L := sup_le hKL (AddSubgroup.zmultiples_le.mpr hwL)
    have hn : ¬ Disjoint K₁ H := by
      intro hd
      have heq := hK.eq_of_le (show K₁ ∈ candidates from ⟨hKK.trans hle, hK₁L, hd⟩) hle
      exact hw ((show K ≤ H ⊔ K from le_sup_right) (heq ▸ hw₁))
    obtain ⟨z, hz, hz0⟩ : ∃ z : M, z ∈ K₁ ⊓ H ∧ z ≠ 0 := by
      simpa only [disjoint_iff_inf_le, IsConcreteLE.le_iff, AddSubgroup.mem_bot, not_forall,
        exists_prop] using hn
    obtain ⟨k, hk, _, ⟨a, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.mp hz.1
    have hpw : (p : ℤ) • w ∈ K := by simpa only [natCast_zsmul] using hKK (show p • w ∈ K' from hwL)
    have hpa : ¬ (p : ℤ) ∣ a := by
      rintro ⟨b, rfl⟩
      change k + ((p : ℤ) * b) • w ∈ K₁ ⊓ H at hz
      change k + ((p : ℤ) * b) • w ≠ 0 at hz0
      rw [mul_comm (p : ℤ), mul_smul] at hz0 hz
      exact hz0 (AddSubgroup.mem_bot.mp (hKH.le_bot ⟨K.add_mem hk (K.zsmul_mem hpw _), hz.2⟩))
    obtain ⟨u, v, huv⟩ := (((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd).mpr hpa).symm
    have ha : a • w ∈ H ⊔ K := by
      have heq : a • w = (k + a • w) - k := by abel
      rw [heq]
      exact (H ⊔ K).sub_mem ((show H ≤ H ⊔ K from le_sup_left) hz.2) ((show K ≤ H ⊔ K from le_sup_right) hk)
    apply hw
    simpa only [← mul_smul, ← add_smul, huv, one_smul] using
      (H ⊔ K).add_mem ((H ⊔ K).zsmul_mem ha u) ((H ⊔ K).zsmul_mem ((show K ≤ H ⊔ K from le_sup_right) hpw) v)

private noncomputable def projectionOfCompl {M : Type} [AddCommGroup M]
    {H K : AddSubgroup M} (h : IsCompl H K) : M →+ H := by
  let f : H × K →+ M := H.subtype.coprod K.subtype
  have hf : Function.Bijective f := by
    constructor
    · apply (injective_iff_map_eq_zero f).mpr
      rintro ⟨x,y⟩ hxy
      change (x : M) + (y : M) = 0 at hxy
      have hx : (x : M) = -(y : M) := eq_neg_of_add_eq_zero_left hxy
      have hx0 := AddSubgroup.mem_bot.mp (h.disjoint.le_bot
        (show (x : M) ∈ H ⊓ K from ⟨x.property, hx ▸ K.neg_mem y.property⟩))
      exact Prod.ext (Subtype.ext hx0) (Subtype.ext (by simpa [hx0] using hxy))
    · intro x
      have hx : x ∈ H ⊔ K := by rw [h.sup_eq_top]; trivial
      obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp hx
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  exact (AddMonoidHom.fst H K).comp (AddEquiv.ofBijective f hf).symm.toAddMonoidHom

private theorem projectionOfCompl_apply {M : Type} [AddCommGroup M]
    {H K : AddSubgroup M} (h : IsCompl H K) (x : H) : projectionOfCompl h x = x := by
  unfold projectionOfCompl
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  have he : H.subtype.coprod K.subtype (x, 0) = (x : M) := by simp
  rw [← he]
  exact congrArg (AddMonoidHom.fst H K) (AddEquiv.symm_apply_apply
    (AddEquiv.ofBijective _ _) (x, 0))

/-! ### Divisible groups and rational lines -/

section Divisible

variable {A : ObjectProperty AddCommGrpCat.{0}} [A.IsClosedUnderIsomorphisms]

@[instance_reducible]
private noncomputable def divisibleOfNat {M : Type} [AddCommGroup M]
    (h : ∀ (n : ℕ), n ≠ 0 → Function.Surjective fun x : M ↦ n • x) : DivisibleBy M ℤ :=
  let : DivisibleBy M ℕ := divisibleByOfSMulRightSurj M ℕ (fun {n} ↦ h n)
  AddGroup.divisibleByIntOfDivisibleByNat M

private theorem prop_divisible_subgroup (hLim : LimitClosed A) {G : AddCommGrpCat.{0}}
    (hG : A G) (H : AddSubgroup G) [DivisibleBy H ℤ] : A (AddCommGrpCat.of H) := by
  let i := AddCommGrpCat.ofHom H.subtype
  have : Mono i := (AddCommGrpCat.mono_iff_injective _).mpr Subtype.coe_injective
  exact prop_retract hLim hG H.subtype (Injective.factorThru (𝟙 _) i).hom
    (fun x ↦ ConcreteCategory.congr_hom (Injective.comp_factorThru (𝟙 _) i) x)

/-- Construct a rational line using compatible roots at the factorial denominators. -/
private theorem rat_mem_of_infinite_order (hLim : LimitClosed A) {G : AddCommGrpCat.{0}}
    (hG : A G) [DivisibleBy G ℤ] (x : G) (hx : addOrderOf x = 0) :
    A (AddCommGrpCat.of ℚ) := by
  let : DivisibleBy G ℕ := AddGroup.divisibleByNatOfDivisibleByInt G
  let root : ℕ → G := Nat.rec x (fun n y ↦ DivisibleBy.div y (n+1 : ℕ))
  have hroot (n : ℕ) : (n+1) • root (n+1) = root n :=
    DivisibleBy.div_cancel (root n) (Nat.succ_ne_zero n)
  let coeff (q : ℚ) (n : ℕ) : ℤ := q.num * ((n.factorial / q.den : ℕ) : ℤ)
  have coeff_cast (q : ℚ) (n : ℕ) (hn : q.den ≤ n) :
      (coeff q n : ℚ) = q * n.factorial := by
    have hd := Nat.div_mul_cancel (Nat.dvd_factorial q.den_pos hn)
    have hd' : ((n.factorial / q.den : ℕ) : ℚ) * (q.den : ℚ) = (n.factorial : ℚ) := by
      exact_mod_cast hd
    change ((q.num * ((n.factorial / q.den : ℕ) : ℤ) : ℤ) : ℚ) = _
    simp only [Int.cast_mul, Int.cast_natCast]
    rw [← Rat.mul_den_eq_num q, mul_assoc, mul_comm (q.den : ℚ), hd']
  let eval (q : ℚ) := coeff q q.den • root q.den
  have eval_at (q : ℚ) (n : ℕ) (hn : q.den ≤ n) : eval q = coeff q n • root n := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have he : coeff q (n+1) = coeff q n * ((n+1 : ℕ) : ℤ) := by
        have he' : (coeff q (n+1) : ℚ) = (coeff q n : ℚ) * ((n+1 : ℕ) : ℚ) := by
          rw [coeff_cast q _ (Nat.le_succ_of_le hn), coeff_cast q _ hn, Nat.factorial_succ]
          push_cast
          ring
        exact_mod_cast he'
      calc
        eval q = coeff q n • root n := ih
        _ = coeff q n • ((n+1) • root (n+1)) := congrArg (coeff q n • ·) (hroot n).symm
        _ = coeff q n • (((n+1 : ℕ) : ℤ) • root (n+1)) := by
          rw [natCast_zsmul]
        _ = (coeff q n * ((n+1 : ℕ) : ℤ)) • root (n+1) :=
          (mul_smul (coeff q n) ((n+1 : ℕ) : ℤ) (root (n+1))).symm
        _ = coeff q (n+1) • root (n+1) :=
          congrArg (fun z : ℤ ↦ z • root (n+1)) he.symm
  let f : ℚ →+ G :=
    { toFun := eval
      map_zero' := by
        have he : coeff 0 (0 : ℚ).den = 0 := by
          exact_mod_cast (coeff_cast 0 (0 : ℚ).den le_rfl).trans (zero_mul _)
        change eval 0 = 0
        rw [eval_at 0 _ le_rfl, he, zero_smul]
      map_add' := fun q r ↦ by
        let n := max (q+r).den (max q.den r.den)
        have hn : (q+r).den ≤ n := le_max_left _ _
        have hq : q.den ≤ n := (le_max_left _ _).trans (le_max_right _ _)
        have hr : r.den ≤ n := (le_max_right _ _).trans (le_max_right _ _)
        have he : coeff (q+r) n = coeff q n + coeff r n := by
          have he' : (coeff (q+r) n : ℚ) = (coeff q n : ℚ) + (coeff r n : ℚ) := by
            rw [coeff_cast _ _ hn, coeff_cast _ _ hq, coeff_cast _ _ hr, add_mul]
          exact_mod_cast he'
        change eval (q+r) = eval q + eval r
        rw [eval_at _ _ hn, eval_at q _ hq, eval_at r _ hr, he, add_smul] }
  have hf₁ : f 1 = x := by
    have he : coeff 1 1 = 1 := by
      have he' : (coeff 1 1 : ℚ) = 1 := by
        rw [coeff_cast 1 1 (by simp)]
        simp
      exact_mod_cast he'
    change eval 1 = x
    rw [eval_at 1 1 (by simp), he, one_smul]
    change root 1 = root 0
    simpa using hroot 0
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro q hq
    have eq : (q.den : ℤ) • q = (q.num : ℚ) := by
      rw [natCast_zsmul, nsmul_eq_mul, mul_comm, Rat.mul_den_eq_num]
    have hz : q.num • x = 0 := by
      rw [← hf₁, ← map_zsmul f, zsmul_eq_mul, mul_one, ← eq, map_zsmul, hq, smul_zero]
    have hn := (addOrderOf_dvd_iff_zsmul_eq_zero).mpr hz
    rw [hx, Nat.cast_zero, zero_dvd_iff] at hn
    exact Rat.num_eq_zero.mp hn
  let e := AddMonoidHom.ofInjective hf
  let : DivisibleBy f.range ℤ := Function.Surjective.divisibleBy e e.surjective (fun q n ↦ map_zsmul e n q)
  exact prop_equiv e.symm (prop_divisible_subgroup hLim hG f.range)

private theorem rat_mem_of_torsionFree (hLim : LimitClosed A) (hChain : ChainClosed A)
    {G : AddCommGrpCat.{0}} (hG : A G)
    (hfree : ∀ n : ℕ, n ≠ 0 → ∀ x : G, n • x = 0 → x = 0) (x : G) (hx : x ≠ 0) :
    A (AddCommGrpCat.of ℚ) := by
  let f (n : ℕ) : G ⟶ G := AddCommGrpCat.ofHom (times (n+1))
  let D := Functor.ofSequence f
  have hmaps (n m : ℕ) (h : n ≤ m) : Function.Injective (D.map (homOfLE h)) := by
    induction m, h using Nat.le_induction with
    | base => rw [show homOfLE (le_refl n) = 𝟙 n from Subsingleton.elim _ _, D.map_id]
              exact fun _ _ h ↦ h
    | succ m h ih =>
      rw [show homOfLE (h.trans (Nat.le_succ m)) =
        homOfLE h ≫ homOfLE (Nat.le_succ m) from Subsingleton.elim _ _, D.map_comp,
        Functor.ofSequence_map_homOfLE_succ]
      exact ((injective_iff_map_eq_zero (times (m+1))).mpr
        (hfree (m+1) (Nat.succ_ne_zero m))).comp ih
  let c := AddCommGrpCat.FilteredColimits.colimitCocone D
  let hc := AddCommGrpCat.FilteredColimits.colimitCoconeIsColimit D
  have hAc : A c.pt := hChain D (fun n ↦ (AddCommGrpCat.mono_iff_injective _).mpr
    (hmaps n (n+1) (Nat.le_succ n))) (fun _ ↦ hG) c hc
  let ht := isColimitOfPreserves (forget AddCommGrpCat.{0}) hc
  have hi (n : ℕ) : Function.Injective (c.ι.app n) := by
    intro a b hab
    obtain ⟨m, g, hg⟩ := (Types.FilteredColimit.isColimit_eq_iff' ht a b).mp hab
    exact hmaps n m (leOfHom g) hg
  let ι (n : ℕ) : G →+ c.pt := (c.ι.app n).hom
  have div : ∀ (m : ℕ), m ≠ 0 → Function.Surjective fun y : c.pt ↦ m • y := by
    intro m hm y
    obtain ⟨n, z, hz⟩ := Types.jointly_surjective_of_isColimit ht y
    change ι n z = y at hz
    let N := m * (n+1) - 1
    have hN : n ≤ N := by
      have := Nat.le_mul_of_pos_left (n+1) (Nat.pos_of_ne_zero hm)
      dsimp [N]
      omega
    have hNs : N + 1 = m * (n+1) :=
      Nat.sub_add_cancel (Nat.mul_pos (Nat.pos_of_ne_zero hm) (by omega))
    let z' : G := D.map (homOfLE hN) z
    refine ⟨ι (N+1) ((n+1) • z'), ?_⟩
    have he := ConcreteCategory.congr_hom
      (c.ι.naturality (homOfLE hN ≫ homOfLE (Nat.le_succ N))) z
    have hs : ι (N+1) ((N+1) • z') = ι n z := by
      rw [Functor.map_comp, Functor.ofSequence_map_homOfLE_succ] at he
      exact he
    change m • ι (N+1) ((n+1) • z') = y
    rw [← hz, ← map_nsmul, smul_smul, ← hNs]
    exact hs
  let : DivisibleBy c.pt ℤ := divisibleOfNat div
  have hfree' (n : ℕ) (hn : n ≠ 0) (y : c.pt) (hy : n • y = 0) : y = 0 := by
    obtain ⟨j, w, hw⟩ := Types.jointly_surjective_of_isColimit ht y
    change G at w
    change ι j w = y at hw
    have he : ι j (n • w) = ι j 0 := by
      rw [map_nsmul, hw, hy, map_zero]
    rw [← hw, hfree n hn w (hi j he), map_zero]
  have hx₀ : ι 0 x ≠ 0 := fun he ↦ hx (hi 0 (he.trans (map_zero (ι 0)).symm))
  have hx' : addOrderOf (ι 0 x) = 0 := by
    by_contra hn
    exact hx₀ (hfree' _ hn _ (addOrderOf_nsmul_eq_zero _))
  exact rat_mem_of_infinite_order hLim hAc _ hx'

end Divisible

/-! ### The partition of the primes -/

private def BoundedPrime (A : ObjectProperty AddCommGrpCat.{0}) (p : ℕ) : Prop :=
  p.Prime ∧ ∃ m : ℕ, ∀ (G : AddCommGrpCat.{0}), A G → ∀ x : G,
    (∃ k : ℕ, p ^ k • x = 0) → p ^ m • x = 0

private def UnboundedPrime (A : ObjectProperty AddCommGrpCat.{0}) (p : ℕ) : Prop :=
  p.Prime ∧ ¬ BoundedPrime A p

private theorem order_of_pow {M : Type*} [AddCommGroup M] {p n : ℕ} (hp : p.Prime)
    {x : M} (hn : p ^ n • x = 0) (hprev : ∀ k < n, p ^ k • x ≠ 0) :
    addOrderOf x = p ^ n := by
  obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow hp).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hn)
  have hkn : k = n := by
    by_contra hne
    apply hprev k (lt_of_le_of_ne hk hne)
    rw [← he, addOrderOf_nsmul_eq_zero]
  simpa [hkn] using he

private theorem element_of_exact_order {A : ObjectProperty AddCommGrpCat.{0}} {p : ℕ}
    (hp : UnboundedPrime A p) (n : ℕ) :
    ∃ (G : AddCommGrpCat.{0}), A G ∧ ∃ x : G, addOrderOf x = p ^ n := by
  classical
  have hn : ¬ ∀ (G : AddCommGrpCat.{0}), A G → ∀ x : G,
      (∃ k : ℕ, p ^ k • x = 0) → p ^ n • x = 0 := fun h ↦ hp.2 ⟨hp.1, n, h⟩
  push Not at hn
  obtain ⟨G, hG, x, hfin, hnx⟩ := hn
  let k := Nat.find hfin
  have hk : p ^ k • x = 0 := Nat.find_spec hfin
  have hnk : n ≤ k := by
    by_contra h
    exact hnx (by rw [pow_smul_of_le (show k ≤ n by omega), hk, smul_zero])
  refine ⟨G, hG, p ^ (k-n) • x, order_of_pow hp.1 ?_ ?_⟩
  · rw [smul_smul, ← pow_add, Nat.add_sub_of_le hnk]
    exact hk
  · intro l hl
    rw [smul_smul, ← pow_add]
    exact Nat.find_min hfin (by omega)

private noncomputable def cyclicEquiv {M : Type} [AddCommGroup M] {x : M} {n : ℕ}
    (hx : addOrderOf x = n) : ZMod n ≃+ AddSubgroup.zmultiples x :=
  zmodAddEquivOfGenerator (g := ⟨x, AddSubgroup.mem_zmultiples x⟩)
    (fun y ↦ by obtain ⟨a, ha⟩ := y.property; exact ⟨a, Subtype.ext ha⟩)
    ((Nat.card_zmultiples x).trans hx)

private theorem cyclic_pure {M : Type} [AddCommGroup M] {p n : ℕ} (hp : p.Prime)
    (hM : ∀ y : M, p ^ n • y = 0) {x : M} (hx : addOrderOf x = p ^ n) :
    PureAt p n (AddSubgroup.zmultiples x) := by
  intro k hk z hz y hy
  obtain ⟨a, rfl⟩ := hz
  change p ^ k • y = a • x at hy
  have e : ((p : ℤ) ^ (n-k) * a) • x = 0 := by
    rw [mul_smul, ← Nat.cast_pow, natCast_zsmul, ← hy, ← pow_smul_of_le hk, hM]
  have hd' : (p : ℤ)^n ∣ (p : ℤ)^(n-k) * a := by simpa [hx] using
    (addOrderOf_dvd_iff_zsmul_eq_zero.mpr e)
  have hkn : (p : ℤ)^n = (p : ℤ)^(n-k) * (p : ℤ)^k := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  rw [hkn] at hd'
  obtain ⟨b, hb⟩ := (mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))).mp hd'
  refine ⟨b • x, ⟨b, rfl⟩, ?_⟩
  rw [← natCast_zsmul, Nat.cast_pow, ← mul_smul, ← hb]

private theorem zmod_mem_of_unbounded {A : ObjectProperty AddCommGrpCat.{0}}
    [A.IsClosedUnderIsomorphisms] (hLim : LimitClosed A) {p : ℕ}
    (hp : UnboundedPrime A p) (n : ℕ) : A (AddCommGrpCat.of (ZMod (p ^ n))) := by
  obtain ⟨G, hG, x, hx⟩ := element_of_exact_order hp n
  let T : AddSubgroup G := torsion (p ^ n)
  let g : T := ⟨x, (mem_torsion _ _).mpr (hx ▸ addOrderOf_nsmul_eq_zero x)⟩
  have hT : A (AddCommGrpCat.of T) := prop_kernel hLim hG hG (times (p ^ n))
  have bound (y : T) : p ^ n • y = 0 := Subtype.ext y.property
  have hg : addOrderOf g = p ^ n := by
    rw [← hx]
    exact (addOrderOf_injective T.subtype Subtype.coe_injective g).symm
  obtain ⟨K, hK⟩ := pure_complement hp.1 n bound _ (cyclic_pure hp.1 bound hg)
  exact prop_equiv (cyclicEquiv hg).symm
    (prop_retract hLim hT (AddSubgroup.zmultiples g).subtype (projectionOfCompl hK)
      (projectionOfCompl_apply hK))

private abbrev RatModInt := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

private abbrev ratQuot : ℚ →+ RatModInt := QuotientAddGroup.mk' _

private def Prufer (p : ℕ) : AddSubgroup RatModInt where
  carrier := {x | ∃ k : ℕ, p ^ k • x = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨max k l, ?_⟩
    rw [nsmul_add, pow_smul_of_le (le_max_left k l) x, pow_smul_of_le (le_max_right k l) y,
      hk, hl, smul_zero, smul_zero, add_zero]
  neg_mem' := by rintro x ⟨k, hk⟩; exact ⟨k, by rwa [smul_neg, neg_eq_zero]⟩

private theorem quotient_mk_eq_zero {M : Type} [AddCommGroup M] (N : AddSubgroup M) (x : M) :
    QuotientAddGroup.mk' N x = 0 ↔ x ∈ N :=
  QuotientAddGroup.eq_zero_iff x

private theorem ratQuot_eq_zero (x : ℚ) : ratQuot x = 0 ↔ ∃ a : ℤ, (a : ℚ) = x := by
  rw [quotient_mk_eq_zero]
  simp [AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul]

private noncomputable def ratTorsionGen (d : ℕ) : RatModInt := ratQuot (1 / (d : ℚ))

private theorem nsmul_ratTorsionGen {d : ℕ} (hd : d ≠ 0) (a : ℕ) :
    a • ratTorsionGen d = 0 ↔ d ∣ a := by
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  rw [ratTorsionGen, ← map_nsmul, ratQuot_eq_zero]
  simp only [nsmul_eq_mul, mul_one_div]
  constructor
  · rintro ⟨b, hb⟩
    have he : (b : ℚ) * (d : ℚ) = (a : ℚ) := eq_div_iff hd' |>.mp hb
    have he' : b * (d : ℤ) = (a : ℤ) := by exact_mod_cast he
    exact Int.natCast_dvd_natCast.mp ⟨b, by rw [mul_comm, he']⟩
  · rintro ⟨b, rfl⟩
    exact ⟨b, by push_cast; field_simp⟩

private theorem order_ratTorsionGen {d : ℕ} (hd : d ≠ 0) :
    addOrderOf (ratTorsionGen d) = d :=
  Nat.dvd_antisymm
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ((nsmul_ratTorsionGen hd d).mpr dvd_rfl))
    ((nsmul_ratTorsionGen hd _).mp (addOrderOf_nsmul_eq_zero _))

private theorem ratTorsion_eq_cyclic {d : ℕ} (hd : d ≠ 0) :
    (torsion d : AddSubgroup RatModInt) = AddSubgroup.zmultiples (ratTorsionGen d) := by
  ext x
  constructor
  · intro hx
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    change d • ratQuot q = 0 at hx
    rw [← map_nsmul, ratQuot_eq_zero] at hx
    obtain ⟨a, ha⟩ := hx
    refine ⟨a, ?_⟩
    change a • ratQuot (1 / (d : ℚ)) = ratQuot q
    rw [← map_zsmul]
    congr 1
    rw [zsmul_eq_mul, mul_one_div, ha, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (by exact_mod_cast hd : (d : ℚ) ≠ 0)
  · rintro ⟨a, rfl⟩
    change d • (a • ratTorsionGen d) = 0
    rw [← natCast_zsmul, smul_comm, natCast_zsmul, (nsmul_ratTorsionGen hd _).mpr dvd_rfl, smul_zero]

private noncomputable def pruferGen {p : ℕ} (hp : p.Prime) (n : ℕ) : Prufer p :=
  ⟨ratTorsionGen (p ^ n), ⟨n, (nsmul_ratTorsionGen (pow_ne_zero _ hp.ne_zero) _).mpr dvd_rfl⟩⟩

private theorem order_pruferGen {p : ℕ} (hp : p.Prime) (n : ℕ) :
    addOrderOf (pruferGen hp n) = p ^ n := by
  rw [← order_ratTorsionGen (pow_ne_zero n hp.ne_zero)]
  exact (addOrderOf_injective (Prufer p).subtype Subtype.coe_injective _).symm

private noncomputable instance pruferDivisible {p : ℕ} [hp : Fact p.Prime] :
    DivisibleBy (Prufer p) ℤ := by
  apply divisibleOfNat
  have hp' := hp.out
  have rootP (x : Prufer p) : ∃ y : Prufer p, p • y = x := by
    obtain ⟨n, hn⟩ := x.property
    have hx : (x : RatModInt) ∈ AddSubgroup.zmultiples (ratTorsionGen (p ^ n)) :=
      ratTorsion_eq_cyclic (pow_ne_zero _ hp'.ne_zero) ▸ (show x.val ∈ torsion (p ^ n) from hn)
    obtain ⟨a, ha⟩ := hx
    refine ⟨a • pruferGen hp' (n+1), Subtype.ext ?_⟩
    change p • (a • ratTorsionGen (p ^ (n+1))) = x.val
    rw [← natCast_zsmul, smul_comm, natCast_zsmul, ← ha]
    congr 1
    rw [ratTorsionGen, ← map_nsmul, ratTorsionGen]
    congr 1
    push_cast [pow_succ]
    rw [nsmul_eq_mul]
    field_simp [show (p : ℚ) ≠ 0 by exact_mod_cast hp'.ne_zero]
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm x
    by_cases hpm : p ∣ m
    · obtain ⟨k, rfl⟩ := hpm
      have hk : k ≠ 0 := by rintro rfl; simp at hm
      have hlt : k < p * k := by nlinarith [hp'.two_le, Nat.pos_of_ne_zero hk]
      obtain ⟨y, hy⟩ := rootP x
      obtain ⟨z, hz⟩ := ih k hlt hk y
      change k • z = y at hz
      exact ⟨z, by change (p * k) • z = x; rw [mul_smul, hz, hy]⟩
    · obtain ⟨n, hn⟩ := x.property
      obtain ⟨a, b, hab⟩ := ((hp'.coprime_iff_not_dvd.mpr hpm).pow_left n).symm.isCoprime
      refine ⟨a • x, ?_⟩
      have hh : ((p : ℤ)^n) • x = 0 := by
        rw [← Nat.cast_pow, natCast_zsmul]
        exact Subtype.ext hn
      change m • (a • x) = x
      rw [← natCast_zsmul, ← mul_smul, mul_comm (m : ℤ) a]
      have he := congrArg (fun z : ℤ ↦ z • x) hab
      change (a * (m : ℤ) + b * ((p ^ n : ℕ) : ℤ)) • x = (1 : ℤ) • x at he
      rwa [Nat.cast_pow, add_smul, mul_smul b, hh, smul_zero, add_zero, one_smul] at he

private theorem prufer_mem_of_unbounded {A : ObjectProperty AddCommGrpCat.{0}}
    [A.IsClosedUnderIsomorphisms] (hLim : LimitClosed A) (hChain : ChainClosed A)
    {p : ℕ} (hp : UnboundedPrime A p) : A (AddCommGrpCat.of (Prufer p)) := by
  let H (n : ℕ) : AddSubgroup RatModInt := torsion (p ^ n)
  have hmono : Monotone H := fun n m h x hx ↦ (mem_torsion _ _).mpr
    (by rw [pow_smul_of_le h, (mem_torsion _ _).mp hx, smul_zero])
  have hlevels (n) : A (AddCommGrpCat.of (H n)) := by
    dsimp only [H]
    exact prop_equiv ((cyclicEquiv (order_ratTorsionGen (pow_ne_zero n hp.1.ne_zero))).trans
      (AddEquiv.addSubgroupCongr (ratTorsion_eq_cyclic (pow_ne_zero n hp.1.ne_zero)).symm))
      (zmod_mem_of_unbounded hLim hp n)
  have heq : (⨆ n, H n) = Prufer p := by
    ext x
    exact AddSubgroup.mem_iSup_of_directed hmono.directed_le
  exact prop_equiv (AddEquiv.addSubgroupCongr heq) (prop_union hChain H hmono hlevels)

private theorem rat_mem_of_unbounded {A : ObjectProperty AddCommGrpCat.{0}}
    [A.IsClosedUnderIsomorphisms] (hLim : LimitClosed A) (hChain : ChainClosed A)
    {p : ℕ} (hp : UnboundedPrime A p) : A (AddCommGrpCat.of ℚ) := by
  let : Fact p.Prime := ⟨hp.1⟩
  let x (n : ℕ) := pruferGen hp.1 n
  apply rat_mem_of_infinite_order hLim (prop_product hLim
    (fun _ : ℕ ↦ AddCommGrpCat.of (Prufer p)) (fun _ ↦ prufer_mem_of_unbounded hLim hChain hp)) x
  by_contra hn
  let d := addOrderOf x
  have hd : d ≠ 0 := hn
  have hz := congrFun (addOrderOf_nsmul_eq_zero x) (d+1)
  have hdiv := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (show d • x (d+1) = 0 from hz)
  rw [order_pruferGen] at hdiv
  have hlt : d < p ^ (d+1) := by
    calc
      d < 2 ^ (d+1) := (Nat.lt_succ_self d).trans (Nat.lt_two_pow_self (n := d+1))
      _ ≤ p ^ (d+1) := Nat.pow_le_pow_left hp.1.two_le _
  exact (not_le_of_gt hlt) (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hdiv)

/-! ### Separating the bounded primary subgroups -/

private noncomputable def exponent {A : ObjectProperty AddCommGrpCat.{0}}
    (p : {p : ℕ // BoundedPrime A p}) : ℕ := p.property.2.choose

private noncomputable abbrev primary {A : ObjectProperty AddCommGrpCat.{0}}
    (G : AddCommGrpCat.{0}) (p : {p : ℕ // BoundedPrime A p}) : AddSubgroup G :=
  torsion (p.val ^ exponent p)

private theorem primary_mem {A : ObjectProperty AddCommGrpCat.{0}}
    {G : AddCommGrpCat.{0}} (hG : A G) (p : {p : ℕ // BoundedPrime A p})
    {x : G} (hx : ∃ k : ℕ, p.val ^ k • x = 0) : x ∈ primary G p :=
  p.property.2.choose_spec G hG x hx

private theorem retraction_primary {A : ObjectProperty AddCommGrpCat.{0}}
    {G : AddCommGrpCat.{0}} (hG : A G) (p : {p : ℕ // BoundedPrime A p}) :
    ∃ r : G →+ primary G p, (∀ x : primary G p, r x = x) ∧
      (∀ x : G, r (p.val ^ exponent p • x) = 0) := by
  let m := exponent p
  let T := primary G p
  let N := (times (p.val ^ m) : G →+ G).range
  let q := QuotientAddGroup.mk' N
  let H := T.map q
  have hq : ∀ z : G ⧸ N, p.val ^ m • z = 0 := by
    intro z
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective N z
    rw [← map_nsmul]
    exact (quotient_mk_eq_zero _ _).mpr ⟨y, rfl⟩
  let i : T →+ H := (q.comp T.subtype).codRestrict H (fun x ↦ ⟨x, x.property, rfl⟩)
  have hi : Function.Bijective i := by
    constructor
    · apply (injective_iff_map_eq_zero i).mpr
      intro x hx
      have he : q x = 0 := congrArg Subtype.val hx
      obtain ⟨y, hy⟩ := (quotient_mk_eq_zero _ _).mp he
      change p.val ^ m • y = (x : G) at hy
      have hyT : y ∈ T := primary_mem hG p ⟨m+m, by
        rw [pow_add, mul_smul, hy]
        exact x.property⟩
      exact Subtype.ext (hy.symm.trans hyT)
    · rintro ⟨x, y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
  have hPure : PureAt p.val m H := by
    intro k hk x hx y hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective N y
    have hdiff : q (a - p.val ^ k • b) = 0 := by rw [map_sub, map_nsmul, hy, sub_self]
    obtain ⟨z, hz⟩ := (quotient_mk_eq_zero _ _).mp hdiff
    change p.val ^ m • z = a - p.val ^ k • b at hz
    let w := b + p.val ^ (m-k) • z
    have hw : p.val ^ k • w = a := by
      dsimp only [w]
      rw [nsmul_add, smul_smul, ← pow_add, Nat.add_sub_of_le hk, hz]
      abel
    have hwT : w ∈ T := primary_mem hG p ⟨m+k, by rw [pow_add, mul_smul, hw]; exact ha⟩
    exact ⟨q w, ⟨w, hwT, rfl⟩, by rw [← map_nsmul, hw]⟩
  obtain ⟨K, hK⟩ := pure_complement p.property.1 m hq H hPure
  let e := AddEquiv.ofBijective i hi
  let r := e.symm.toAddMonoidHom.comp ((projectionOfCompl hK).comp q)
  refine ⟨r, fun x ↦ ?_, fun x ↦ ?_⟩
  · change e.symm (projectionOfCompl hK (q x)) = x
    rw [show q x = (e x : G ⧸ N) from rfl, projectionOfCompl_apply, e.symm_apply_apply]
  · have hx : q (p.val ^ m • x) = 0 := (quotient_mk_eq_zero _ _).mpr ⟨x, rfl⟩
    change e.symm (projectionOfCompl hK (q (p.val ^ m • x))) = 0
    rw [hx, map_zero, map_zero]

private def BNumber (A : ObjectProperty AddCommGrpCat.{0}) (n : ℕ) : Prop :=
  n ≠ 0 ∧ ∀ p, p.Prime → p ∣ n → BoundedPrime A p

private theorem bNumber_mul {A : ObjectProperty AddCommGrpCat.{0}} {m n : ℕ}
    (hm : BNumber A m) (hn : BNumber A n) : BNumber A (m*n) :=
  ⟨Nat.mul_ne_zero hm.1 hn.1, fun p hp h ↦
    (hp.dvd_mul.mp h).elim (hm.2 p hp) (hn.2 p hp)⟩

private def boundedTorsion (A : ObjectProperty AddCommGrpCat.{0}) (G : AddCommGrpCat.{0}) :
    AddSubgroup G where
  carrier := {x | ∃ n, BNumber A n ∧ n • x = 0}
  zero_mem' := ⟨1, ⟨one_ne_zero, fun p hp hd ↦ (hp.not_dvd_one hd).elim⟩, smul_zero _⟩
  add_mem' := by
    rintro x y ⟨m, hm, hx⟩ ⟨n, hn, hy⟩
    refine ⟨m*n, bNumber_mul hm hn, ?_⟩
    rw [nsmul_add, mul_smul m n y, hy, smul_zero, add_zero, mul_comm m n, mul_smul, hx, smul_zero]
  neg_mem' := by rintro x ⟨n, hn, hx⟩; exact ⟨n, hn, by rw [smul_neg, hx, neg_zero]⟩

private theorem no_bounded_prime_torsion {A : ObjectProperty AddCommGrpCat.{0}}
    (G : AddCommGrpCat.{0}) {p : ℕ} (hp : BoundedPrime A p)
    (x : G ⧸ boundedTorsion A G) (hx : p • x = 0) : x = 0 := by
  let q := QuotientAddGroup.mk' (boundedTorsion A G)
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (boundedTorsion A G) x
  have hy : q (p • y) = 0 := (map_nsmul q p y).trans hx
  obtain ⟨n, hn, he⟩ := (quotient_mk_eq_zero _ _).mp hy
  exact (quotient_mk_eq_zero _ _).mpr
    ⟨n*p, bNumber_mul hn ⟨hp.1.ne_zero, fun _ h hd ↦ ((Nat.dvd_prime hp.1).mp hd).elim (fun he ↦ (h.ne_one he).elim) (fun he ↦ he ▸ hp)⟩,
      by rwa [mul_smul]⟩

/-- An element of order divisible by a prime has a nonzero multiple of order that prime. -/
private theorem prime_multiple {M : Type*} [AddCommGroup M] {x : M} {p : ℕ}
    (hp : p.Prime) (hd : addOrderOf x ≠ 0) (hpd : p ∣ addOrderOf x) :
    ∃ a : ℕ, a • x ≠ 0 ∧ p • (a • x) = 0 := by
  obtain ⟨a, ha⟩ := hpd
  have ha0 : 0 < a := by
    by_contra! hz
    exact hd (by simpa [Nat.eq_zero_of_le_zero hz] using ha)
  refine ⟨a, ?_, by rw [smul_smul, ← ha, addOrderOf_nsmul_eq_zero]⟩
  intro hx
  have hle := Nat.le_of_dvd ha0 (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx)
  rw [ha] at hle
  nlinarith [hp.two_le]

private theorem eq_zero_of_no_prime_torsion {M : Type*} [AddCommGroup M]
    (h : ∀ p : ℕ, p.Prime → ∀ x : M, p • x = 0 → x = 0)
    (n : ℕ) (hn : n ≠ 0) (x : M) (hx : n • x = 0) : x = 0 := by
  have hd : addOrderOf x ≠ 0 := fun he ↦ hn <| by
    simpa [he] using (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx)
  by_contra hx'
  have hd₁ : addOrderOf x ≠ 1 := fun he ↦ hx' (by
    have hz := addOrderOf_nsmul_eq_zero x
    rwa [he, one_nsmul] at hz)
  obtain ⟨p, hp, hpd⟩ := Nat.ne_one_iff_exists_prime_dvd.mp hd₁
  obtain ⟨a, ha, hz⟩ := prime_multiple hp hd hpd
  exact ha (h p hp _ hz)

private theorem coprime_annihilators {M : Type} [AddCommGroup M] {m n : ℕ}
    (h : m.Coprime n) (y : M) (hm : m • y = 0) (hn : n • y = 0) : y = 0 := by
  obtain ⟨u, v, huv⟩ := h.isCoprime
  have he := congrArg (fun z : ℤ ↦ z • y) huv
  change (u * (m : ℤ) + v * (n : ℤ)) • y = (1 : ℤ) • y at he
  rw [add_smul, mul_smul, mul_smul v, natCast_zsmul, natCast_zsmul,
    hm, hn, smul_zero, smul_zero, add_zero, one_smul] at he
  exact he.symm

private theorem retraction_kills_coprime {A : ObjectProperty AddCommGrpCat.{0}}
    {G : AddCommGrpCat.{0}} {p : {p : ℕ // BoundedPrime A p}} (r : G →+ primary G p)
    {n : ℕ} (hn : p.val.Coprime n) {x : G} (hx : n • x = 0) : r x = 0 := by
  refine coprime_annihilators (hn.pow_left (exponent p)) (r x) (Subtype.ext (r x).property) ?_
  rw [← map_nsmul, hx, map_zero]

/-- Split off one prime-power component by Bézout and repeat on the coprime factor. -/
private theorem bounded_components_separate {A : ObjectProperty AddCommGrpCat.{0}}
    {G : AddCommGrpCat.{0}} (hG : A G)
    (r : ∀ p : {p : ℕ // BoundedPrime A p}, G →+ primary G p)
    (hr : ∀ p (x : primary G p), r p x = x)
    {x : G} (hx : x ∈ boundedTorsion A G) (hz : ∀ p, r p x = 0) : x = 0 := by
  obtain ⟨n, hn, hx⟩ := hx
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases h₁ : n = 1
    · rwa [h₁, one_nsmul] at hx
    obtain ⟨p, hp, hpd⟩ := Nat.ne_one_iff_exists_prime_dvd.mp h₁
    let b : {p : ℕ // BoundedPrime A p} := ⟨p, hn.2 p hp hpd⟩
    let s := p ^ n.factorization p
    let t := n / s
    have hst : s * t = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have ht : 0 < t := Nat.ordCompl_pos p hn.1
    have hs : 1 < s := Nat.one_lt_pow (Nat.ne_of_gt (hp.factorization_pos_of_dvd hn.1 hpd)) hp.one_lt
    have hps : p.Coprime t := Nat.coprime_ordCompl hp hn.1
    have htn : t < n := by rw [← hst]; nlinarith
    have hBt : BNumber A t := ⟨ht.ne', fun q hq hqt ↦ hn.2 q hq
      (hqt.trans (Nat.ordCompl_dvd n p))⟩
    obtain ⟨u, v, huv⟩ := (hps.pow_left (n.factorization p)).isCoprime
    let y := u • (s • x)
    let z := v • (t • x)
    have he : y + z = x := by
      have h := congrArg (fun k : ℤ ↦ k • x) huv
      change (u * (s : ℤ) + v * (t : ℤ)) • x = (1 : ℤ) • x at h
      rwa [add_smul, mul_smul, mul_smul v, natCast_zsmul, natCast_zsmul, one_smul] at h
    have hy : t • y = 0 := by
      dsimp only [y]
      rw [← natCast_zsmul, smul_comm, natCast_zsmul, smul_smul, mul_comm t s, hst, hx, smul_zero]
    have hzs : s • z = 0 := by
      dsimp only [z]
      rw [← natCast_zsmul, smul_comm, natCast_zsmul, smul_smul, hst, hx, smul_zero]
    let z' : primary G b := ⟨z, primary_mem hG b ⟨n.factorization p, hzs⟩⟩
    have hz₀ : z = 0 := by
      have hy₀ : r b y = 0 := retraction_kills_coprime (r b) hps hy
      have hz' := hz b
      rw [← he, map_add, hy₀, zero_add] at hz'
      exact congrArg (fun w : primary G b ↦ (w : G)) ((hr b z').symm.trans hz')
    have hy₀ : y = 0 := by
      apply ih t htn
      · intro q
        have h := hz q
        rwa [← he, hz₀, add_zero] at h
      · exact hBt
      · exact hy
    rw [hy₀, hz₀, add_zero] at he
    exact he.symm

/-- A homomorphism on a cyclic subgroup can send its generator to any element killed
by its order. Injectivity of the target extends the map to the ambient group. -/
private theorem separates_by_divisible {Q D : AddCommGrpCat.{0}} [DivisibleBy D ℤ]
    (x : Q) (y : D) (hy : y ≠ 0) (h : addOrderOf x • y = 0) :
    ∃ f : Q →+ D, f x ≠ 0 := by
  let X := AddSubgroup.zmultiples x
  let a := zmultiplesHom Q x
  let b := zmultiplesHom D y
  have hker : a.ker ≤ b.ker := by
    intro z hz
    change z • x = 0 at hz
    change z • y = 0
    obtain ⟨c, rfl⟩ := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hz
    rw [mul_comm, mul_smul, natCast_zsmul, h, smul_zero]
  have he : a.range = X := by
    ext z
    exact Iff.rfl
  let e : ℤ ⧸ a.ker ≃+ X := (QuotientAddGroup.quotientKerEquivRange a).trans
    (AddEquiv.addSubgroupCongr he)
  let g := (QuotientAddGroup.lift a.ker b hker).comp e.symm.toAddMonoidHom
  let i := AddCommGrpCat.ofHom X.subtype
  have : Mono i := (AddCommGrpCat.mono_iff_injective _).mpr Subtype.coe_injective
  let : Injective D := AddCommGrpCat.injective_of_divisible D
  let f := Injective.factorThru (AddCommGrpCat.ofHom g) i
  let x' : X := ⟨x, AddSubgroup.mem_zmultiples x⟩
  have hi : e (QuotientAddGroup.mk' a.ker 1) = x' := by
    apply Subtype.ext
    change (1 : ℤ) • x = x
    exact one_zsmul x
  have hf : f x = y := by
    calc
      f x = g x' := ConcreteCategory.congr_hom
        (Injective.comp_factorThru (AddCommGrpCat.ofHom g) i) x'
      _ = y := by
        rw [← hi]
        change QuotientAddGroup.lift a.ker b hker
          (e.symm (e (QuotientAddGroup.mk' a.ker 1))) = y
        rw [e.symm_apply_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.lift_mk']
        exact one_zsmul y
  exact ⟨f.hom, hf ▸ hy⟩

private theorem quotient_separators {A : ObjectProperty AddCommGrpCat.{0}}
    [A.IsClosedUnderIsomorphisms] (hLim : LimitClosed A) (hChain : ChainClosed A)
    (hRat : A (AddCommGrpCat.of ℚ)) (G : AddCommGrpCat.{0}) :
    ∃ (E : AddCommGrpCat.{0}), A E ∧ Nonempty (DivisibleBy E ℤ) ∧
      ∃ q : (G ⧸ boundedTorsion A G) →+ E, Function.Injective q := by
  classical
  let Q := AddCommGrpCat.of (G ⧸ boundedTorsion A G)
  have separate (x : Q) (hx : x ≠ 0) : ∃ D : AddCommGrpCat.{0}, A D ∧
      Nonempty (DivisibleBy D ℤ) ∧ ∃ f : Q →+ D, f x ≠ 0 := by
    by_cases hd : addOrderOf x = 0
    · refine ⟨AddCommGrpCat.of ℚ, hRat, ⟨inferInstanceAs (DivisibleBy ℚ ℤ)⟩, ?_⟩
      exact separates_by_divisible (D := AddCommGrpCat.of ℚ) x (1 : ℚ) one_ne_zero
        (by rw [hd, zero_nsmul])
    · have hd₁ : addOrderOf x ≠ 1 := fun he ↦ hx (by
        have hz := addOrderOf_nsmul_eq_zero x
        rwa [he, one_nsmul] at hz)
      obtain ⟨p, hp, hpd⟩ := Nat.ne_one_iff_exists_prime_dvd.mp hd₁
      have hU : UnboundedPrime A p := ⟨hp, fun hB ↦ by
        obtain ⟨a, ha, he⟩ := prime_multiple hp hd hpd
        exact ha (no_bounded_prime_torsion G hB _ he)⟩
      let : Fact p.Prime := ⟨hp⟩
      let n := (addOrderOf x).factorization p
      let y := pruferGen hp n
      have hy : addOrderOf y = p ^ n := order_pruferGen hp n
      have hn : 0 < n := hp.factorization_pos_of_dvd hd hpd
      refine ⟨AddCommGrpCat.of (Prufer p), prufer_mem_of_unbounded hLim hChain hU,
        ⟨pruferDivisible⟩, ?_⟩
      apply separates_by_divisible (D := AddCommGrpCat.of (Prufer p)) x y
      · intro he
        have h₁ : p ^ n = 1 := hy.symm.trans (by simp [he])
        exact (Nat.one_lt_pow (by omega) hp.one_lt).ne' h₁
      · apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
        rw [hy]
        exact (hp.pow_dvd_iff_le_factorization hd).mpr le_rfl
  choose D hD d f hf using fun x : {x : Q // x ≠ 0} ↦ separate x.val x.property
  let divs (x : {x : Q // x ≠ 0}) : DivisibleBy (D x) ℤ := (d x).some
  refine ⟨AddCommGrpCat.of (∀ x, D x), prop_product hLim D hD, ⟨show DivisibleBy (∀ x, D x) ℤ from inferInstance⟩,
    AddMonoidHom.pi f, ?_⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra hn
  exact hf ⟨x, hn⟩ (congrFun hx ⟨x, hn⟩)

private theorem prop_binary {A : ObjectProperty AddCommGrpCat.{0}} (hLim : LimitClosed A)
    {G M : AddCommGrpCat.{0}} (hG : A G) (hM : A M) : A (AddCommGrpCat.of (G × M)) := by
  let := hLim (Discrete WalkingPair)
  let f : AddCommGrpCat.of (G × M) ⟶ G := AddCommGrpCat.ofHom (AddMonoidHom.fst G M)
  let g : AddCommGrpCat.of (G × M) ⟶ M := AddCommGrpCat.ofHom (AddMonoidHom.snd G M)
  exact A.prop_of_isLimit_binaryFan (BinaryFan.IsLimit.mk (BinaryFan.mk f g)
    (fun a b ↦ AddCommGrpCat.ofHom (a.hom.prod b.hom))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ h₁ h₂ ↦ AddCommGrpCat.ext fun x ↦
      Prod.ext (ConcreteCategory.congr_hom h₁ x) (ConcreteCategory.congr_hom h₂ x))) hG hM

private theorem embedding_into_product {A : ObjectProperty AddCommGrpCat.{0}}
    [A.IsClosedUnderIsomorphisms] (hLim : LimitClosed A) (hChain : ChainClosed A)
    {G : AddCommGrpCat.{0}} (hG : A G)
    (r : ∀ p : {p : ℕ // BoundedPrime A p}, G →+ primary G p)
    (hr : ∀ p (x : primary G p), r p x = x) :
    ∃ E : AddCommGrpCat.{0}, A E ∧ Nonempty (DivisibleBy E ℤ) ∧
      ∃ q : G →+ E, Function.Injective (q.prod (AddMonoidHom.pi r)) := by
  classical
  by_cases hRat : A (AddCommGrpCat.of ℚ)
  · obtain ⟨E, hE, hDiv, q, hq⟩ := quotient_separators hLim hChain hRat G
    refine ⟨E, hE, hDiv, q.comp (QuotientAddGroup.mk' _), ?_⟩
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have h₁ : q (QuotientAddGroup.mk' (boundedTorsion A G) x) = q 0 :=
      (congrArg Prod.fst hx).trans (map_zero q).symm
    have h₂ (p : {p : ℕ // BoundedPrime A p}) : r p x = 0 :=
      congrFun (congrArg Prod.snd hx) p
    exact bounded_components_separate hG r hr
      (quotient_mk_eq_zero _ _ |>.mp (hq h₁)) h₂
  · let f := AddMonoidHom.pi r
    have hK := prop_kernel hLim hG
      (prop_product hLim (fun p ↦ AddCommGrpCat.of (primary G p))
        (fun p ↦ prop_kernel hLim hG hG (times (p.val ^ exponent p)))) f
    have no_torsion (p : ℕ) (hp : p.Prime) (x : f.ker) (hx : p • x = 0) : x = 0 := by
      have hB : BoundedPrime A p := by
        by_contra hn
        exact hRat (rat_mem_of_unbounded hLim hChain ⟨hp, hn⟩)
      let b : {p : ℕ // BoundedPrime A p} := ⟨p, hB⟩
      let y : primary G b := ⟨x.val, primary_mem hG b ⟨1, by
        rw [pow_one]; exact congrArg (fun z : f.ker ↦ (z : G)) hx⟩⟩
      have hrx : r b x.val = 0 := congrFun (show f x.val = 0 from x.property) b
      exact Subtype.ext (congrArg (fun z : primary G b ↦ (z : G)) ((hr b y).symm.trans hrx))
    have f_inj : Function.Injective f := by
      apply (injective_iff_map_eq_zero f).mpr
      intro x hx
      by_contra hn
      exact hRat (rat_mem_of_torsionFree hLim hChain hK
        (eq_zero_of_no_prime_torsion no_torsion) ⟨x, hx⟩ (fun he ↦ hn (congrArg Subtype.val he)))
    refine ⟨AddCommGrpCat.of PUnit, prop_zero hLim, ⟨divisibleOfNat
      (fun _ _ x ↦ ⟨0, Subsingleton.elim _ x⟩)⟩, 0, ?_⟩
    exact fun _ _ he ↦ f_inj (congrArg Prod.snd he)

/-! ### Small subgroups containing a prescribed set -/

private theorem mk_closure_le {M : Type} [AddCommGroup M] (S : Set M)
    {μ : Cardinal.{0}} (hμ : ℵ₀ ≤ μ) (hS : #S ≤ μ) :
    #(AddSubgroup.closure S : AddSubgroup M) ≤ μ := by
  let f (v : S →₀ ℤ) : M := v.sum (fun x n ↦ n • x.val)
  have hj : (AddSubgroup.closure S : Set M) ⊆ Set.range f := by
    intro x hx
    have hS' : Set.range ((↑) : S → M) = S := Subtype.range_coe
    obtain ⟨a, ha⟩ := AddSubgroup.exists_finsupp_of_mem_closure_range
      ((↑) : S → M) x (hS'.symm ▸ hx)
    exact ⟨a, ha.symm⟩
  refine (Cardinal.mk_le_mk_of_subset hj).trans (Cardinal.mk_range_le.trans ?_)
  by_cases hs : Nonempty S
  · rw [Cardinal.mk_finsupp_of_infinite', Cardinal.mk_int]
    exact max_le hS hμ
  · have : IsEmpty S := not_nonempty_iff.mp hs
    exact (Cardinal.le_one_iff_subsingleton.mpr (inferInstanceAs (Subsingleton (S →₀ ℤ)))).trans (Cardinal.one_le_aleph0.trans hμ)

private theorem mk_mul_le {a b μ : Cardinal.{0}} (ha : a ≤ μ) (hb : b ≤ μ) (hμ : ℵ₀ ≤ μ) :
    a*b ≤ μ := (mul_le_mul' ha hb).trans_eq (Cardinal.mul_eq_self hμ)

/-- Close a set under chosen roots for the multipliers in a countable family. -/
private theorem small_root_closed {M : Type} [AddCommGroup M]
    (S : Set M) {μ : Cardinal.{0}} (hμ : ℵ₀ ≤ μ) (hS : #S ≤ μ) (d : ℕ → ℕ) :
    ∃ H : AddSubgroup M, S ⊆ H ∧ #H ≤ μ ∧
      ∀ k (x : M), x ∈ H → (∃ y : M, d k • y = x) → ∃ y ∈ H, d k • y = x := by
  classical
  let root (k : ℕ) (x : M) : M := if h : ∃ y : M, d k • y = x then h.choose else 0
  let roots (K : AddSubgroup M) : Set M := Set.range (fun z : ℕ × K ↦ root z.1 z.2)
  let next (K : AddSubgroup M) := AddSubgroup.closure ((K : Set M) ∪ roots K)
  let H : ℕ → AddSubgroup M := Nat.rec (AddSubgroup.closure S) (fun _ K ↦ next K)
  have hstep (n : ℕ) : H (n+1) = next (H n) := rfl
  have hmono : Monotone H := monotone_nat_of_le_succ fun n ↦ by
    rw [hstep]
    exact fun x hx ↦ AddSubgroup.subset_closure (Or.inl hx)
  have hnext (K : AddSubgroup M) (hK : #K ≤ μ) : #↥(next K) ≤ μ := by
    have hr : #(roots K) ≤ μ := Cardinal.mk_range_le.trans (by
      rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_nat]
      exact mk_mul_le hμ hK hμ)
    refine mk_closure_le ((K : Set M) ∪ roots K) hμ ?_
    exact (Cardinal.mk_union_le (K : Set M) (roots K)).trans
      ((Cardinal.add_le_max _ _).trans (max_le (max_le hK hr) hμ))
  have hcard (n : ℕ) : #↥(H n) ≤ μ := by
    induction n with
    | zero => exact mk_closure_le S hμ hS
    | succ n ih =>
      rw [show H n.succ = next (H n) from hstep n]
      exact hnext (H n) ih
  refine ⟨⨆ n, H n, fun x hx ↦ (show H 0 ≤ ⨆ n, H n from le_iSup H 0)
    (AddSubgroup.subset_closure hx), ?_, ?_⟩
  · let U : ℕ → Set M := fun n ↦ (H n).carrier
    have hU : ((⨆ n, H n : AddSubgroup M) : Set M) = Set.iUnion U :=
      AddSubgroup.coe_iSup_of_directed hmono.directed_le
    refine (congrArg (fun V : Set M ↦ #V) hU).trans_le ((Cardinal.mk_iUnion_le U).trans ?_)
    rw [Cardinal.mk_nat]
    exact mk_mul_le hμ (ciSup_le' hcard) hμ
  · intro k x hx hx'
    obtain ⟨n, hn⟩ := (AddSubgroup.mem_iSup_of_directed hmono.directed_le).mp hx
    have hmem : root k x ∈ H (n+1) := by
      rw [hstep]
      exact AddSubgroup.subset_closure (Or.inr ⟨(k, ⟨x, hn⟩), rfl⟩)
    refine ⟨root k x, (show H (n+1) ≤ ⨆ n, H n from le_iSup H (n+1)) hmem, ?_⟩
    dsimp only [root]
    rw [dite_eq_left hx']
    exact hx'.choose_spec

private theorem mk_countable_product_le {I : Type} [Countable I] {M : I → Type}
    {μ : Cardinal.{0}} (hμ : ℵ₀ ≤ μ) (hM : ∀ i, #(M i) ≤ μ) :
    #(∀ i, M i) ≤ μ ^ ℵ₀ := by
  classical
  have he (i : I) : Nonempty (M i ↪ μ.out) := (Cardinal.le_def _ _).mp (by simpa using hM i)
  calc
    #(∀ i, M i) ≤ #(I → μ.out) :=
      Cardinal.mk_le_of_injective (f := fun x i ↦ (he i).some (x i))
        (fun _ _ h ↦ funext fun i ↦ (he i).some.injective (congrFun h i))
    _ = μ ^ #I := by simp
    _ ≤ μ ^ ℵ₀ := Cardinal.power_le_power_left (ne_of_gt (Cardinal.aleph0_pos.trans_le hμ))
      Cardinal.mk_le_aleph0

private theorem local_bound {A : ObjectProperty AddCommGrpCat.{0}}
    [A.IsClosedUnderIsomorphisms] (hLim : LimitClosed A) (hChain : ChainClosed A)
    {G : AddCommGrpCat.{0}} (hG : A G) (S : Set G)
    (μ : Cardinal.{0}) (hμ : ℵ₀ ≤ μ) (hS : #S ≤ μ) :
    ∃ H : AddSubgroup G, A (AddCommGrpCat.of H) ∧ S ⊆ H ∧ #H ≤ μ ^ ℵ₀ := by
  classical
  let B := {p : ℕ // BoundedPrime A p}
  choose r hr _ using fun p : B ↦ retraction_primary hG p
  obtain ⟨E, hE, ⟨hDiv⟩, q, hj⟩ := embedding_into_product hLim hChain hG r hr
  let : DivisibleBy E ℤ := hDiv
  let : DivisibleBy E ℕ := AddGroup.divisibleByNatOfDivisibleByInt E
  obtain ⟨E₀, hE₀S, hE₀card, hE₀root⟩ := small_root_closed (q '' S)
    hμ (Cardinal.mk_image_le.trans hS) Nat.succ
  let : DivisibleBy E₀ ℤ := divisibleOfNat fun n hn x ↦ by
    cases n with
    | zero => exact (hn rfl).elim
    | succ k =>
      obtain ⟨y, hy, he⟩ := hE₀root k x x.property (DivisibleBy.surjective_smul E ℕ hn x.val)
      exact ⟨⟨y, hy⟩, Subtype.ext he⟩
  have hE₀ := prop_divisible_subgroup hLim hE E₀
  have hpure (p : B) : ∃ H : AddSubgroup (primary G p), A (AddCommGrpCat.of H) ∧
      (r p) '' S ⊆ H ∧ #H ≤ μ := by
    obtain ⟨H, hHS, hHcard, hHroot⟩ := small_root_closed (r p '' S) hμ
      (Cardinal.mk_image_le.trans hS) (fun k ↦ if k ≤ exponent p then p.val ^ k else 1)
    have hT : A (AddCommGrpCat.of (primary G p)) :=
      prop_kernel hLim hG hG (times (p.val ^ exponent p))
    have hPure : PureAt p.val (exponent p) H := by
      intro k hk x hx y hy
      have hm : (if k ≤ exponent p then p.val ^ k else 1) = p.val ^ k := ite_eq_left hk
      have hy' : (if k ≤ exponent p then p.val ^ k else 1) • y = x := by rwa [hm]
      obtain ⟨z, hz, he⟩ := hHroot k x hx ⟨y, hy'⟩
      rw [hm] at he
      exact ⟨z, hz, he⟩
    obtain ⟨K, hK⟩ := pure_complement p.property.1 (exponent p)
      (fun x : primary G p ↦ Subtype.ext x.property) H hPure
    exact ⟨H, prop_retract hLim hT H.subtype (projectionOfCompl hK)
      (projectionOfCompl_apply hK), hHS, hHcard⟩
  choose H hH hHS hHcard using hpure
  let T := AddCommGrpCat.of (∀ p : B, primary G p)
  let P := AddCommGrpCat.of (∀ p : B, H p)
  have hT : A T := prop_product hLim (fun p : B ↦ AddCommGrpCat.of (primary G p))
    (fun p ↦ prop_kernel hLim hG hG (times (p.val ^ exponent p)))
  have hP : A P := prop_product hLim (fun p ↦ AddCommGrpCat.of (H p)) hH
  let iP : P →+ T := AddMonoidHom.pi (fun p ↦ (H p).subtype.comp
    (Pi.evalAddMonoidHom (fun p ↦ H p) p))
  let i : E₀ × P →+ E × T := E₀.subtype.prodMap iP
  have hi : Function.Injective i := by
    intro x y hxy
    exact Prod.ext (Subtype.coe_injective (congrArg Prod.fst hxy))
      (funext fun p ↦ Subtype.coe_injective (congrFun (congrArg Prod.snd hxy) p))
  have hsmall : A (AddCommGrpCat.of i.range) := prop_equiv (AddMonoidHom.ofInjective hi)
    (prop_binary hLim hE₀ hP)
  let j := q.prod (AddMonoidHom.pi r)
  refine ⟨i.range.comap j, prop_comap hLim hG (prop_binary hLim hE hT) _ hsmall j, ?_, ?_⟩
  · intro x hx
    exact ⟨(⟨q x, hE₀S ⟨x, hx, rfl⟩⟩, fun p ↦ ⟨r p x, hHS p ⟨x, hx, rfl⟩⟩), rfl⟩
  · let f : i.range.comap j → i.range := fun x ↦ ⟨j x, x.property⟩
    have hf : Function.Injective f := fun x y h ↦ Subtype.ext (hj (congrArg Subtype.val h))
    refine (Cardinal.mk_le_of_injective hf).trans ?_
    refine (Cardinal.mk_congr (AddMonoidHom.ofInjective hi).toEquiv.symm).trans_le ?_
    have hPow : ℵ₀ ≤ μ ^ ℵ₀ := hμ.trans (Cardinal.self_le_power _ Cardinal.one_le_aleph0)
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact mk_mul_le (hE₀card.trans (Cardinal.self_le_power _ Cardinal.one_le_aleph0))
      (mk_countable_product_le hμ hHcard) hPow

/-! ### The solution set and the reflection -/

private def groupOnSubset {κ : Cardinal.{0}} (S : Set κ.out) (str : AddCommGroup S) :
    AddCommGrpCat.{0} := @AddCommGrpCat.of S str

private theorem solution_set {A : ObjectProperty AddCommGrpCat.{0}}
    [A.IsClosedUnderIsomorphisms] (hLim : LimitClosed A) (hChain : ChainClosed A) :
    SolutionSetCondition.{0} A.ι := by
  classical
  intro X
  let μ := max ℵ₀ #X
  let κ := μ ^ ℵ₀
  let I := Σ (S : Set κ.out) (str : AddCommGroup S),
    {f : X ⟶ groupOnSubset S str // A (groupOnSubset S str)}
  refine ⟨I, fun i ↦ ⟨groupOnSubset i.1 i.2.1, i.2.2.property⟩,
    fun i ↦ i.2.2.val, ?_⟩
  intro Y f
  obtain ⟨H, hH, hS, hcard⟩ := local_bound hLim hChain Y.property
    (Set.range f) μ (le_max_left _ _) (Cardinal.mk_range_le.trans (le_max_right _ _))
  let e : H ↪ κ.out := ((Cardinal.le_def _ _).mp (by simpa using hcard)).some
  let e' := Equiv.ofInjective e e.injective
  let str : AddCommGroup (Set.range e) := e'.symm.addCommGroup
  let e'' : H ≃+ Set.range e :=
    { e' with
      map_add' := fun x y ↦ by
        change e' (x + y) = e' (e'.symm (e' x) + e'.symm (e' y))
        rw [e'.symm_apply_apply, e'.symm_apply_apply] }
  let g := f.hom.codRestrict H (fun x ↦ hS ⟨x, rfl⟩)
  let a : X ⟶ groupOnSubset (Set.range e) str := AddCommGrpCat.ofHom (e''.toAddMonoidHom.comp g)
  let b : groupOnSubset (Set.range e) str ⟶ Y.obj :=
    AddCommGrpCat.ofHom (H.subtype.comp e''.symm.toAddMonoidHom)
  refine ⟨⟨Set.range e, str, a, prop_equiv e'' hH⟩, ObjectProperty.homMk b, ?_⟩
  apply AddCommGrpCat.ext
  intro x
  change ((e''.symm (e'' (g x)) : H) : Y.obj) = f x
  rw [e''.symm_apply_apply]
  rfl

/-- Main theorem matching `LPAC.Challenges.Problem04Ab.problem04_ab`. -/
public theorem problem04_ab
    (A : ObjectProperty AddCommGrpCat.{0})
    [A.IsClosedUnderIsomorphisms]
    (hLim : ∀ (J : Type 0) [SmallCategory J], A.IsClosedUnderLimitsOfShape J)
    (hChain : ∀ (D : ℕ ⥤ AddCommGrpCat.{0}),
      (∀ n, Mono (D.map (homOfLE (Nat.le_succ n)))) →
      (∀ n, A (D.obj n)) →
      ∀ (c : Cocone D), IsColimit c → A c.pt) :
    A.ι.IsRightAdjoint ∧
    ∀ (X : AddCommGrpCat.{0}),
      ∃ (R : A.FullSubcategory) (η : X ⟶ R.obj),
        (∀ (Y : A.FullSubcategory), Function.Bijective (fun (g : R ⟶ Y) ↦ η ≫ g.hom)) ∧
        Cardinal.mk R.obj ≤ (max ℵ₀ (Cardinal.mk X)) ^ ℵ₀ := by
  classical
  have : HasLimitsOfSize.{0, 0} A.FullSubcategory := ⟨fun J _ ↦ by
    have := hLim J
    infer_instance⟩
  have : PreservesLimitsOfSize.{0, 0} A.ι :=
    { preservesLimitsOfShape := @fun J _ ↦ by
        have := hLim J
        infer_instance }
  have right : A.ι.IsRightAdjoint :=
    isRightAdjoint_of_preservesLimits_of_solutionSetCondition A.ι (solution_set hLim hChain)
  refine ⟨right, fun X ↦ ?_⟩
  let adj := Adjunction.ofIsRightAdjoint A.ι
  let R := A.ι.leftAdjoint.obj X
  let η := adj.unit.app X
  have universal (Y : A.FullSubcategory) :
      Function.Bijective (fun (g : R ⟶ Y) ↦ η ≫ g.hom) := by
    have he : (fun (g : R ⟶ Y) ↦ η ≫ g.hom) = adj.homEquiv X Y :=
      funext fun g ↦ (adj.homEquiv_unit X Y g).symm
    rw [he]
    exact (adj.homEquiv X Y).bijective
  refine ⟨R, η, universal, ?_⟩
  obtain ⟨H, hH, hη, hcard⟩ := local_bound hLim hChain R.property (Set.range η)
    (max ℵ₀ #X) (le_max_left _ _) (Cardinal.mk_range_le.trans (le_max_right _ _))
  let Y : A.FullSubcategory := ⟨AddCommGrpCat.of H, hH⟩
  let η' : X ⟶ Y.obj := AddCommGrpCat.ofHom (η.hom.codRestrict H (fun x ↦ hη ⟨x, rfl⟩))
  obtain ⟨g, hg⟩ := (universal Y).surjective η'
  change η ≫ g.hom = η' at hg
  let i : Y ⟶ R := ObjectProperty.homMk (AddCommGrpCat.ofHom H.subtype)
  have hgi : g ≫ i = 𝟙 R := (universal R).injective (by
    change η ≫ (g.hom ≫ i.hom) = η ≫ 𝟙 R.obj
    rw [← Category.assoc, hg]
    exact (show η' ≫ i.hom = η from rfl).trans (Category.comp_id η).symm)
  have hi : Function.Surjective (H.subtype : H →+ R.obj) := fun x ↦
    ⟨g.hom x, ConcreteCategory.congr_hom (congrArg (fun f : R ⟶ R ↦ f.hom) hgi) x⟩
  exact (Cardinal.mk_le_of_surjective hi).trans hcard

end LPAC.Problem04Ab
