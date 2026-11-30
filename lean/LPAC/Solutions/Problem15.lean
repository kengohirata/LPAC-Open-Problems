import Mathlib.Basic.Finite.Sigma
import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Limits.Filtered
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Equivalence
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.DeriveCountable
import LPAC.Defs.Measurable
import LPAC.Defs.Sketch

open CategoryTheory CategoryTheory.Limits Cardinal LPAC.Defs Filter

namespace LPAC.Problem15

attribute [local instance] fact_isRegular_aleph0

/-!
# Problem XV (forward direction): Measurable cardinal implies a finitely accessible category
# not equivalent to models of any finitary sketch

Following `latex/chapters/15.tex`, given a nonprincipal countably complete ultrafilter `U`
on `I`, the two-level poset `TwoLevel I` (`bot i < top j ↔ i ≠ j`) is finitely accessible,
yet cannot be equivalent to `S.Model` for any finitary sketch `S` because `S.Model` is closed
under countably complete sortwise ultraproducts.
-/

inductive TwoLevel (I : Type 0) : Type 0
  | bot (i : I)
  | top (i : I)
  deriving DecidableEq

instance (I : Type 0) : PartialOrder (TwoLevel I) where
  le a b := a = b ∨ ∃ i j, a = .bot i ∧ b = .top j ∧ i ≠ j
  le_refl a := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | ⟨i, j, rfl, rfl, hij⟩
    · exact hbc
    · rcases hbc with rfl | ⟨i', j', h, _, _⟩
      · exact Or.inr ⟨i, j, rfl, rfl, hij⟩
      · cases h
  le_antisymm a b hab hba := by
    rcases hab with rfl | ⟨i, j, rfl, rfl, _⟩
    · rfl
    · rcases hba with h | ⟨_, _, h, _, _⟩ <;> cases h

private lemma eq_of_top_le {I : Type} {i : I} {x : TwoLevel I}
    (h : TwoLevel.top i ≤ x) : TwoLevel.top i = x := by
  rcases h with h | ⟨_, _, h, _, _⟩
  · exact h
  · cases h

private lemma eq_of_le_bot {I : Type} {i : I} {x : TwoLevel I}
    (h : x ≤ TwoLevel.bot i) : x = TwoLevel.bot i := by
  rcases h with h | ⟨_, _, _, h, _⟩
  · exact h
  · cases h

private lemma exists_greatest_in_image {I J : Type} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ TwoLevel I) : ∃ j₀, ∀ j, D.obj j ≤ D.obj j₀ := by
  by_cases htop : ∃ (j : J) (i : I), D.obj j = .top i
  · obtain ⟨j₀, i, hi⟩ := htop
    refine ⟨j₀, fun j ↦ ?_⟩
    obtain ⟨k, f, g, _⟩ := IsFilteredOrEmpty.cocone_objs j j₀
    have hk : .top i ≤ D.obj k := hi ▸ leOfHom (D.map g)
    simpa only [hi, ← eq_of_top_le hk] using leOfHom (D.map f)
  · obtain ⟨j₀⟩ := IsFiltered.nonempty (C := J)
    refine ⟨j₀, fun j ↦ ?_⟩
    obtain ⟨k, f, g, _⟩ := IsFilteredOrEmpty.cocone_objs j j₀
    cases hk : D.obj k with
    | top i => exact (htop ⟨k, i, hk⟩).elim
    | bot i =>
      have hg : D.obj j₀ ≤ .bot i := hk ▸ leOfHom (D.map g)
      simpa only [hk, ← eq_of_le_bot hg] using leOfHom (D.map f)

private def greatestCocone {I J : Type} [SmallCategory J] (D : J ⥤ TwoLevel I)
    (j₀ : J) (h : ∀ j, D.obj j ≤ D.obj j₀) : Cocone D where
  pt := D.obj j₀
  ι := { app j := homOfLE (h j), naturality _ _ _ := Subsingleton.elim _ _ }

private def greatestCoconeIsColimit {I J : Type} [SmallCategory J] (D : J ⥤ TwoLevel I)
    (j₀ : J) (h : ∀ j, D.obj j ≤ D.obj j₀) : IsColimit (greatestCocone D j₀ h) where
  desc s := s.ι.app j₀
  fac _ _ := Subsingleton.elim _ _
  uniq _ _ _ := Subsingleton.elim _ _

/-- Every filtered diagram has a greatest object in its image. The colimit is attained
at that stage, and every representable preserves it. -/
private lemma isFinitelyAccessible_twoLevel (I : Type 0) :
    IsFinitelyAccessibleCategory.{0} (TwoLevel I) := by
  have hp (X : TwoLevel I) : IsFinitelyPresentable.{0} X := by
    apply isFinitelyPresentable_iff_preservesFilteredColimitsOfSize.mpr
    refine ⟨fun J _ _ ↦ ⟨fun {D} ↦ ?_⟩⟩
    obtain ⟨j₀, h⟩ := exists_greatest_in_image D
    apply preservesColimit_of_preserves_colimit_cocone (greatestCoconeIsColimit D j₀ h)
    refine Types.FilteredColimit.isColimitOf _ _ ?_ ?_
    · intro x
      refine ⟨j₀, x, ?_⟩
      change x = x ≫ homOfLE (h j₀)
      exact Subsingleton.elim (α := X ⟶ D.obj j₀) _ _
    · intro i j x y _
      refine ⟨IsFiltered.max i j, IsFiltered.leftToMax i j, IsFiltered.rightToMax i j, ?_⟩
      change x ≫ D.map (IsFiltered.leftToMax i j) = y ≫ D.map (IsFiltered.rightToMax i j)
      exact Subsingleton.elim _ _
  refine { toHasCardinalFilteredGenerator := ?_, toHasCardinalFilteredColimits := ?_ }
  · apply ObjectProperty.IsCardinalFilteredGenerator.hasCardinalFilteredGenerator
      (P := ObjectProperty.isFinitelyPresentable.{0} (TwoLevel I))
    exact ⟨fun _ h ↦ h, fun X ↦ ⟨PUnit, inferInstance,
      (isCardinalFiltered_aleph0_iff PUnit).mpr inferInstance,
      ⟨⟨ColimitPresentation.self X, fun _ ↦ hp X⟩⟩⟩⟩
  · apply HasCardinalFilteredColimits_iff_hasFilteredColimitsOfSize.mpr
    refine ⟨fun J _ _ ↦ ⟨fun D ↦ ?_⟩⟩
    obtain ⟨j₀, h⟩ := exists_greatest_in_image D
    exact ⟨⟨greatestCocone D j₀ h, greatestCoconeIsColimit D j₀ h⟩⟩

/-- Blueprint Step 2: Any `κ`-complete ultrafilter with `ℵ₀ < κ` is countably complete. -/
private lemma isCountablyComplete_of_isCardinalComplete {I : Type 0} {κ : Cardinal.{0}}
    (hκ : ℵ₀ < κ) {U : Ultrafilter I} (hU : IsCardinalComplete κ U) :
    IsCountablyComplete U :=
  hU ℕ (by simpa only [mk_nat] using hκ)

/-- Partial-section sortwise ultraproduct of an `I`-indexed family of functors `M : I → (A ⥤ Type 0)`
along an ultrafilter `U : Ultrafilter I`. -/
private structure PartialSection {I : Type 0} (U : Ultrafilter I) (F : I → Type 0) : Type 0 where
  dom : Set I
  dom_mem : dom ∈ U
  val : ∀ i : dom, F i.1

private def partialSectionSetoid {I : Type 0} (U : Ultrafilter I) (F : I → Type 0) :
    Setoid (PartialSection U F) where
  r s t := {i : I | ∃ (hs : i ∈ s.dom) (ht : i ∈ t.dom), s.val ⟨i, hs⟩ = t.val ⟨i, ht⟩} ∈ U
  iseqv := by
    constructor
    · intro s
      exact mem_of_superset s.dom_mem (fun _ hi ↦ ⟨hi, hi, rfl⟩)
    · intro s t h
      exact mem_of_superset h (fun _ ⟨hs, ht, e⟩ ↦ ⟨ht, hs, e.symm⟩)
    · intro s t u h₁ h₂
      exact mem_of_superset (inter_mem h₁ h₂) (fun _ ⟨⟨hs, _, e₁⟩, ⟨_, hu, e₂⟩⟩ ↦
        ⟨hs, hu, e₁.trans e₂⟩)

private def ultraProdType {I : Type 0} (U : Ultrafilter I) (F : I → Type 0) : Type 0 :=
  Quotient (partialSectionSetoid U F)

private def sectionClass {I : Type} {U : Ultrafilter I} {F : I → Type}
    (s : PartialSection U F) : ultraProdType U F :=
  Quotient.mk _ s

private lemma sectionClass_eq_iff {I : Type} {U : Ultrafilter I} {F : I → Type}
    {s t : PartialSection U F} :
    sectionClass s = sectionClass t ↔
      ∀ᶠ i in (U : Filter I),
        ∃ (hs : i ∈ s.dom) (ht : i ∈ t.dom), s.val ⟨i, hs⟩ = t.val ⟨i, ht⟩ :=
  Quotient.eq

private def ultraProdFunctor {I : Type 0} (U : Ultrafilter I) {A : Type 0} [SmallCategory A]
    (M : I → (A ⥤ Type 0)) : A ⥤ Type 0 where
  obj a := ultraProdType U (fun i ↦ (M i).obj a)
  map {a b} f := TypeCat.ofHom (Quotient.lift
    (fun (s : PartialSection U (fun i ↦ (M i).obj a)) ↦
      sectionClass ⟨s.dom, s.dom_mem, fun i ↦ (M i.1).map f (s.val i)⟩)
    (fun _ _ h ↦ sectionClass_eq_iff.mpr <| mem_of_superset h
      (fun _ ⟨hs, ht, e⟩ ↦ ⟨hs, ht, congrArg _ e⟩)))
  map_id a := by
    ext x
    refine Quotient.inductionOn x fun s ↦ sectionClass_eq_iff.mpr ?_
    exact mem_of_superset s.dom_mem (fun _ hi ↦ ⟨hi, hi, by simp⟩)
  map_comp f g := by
    ext x
    refine Quotient.inductionOn x fun s ↦ sectionClass_eq_iff.mpr ?_
    exact mem_of_superset s.dom_mem (fun _ hi ↦ ⟨hi, hi, by simp⟩)

private lemma ultraProd_mapCone_isLimit {I A J : Type} {U : Ultrafilter I}
    [SmallCategory A] [SmallCategory J] [Finite J] [∀ a b : J, Finite (a ⟶ b)]
    (M : I → A ⥤ Type) {D : J ⥤ A} (c : Cone D)
    (hc : ∀ i, IsLimit ((M i).mapCone c)) :
    Nonempty (IsLimit ((ultraProdFunctor U M).mapCone c)) := by
  let P := ultraProdFunctor U M
  change Nonempty (IsLimit (P.mapCone c))
  rw [Types.isLimit_iff_bijective_sectionOfCone]
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro s t heq
    have agree (j : J) : ∀ᶠ i in (U : Filter I),
        ∃ (hs : i ∈ s.dom) (ht : i ∈ t.dom),
          (M i).map (c.π.app j) (s.val ⟨i, hs⟩) =
            (M i).map (c.π.app j) (t.val ⟨i, ht⟩) :=
      sectionClass_eq_iff.mp (congrArg (fun u : (D ⋙ P).sections ↦ u.val j) heq)
    apply sectionClass_eq_iff.mpr
    filter_upwards [s.dom_mem, t.dom_mem, eventually_all.mpr agree] with i hs ht hagree
    refine ⟨hs, ht, (Types.isLimitEquivSections (hc i)).injective (Subtype.ext ?_)⟩
    exact funext fun j ↦ (hagree j).choose_spec.choose_spec
  · intro u
    let s (j : J) : PartialSection U (fun i ↦ (M i).obj (D.obj j)) := Quotient.out (u.val j)
    have hs (j : J) : sectionClass (s j) = u.val j := Quotient.out_eq _
    let commutes (a : Σ j k : J, j ⟶ k) (i : I) : Prop :=
      ∃ (hj : i ∈ (s a.1).dom) (hk : i ∈ (s a.2.1).dom),
        (M i).map (D.map a.2.2) ((s a.1).val ⟨i, hj⟩) = (s a.2.1).val ⟨i, hk⟩
    have hcomm (a : Σ j k : J, j ⟶ k) : ∀ᶠ i in (U : Filter I), commutes a i := by
      have heq : P.map (D.map a.2.2) (sectionClass (s a.1)) = sectionClass (s a.2.1) := by
        rw [hs, hs]
        exact u.property a.2.2
      exact sectionClass_eq_iff.mp heq
    -- On one large set, all representatives are defined and all arrow equations hold.
    let L : Set I := {i | (∀ j, i ∈ (s j).dom) ∧ ∀ a, commutes a i}
    have hL : L ∈ U := (eventually_all.mpr fun j ↦ (s j).dom_mem).and (eventually_all.mpr hcomm)
    let v (i : L) : (D ⋙ M i.1).sections :=
      ⟨fun j ↦ (s j).val ⟨i.1, i.2.1 j⟩, fun {j k} f ↦
        (i.2.2 ⟨j, k, f⟩).choose_spec.choose_spec⟩
    refine ⟨sectionClass ⟨L, hL, fun i ↦ (Types.isLimitEquivSections (hc i.1)).symm (v i)⟩,
      Subtype.ext (funext fun j ↦ ?_)⟩
    change P.map (c.π.app j) _ = u.val j
    rw [← hs]
    exact sectionClass_eq_iff.mpr (mem_of_superset hL fun i hi ↦
      ⟨hi, hi.1 j, Types.isLimitEquivSections_symm_apply (hc i) (v ⟨i, hi⟩) j⟩)

private lemma eventually_exists_of_countable {I B : Type} {U : Ultrafilter I}
    [Countable B] (hU : IsCountablyComplete U) {p : B → I → Prop}
    (h : ∀ᶠ i in (U : Filter I), ∃ b, p b i) : ∃ b, ∀ᶠ i in (U : Filter I), p b i := by
  obtain ⟨_, b, _⟩ := U.nonempty_of_mem (s := {i | ∃ b, p b i}) h
  have : Nonempty B := ⟨b⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat B
  by_contra! hn
  have hcompl (n : ℕ) : {i | ¬ p (f n) i} ∈ U := hn (f n)
  obtain ⟨i, ⟨b', hb'⟩, hi⟩ := U.nonempty_of_mem (inter_mem h (hU _ hcompl))
  obtain ⟨n, rfl⟩ := hf b'
  exact (Set.mem_iInter.mp hi n) hb'

private abbrev DiagramArrow (J : Type) [SmallCategory J] := Σ j k : J, j ⟶ k

/-- A finite derivation of a zigzag, recording the arrows and the intermediate vertices. -/
private inductive Zigzag (J E : Type) where
  | arrow (f : E)
  | symm (p : Zigzag J E)
  | trans (j : J) (p q : Zigzag J E)
  deriving Countable

private def Zigzag.Realizes {J : Type} [SmallCategory J] (D : J ⥤ Type) :
    Zigzag J (DiagramArrow J) → (Σ j, D.obj j) → (Σ j, D.obj j) → Prop
  | .arrow ⟨j, k, f⟩, x, y => ∃ z : D.obj j, x = ⟨j, z⟩ ∧ y = ⟨k, D.map f z⟩
  | .symm p, x, y => p.Realizes D y x
  | .trans j p q, x, y => ∃ z : D.obj j, p.Realizes D x ⟨j, z⟩ ∧ q.Realizes D ⟨j, z⟩ y

private lemma exists_zigzag {J : Type} [SmallCategory J] {D : J ⥤ Type}
    {x y : Σ j, D.obj j} (h : Relation.EqvGen D.ColimitTypeRel x y) :
    ∃ p : Zigzag J (DiagramArrow J), p.Realizes D x y := by
  induction h with
  | rel x y h =>
    obtain ⟨f, hf⟩ := h
    exact ⟨.arrow ⟨x.1, y.1, f⟩, x.2, rfl, Sigma.ext rfl (heq_of_eq hf)⟩
  | refl x =>
    exact ⟨.arrow ⟨x.1, x.1, 𝟙 x.1⟩, x.2, rfl, by simp⟩
  | symm _ _ _ hp =>
    obtain ⟨p, hp⟩ := hp
    exact ⟨.symm p, hp⟩
  | trans _ y _ _ _ hp hq =>
    obtain ⟨p, hp⟩ := hp
    obtain ⟨q, hq⟩ := hq
    exact ⟨.trans y.1 p q, y.2, hp, hq⟩

private lemma zigzag_ultraProd {I A J : Type} {U : Ultrafilter I} [SmallCategory A]
    [SmallCategory J] (M : I → A ⥤ Type) (D : J ⥤ A) (L : Set I) (hL : L ∈ U)
    (p : Zigzag J (DiagramArrow J)) {j k : J}
    (x : ∀ i : L, (M i.1).obj (D.obj j)) (y : ∀ i : L, (M i.1).obj (D.obj k))
    (h : ∀ i : L, p.Realizes (D ⋙ M i.1) ⟨j, x i⟩ ⟨k, y i⟩) :
    Relation.EqvGen (D ⋙ ultraProdFunctor U M).ColimitTypeRel
      ⟨j, sectionClass ⟨L, hL, x⟩⟩ ⟨k, sectionClass ⟨L, hL, y⟩⟩ := by
  induction p generalizing j k with
  | arrow e =>
    obtain ⟨a, b, f⟩ := e
    obtain ⟨i, hi⟩ := U.nonempty_of_mem hL
    obtain ⟨_, hx, hy⟩ := h ⟨i, hi⟩
    have hj : j = a := congrArg Sigma.fst hx
    have hk : k = b := congrArg Sigma.fst hy
    subst j
    subst k
    apply Relation.EqvGen.rel
    refine ⟨f, sectionClass_eq_iff.mpr (mem_of_superset hL fun i hi ↦ ?_)⟩
    obtain ⟨z, hx, hy⟩ := h ⟨i, hi⟩
    have hx' : x ⟨i, hi⟩ = z := by simpa using hx
    have hy' : y ⟨i, hi⟩ = (M i).map (D.map f) z := by simpa using hy
    exact ⟨hi, hi, hy'.trans (congrArg ((M i).map (D.map f)) hx'.symm)⟩
  | symm p ih => exact .symm _ _ (ih y x h)
  | trans m p q ihp ihq =>
    have hm (i : L) : ∃ z : (M i.1).obj (D.obj m),
        p.Realizes (D ⋙ M i.1) ⟨j, x i⟩ ⟨m, z⟩ ∧
          q.Realizes (D ⋙ M i.1) ⟨m, z⟩ ⟨k, y i⟩ := h i
    choose z hz using hm
    exact .trans _ ⟨m, sectionClass ⟨L, hL, z⟩⟩ _
      (ihp x z (fun i ↦ (hz i).1)) (ihq z y (fun i ↦ (hz i).2))

private lemma ultraProd_mapCocone_isColimit {I A J : Type} {U : Ultrafilter I}
    [SmallCategory A] [SmallCategory J] [Finite J] [∀ a b : J, Finite (a ⟶ b)]
    (hU : IsCountablyComplete U) (M : I → A ⥤ Type) {D : J ⥤ A} (c : Cocone D)
    (hc : ∀ i, IsColimit ((M i).mapCocone c)) :
    Nonempty (IsColimit ((ultraProdFunctor U M).mapCocone c)) := by
  let P := ultraProdFunctor U M
  change Nonempty (IsColimit (P.mapCocone c))
  rw [Types.isColimit_iff_coconeTypesIsColimit]
  refine ⟨⟨?_, ?_⟩⟩
  · intro u v
    obtain ⟨j, x, rfl⟩ := (D ⋙ P).ιColimitType_jointly_surjective u
    obtain ⟨k, y, rfl⟩ := (D ⋙ P).ιColimitType_jointly_surjective v
    refine Quotient.inductionOn₂ x y ?_
    intro s t heq
    change P.map (c.ι.app j) (sectionClass s) = P.map (c.ι.app k) (sectionClass t) at heq
    let realizesAt (p : Zigzag J (DiagramArrow J)) (i : I) : Prop :=
      ∃ (hs : i ∈ s.dom) (ht : i ∈ t.dom),
        p.Realizes (D ⋙ M i) ⟨j, s.val ⟨i, hs⟩⟩ ⟨k, t.val ⟨i, ht⟩⟩
    have hzig : ∀ᶠ i in (U : Filter I), ∃ p, realizesAt p i := by
      filter_upwards [sectionClass_eq_iff.mp heq] with i hi
      obtain ⟨hs, ht, hi⟩ := hi
      have hci := (Types.isColimit_iff_coconeTypesIsColimit _).mp ⟨hc i⟩
      have hι : (D ⋙ M i).ιColimitType j (s.val ⟨i, hs⟩) =
          (D ⋙ M i).ιColimitType k (t.val ⟨i, ht⟩) := hci.bijective.1 hi
      obtain ⟨p, hp⟩ := exists_zigzag (((D ⋙ M i).ιColimitType_eq_iff _ _).mp hι)
      exact ⟨p, hs, ht, hp⟩
    -- A single shape works on a large set, where both endpoint sections can be restricted.
    obtain ⟨p, hp⟩ := eventually_exists_of_countable hU hzig
    let L : Set I := {i | realizesAt p i}
    let x' (i : L) := s.val ⟨i.1, i.2.choose⟩
    let y' (i : L) := t.val ⟨i.1, i.2.choose_spec.choose⟩
    have hs : sectionClass ⟨L, hp, x'⟩ = sectionClass s :=
      sectionClass_eq_iff.mpr (mem_of_superset hp fun _ hi ↦ ⟨hi, hi.choose, rfl⟩)
    have ht : sectionClass ⟨L, hp, y'⟩ = sectionClass t :=
      sectionClass_eq_iff.mpr (mem_of_superset hp fun _ hi ↦ ⟨hi, hi.choose_spec.choose, rfl⟩)
    change (D ⋙ P).ιColimitType j (sectionClass s) = (D ⋙ P).ιColimitType k (sectionClass t)
    rw [← hs, ← ht]
    exact ((D ⋙ P).ιColimitType_eq_iff _ _).mpr
      (zigzag_ultraProd M D L hp p x' y' (fun i ↦ i.2.choose_spec.choose_spec))
  · intro y
    refine Quotient.inductionOn y ?_
    intro t
    let L (j : J) : Set I := {i | ∃ ht : i ∈ t.dom,
      ∃ x : (M i).obj (D.obj j), (M i).map (c.ι.app j) x = t.val ⟨i, ht⟩}
    have h : ∀ᶠ i in (U : Filter I), ∃ j, i ∈ L j :=
      mem_of_superset t.dom_mem fun i hi ↦ by
        obtain ⟨j, x, hx⟩ := Types.jointly_surjective_of_isColimit (hc i) (t.val ⟨i, hi⟩)
        exact ⟨j, hi, x, hx⟩
    -- The representing vertex can be chosen uniformly on a large set.
    obtain ⟨j, hj⟩ := Ultrafilter.eventually_exists_iff.mp h
    let s : PartialSection U (fun i ↦ (M i).obj (D.obj j)) :=
      ⟨L j, hj, fun i ↦ i.2.choose_spec.choose⟩
    refine ⟨(D ⋙ P).ιColimitType j (sectionClass s), ?_⟩
    change P.map (c.ι.app j) (sectionClass s) = sectionClass t
    exact sectionClass_eq_iff.mpr (mem_of_superset hj fun _ hi ↦
      ⟨hi, hi.choose, hi.choose_spec.choose_spec⟩)

/-- Blueprint Step 3 (`Lemma XV.2.1`): For a finitary sketch `S` and a countably complete
ultrafilter `U`, the sortwise ultraproduct of models of `S` is again a model of `S`. -/
private lemma ultraProdFunctor_isModel {I : Type 0} {U : Ultrafilter I}
    (hU : IsCountablyComplete U) (S : FinitarySketch.{0}) (M : I → S.Model) :
    S.isModel (ultraProdFunctor U (fun i ↦ (M i).obj)) := by
  exact ⟨fun l ↦ ultraProd_mapCone_isLimit _ (S.cones l).cone
    (fun i ↦ ((M i).property.1 l).some),
    fun c ↦ ultraProd_mapCocone_isColimit hU _ (S.cocones c).cocone
      (fun i ↦ ((M i).property.2 c).some)⟩

/-- Blueprint Step 4: Maps defined on a `U`-large set induce a morphism between ultraproducts,
and every model maps diagonally into its ultrapower. -/
private def ultraProdMapOfLarge {I : Type 0} {U : Ultrafilter I} {A : Type 0} [SmallCategory A]
    {M N : I → (A ⥤ Type 0)} (J : Set I) (hJ : J ∈ U)
    (f : ∀ i : J, M i.1 ⟶ N i.1) : ultraProdFunctor U M ⟶ ultraProdFunctor U N where
  app a := TypeCat.ofHom (Quotient.lift
    (fun (s : PartialSection U (fun i ↦ (M i).obj a)) ↦
      sectionClass ⟨s.dom ∩ J, inter_mem s.dom_mem hJ,
        fun i ↦ (f ⟨i.1, i.2.2⟩).app a (s.val ⟨i.1, i.2.1⟩)⟩)
    (fun _ _ h ↦ sectionClass_eq_iff.mpr <| mem_of_superset (inter_mem h hJ)
      (fun _ ⟨⟨hs, ht, e⟩, hi⟩ ↦ ⟨⟨hs, hi⟩, ⟨ht, hi⟩, congrArg _ e⟩)))
  naturality a b g := by
    ext x
    refine Quotient.inductionOn x fun s ↦ sectionClass_eq_iff.mpr ?_
    exact mem_of_superset (inter_mem s.dom_mem hJ) fun i hi ↦
      ⟨hi, hi, ConcreteCategory.congr_hom ((f ⟨i, hi.2⟩).naturality g) (s.val ⟨i, hi.1⟩)⟩

private def ultraPowerDiag {I : Type 0} (U : Ultrafilter I) {A : Type 0} [SmallCategory A]
    (Y : A ⥤ Type 0) : Y ⟶ ultraProdFunctor U (fun _ ↦ Y) where
  app _ := TypeCat.ofHom (fun x ↦ sectionClass ⟨Set.univ, univ_mem, fun _ ↦ x⟩)
  naturality _ _ _ := by ext x; rfl

/-- Main theorem matching `LPAC.Challenges.Problem15.problem15_forward`. -/
theorem problem15_forward :
    (∃ κ : Cardinal.{0}, IsMeasurableCardinal κ) →
    ∃ (K : Type 0) (_ : SmallCategory K) (_ : IsFinitelyAccessibleCategory.{0} K),
      ∀ (S : FinitarySketch.{0}), IsEmpty (K ≌ S.Model) := by
  rintro ⟨κ, hκ, U, hU, hnp⟩
  have hcc := isCountablyComplete_of_isCardinalComplete hκ hU
  have : Nontrivial κ.out := one_lt_iff_nontrivial.mp (by rw [mk_out]; exact one_lt_aleph0.trans hκ)
  refine ⟨TwoLevel κ.out, inferInstance, isFinitelyAccessible_twoLevel _, fun S ↦ ⟨fun e ↦ ?_⟩⟩
  let X (i : κ.out) := e.functor.obj (.bot i)
  let Y (i : κ.out) := e.functor.obj (.top i)
  let Xprod : S.Model := ⟨_, ultraProdFunctor_isModel hcc S X⟩
  let Ypow (j : κ.out) : S.Model := ⟨_, ultraProdFunctor_isModel hcc S (fun _ ↦ Y j)⟩
  have lower (j : κ.out) : e.inverse.obj Xprod ≤ .top j := by
    let J := ({j} : Set κ.out)ᶜ
    have hJ : J ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr (hnp j)
    let f (i : J) : X i.1 ⟶ Y j :=
      e.functor.map (homOfLE (Or.inr ⟨i.1, j, rfl, rfl, fun h ↦ i.2 (Set.mem_singleton_iff.mpr h)⟩))
    let p : Xprod ⟶ Ypow j := ObjectProperty.homMk (ultraProdMapOfLarge J hJ (fun i ↦ (f i).hom))
    let d : Y j ⟶ Ypow j := ObjectProperty.homMk (ultraPowerDiag U (Y j).obj)
    let u := e.unitIso.hom.app (TwoLevel.top j)
    have hd : IsIso (u ≫ e.inverse.map d) :=
      (PartialOrder.isIso_iff_eq _).mpr (eq_of_top_le (leOfHom (u ≫ e.inverse.map d)))
    have : IsIso (e.inverse.map d) := (isIso_comp_left_iff u (e.inverse.map d)).mp hd
    have : IsIso d := isIso_of_reflects_iso d e.inverse
    exact leOfHom (e.inverse.map (p ≫ inv d) ≫ e.unitIso.inv.app (TwoLevel.top j))
  revert lower
  cases e.inverse.obj Xprod with
  | bot i =>
    intro lower
    rcases lower i with h | ⟨a, b, ha, hb, hab⟩
    · cases h
    · cases ha
      cases hb
      exact hab rfl
  | top i =>
    intro lower
    obtain ⟨j, hji⟩ := exists_ne i
    exact hji (TwoLevel.top.inj (eq_of_top_le (lower j))).symm

end LPAC.Problem15
