import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Presentable.Dense
import Mathlib.CategoryTheory.Generator.StrongGenerator
import Mathlib.CategoryTheory.Limits.Shapes.StrongEpi
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.Logic.Function.Coequalizer
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Order.WithBot
import LPAC.Defs.GeneratedObject

open CategoryTheory CategoryTheory.Limits LPAC.Defs

namespace LPAC.Problem03

/-!
# Problem III: A cocomplete category with a finitely generated strong generator that is not locally presentable

Following `latex/chapters/03.tex`, objects carry a rank in `WithTop Ordinal.{0}` (`some α` for
ordinal rank `α`, `⊤` for rank `∞`) together with two distinguished points `b, c` satisfying
`b ≠ c` when `rank ≠ ⊤` and `c = b` when `rank = ⊤`.
-/

structure RankedObj : Type 1 where
  rank : WithTop Ordinal.{0}
  carrier : Type 0
  b : carrier
  c : carrier
  hbc : rank ≠ ⊤ → b ≠ c
  hbc_top : rank = ⊤ → c = b

@[ext]
structure RankedHom (X Y : RankedObj) : Type 0 where
  toFun : X.carrier → Y.carrier
  rank_le : X.rank ≤ Y.rank
  map_b : toFun X.b = Y.b
  map_c : toFun X.c = if X.rank = Y.rank then Y.c else Y.b

instance : Category.{0} RankedObj where
  Hom := RankedHom
  id X :=
    { toFun := id
      rank_le := le_rfl
      map_b := rfl
      map_c := by simp }
  comp {X Y Z} f g :=
    { toFun := g.toFun ∘ f.toFun
      rank_le := f.rank_le.trans g.rank_le
      map_b := by simp [f.map_b, g.map_b]
      map_c := by
        simp only [Function.comp_apply, f.map_c]
        by_cases hXZ : X.rank = Z.rank
        · have hXY : X.rank = Y.rank := le_antisymm f.rank_le (hXZ ▸ g.rank_le)
          have hYZ : Y.rank = Z.rank := hXY.symm.trans hXZ
          simp [hXZ, hYZ, g.map_c]
        · by_cases hXY : X.rank = Y.rank
          · have hYZ : Y.rank ≠ Z.rank := fun h ↦ hXZ (hXY.trans h)
            simp [hXY, hYZ, g.map_c]
          · simp [hXZ, hXY, g.map_b] }
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

/-- The free-point strong generator `G = (0, {b, c, x}, b, c)`. -/
def genG : RankedObj where
  rank := (0 : Ordinal.{0})
  carrier := Fin 3
  b := 0
  c := 1
  hbc _ := by decide
  hbc_top h := by cases h

/-- The initial object `H = (0, {b, c}, b, c)`. -/
def initH : RankedObj where
  rank := (0 : Ordinal.{0})
  carrier := Bool
  b := false
  c := true
  hbc _ := by decide
  hbc_top h := by cases h

/-- For each ordinal `α`, the two-point object `X_α = (α, {b, c}, b, c)`. -/
def objX (α : Ordinal.{0}) : RankedObj where
  rank := (α : WithTop Ordinal.{0})
  carrier := Bool
  b := false
  c := true
  hbc _ := by decide
  hbc_top h := by cases h

/-- The unique morphism `H ⟶ X_α`. -/
noncomputable def quotMap (α : Ordinal.{0}) : initH ⟶ objX α where
  toFun x := match x with
    | false => false
    | true => if (0 : Ordinal.{0}) = α then true else false
  rank_le := WithTop.coe_le_coe.mpr (zero_le : (0 : Ordinal.{0}) ≤ α)
  map_b := rfl
  map_c := by
    change (if (0 : Ordinal.{0}) = α then true else false) =
      if ((0 : Ordinal.{0}) : WithTop Ordinal.{0}) = (α : WithTop Ordinal.{0}) then true else false
    simp [eq_comm]

private lemma hom_ext {X Y : RankedObj} {f g : X ⟶ Y}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g :=
  RankedHom.ext (funext h)

private lemma genG_rank_le (Y : RankedObj) : genG.rank ≤ Y.rank :=
  WithTop.recTopCoe (by exact le_top) (fun _ ↦ WithTop.coe_le_coe.mpr (zero_le)) Y.rank

private noncomputable def fromGen (Y : RankedObj) (y : Y.carrier) : genG ⟶ Y where
  toFun := fun (x : Fin 3) ↦ if x = 0 then Y.b
    else if x = 1 then (if genG.rank = Y.rank then Y.c else Y.b) else y
  rank_le := genG_rank_le Y
  map_b := rfl
  map_c := rfl

private def genPoint {Y : RankedObj} (f : genG ⟶ Y) : Y.carrier := f.toFun (2 : Fin 3)

@[simp]
private lemma genPoint_fromGen (Y : RankedObj) (y : Y.carrier) :
    genPoint (fromGen Y y) = y := rfl

@[simp]
private lemma genPoint_comp {X Y : RankedObj} (g : genG ⟶ X) (f : X ⟶ Y) :
    genPoint (g ≫ f) = f.toFun (genPoint g) := rfl

private lemma genPoint_injective (Y : RankedObj) : Function.Injective (@genPoint Y) := by
  intro f g h
  apply hom_ext
  intro x
  change Fin 3 at x
  have hx : x = 0 ∨ x = 1 ∨ x = 2 := by omega
  rcases hx with rfl | rfl | rfl
  · exact f.map_b.trans g.map_b.symm
  · exact f.map_c.trans g.map_c.symm
  · exact h

private noncomputable def fromObjX (α : Ordinal.{0}) (Y : RankedObj)
    (h : (objX α).rank ≤ Y.rank) : objX α ⟶ Y where
  toFun
    | false => Y.b
    | true => if (objX α).rank = Y.rank then Y.c else Y.b
  rank_le := h
  map_b := rfl
  map_c := rfl

private lemma objX_hom_unique {α : Ordinal.{0}} {Y : RankedObj}
    (f g : objX α ⟶ Y) : f = g := by
  apply hom_ext
  intro x
  change Bool at x
  cases x
  · exact f.map_b.trans g.map_b.symm
  · exact f.map_c.trans g.map_c.symm

/-- The rank-zero two-point object is initial. -/
noncomputable def isInitial_initH : IsInitial initH :=
  IsInitial.ofUniqueHom (fun Y ↦ fromObjX 0 Y (genG_rank_le Y))
    (fun _ f ↦ objX_hom_unique f _)

lemma mono_iff_injective {X Y : RankedObj} (f : X ⟶ Y) :
    Mono f ↔ Function.Injective f.toFun := by
  constructor
  · intro hf x y h
    have hc : fromGen X x ≫ f = fromGen X y ≫ f := genPoint_injective _ (by simpa only [genPoint_comp, genPoint_fromGen] using h)
    have he := (cancel_mono f).mp hc
    simpa only [genPoint_fromGen] using congrArg genPoint he
  · intro hf
    constructor
    intro Z g k h
    exact hom_ext (fun x ↦ hf (congrArg (fun a : Z ⟶ Y ↦ a.toFun x) h))

lemma rank_eq_of_mono {X Y : RankedObj} (f : X ⟶ Y) [Mono f] :
    X.rank = Y.rank := by
  by_contra h
  have hn : X.rank ≠ ⊤ := fun ht ↦ h (top_unique (ht ▸ f.rank_le) ▸ ht)
  exact X.hbc hn ((mono_iff_injective f).mp inferInstance
    (f.map_b.trans (by simpa only [ite_eq_right h] using f.map_c.symm)))

/-- The free third point detects equality of morphisms and surjectivity of monos. -/
lemma isStrongGenerator_genG : (ObjectProperty.singleton genG).IsStrongGenerator := by
  classical
  rw [ObjectProperty.isStrongGenerator_iff]
  constructor
  · intro X Y f g h
    apply hom_ext
    intro x
    have he := congrArg (@genPoint Y) (h genG (by simp) (fromGen X x))
    simpa only [genPoint_comp, genPoint_fromGen] using he
  · intro X Y f hf h
    have hr := rank_eq_of_mono f
    have hinj := (mono_iff_injective f).mp hf
    have hsurj : Function.Surjective f.toFun := fun y ↦ by
      obtain ⟨a, ha⟩ := h genG (by simp) (fromGen Y y)
      exact ⟨genPoint a, by simpa only [genPoint_comp, genPoint_fromGen] using congrArg genPoint ha⟩
    let e := Equiv.ofBijective f.toFun ⟨hinj, hsurj⟩
    let g : Y ⟶ X :=
      { toFun := e.symm
        rank_le := hr.ge
        map_b := hinj ((e.apply_symm_apply Y.b).trans f.map_b.symm)
        map_c := by
          rw [ite_eq_left hr.symm]
          exact hinj ((e.apply_symm_apply Y.c).trans (by simpa only [ite_eq_left hr] using f.map_c.symm)) }
    exact ⟨g, hom_ext e.symm_apply_apply, hom_ext e.apply_symm_apply⟩

/-- The rank of a coproduct is the supremum of the ranks of its summands. -/
private noncomputable def coproductRank {J : Type} (F : J → RankedObj) : WithTop Ordinal.{0} := by
  classical
  exact if ∃ j, (F j).rank = ⊤ then ⊤ else ↑(⨆ j, (F j).rank.untopD 0)

private lemma coproductRank_le_iff {J : Type} (F : J → RankedObj) {r : WithTop Ordinal.{0}} :
    coproductRank F ≤ r ↔ ∀ j, (F j).rank ≤ r := by
  classical
  unfold coproductRank
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    exact ⟨fun h i ↦ le_top.trans h, fun h ↦ hj ▸ h j⟩
  · have hr (j : J) : (↑((F j).rank.untopD 0) : WithTop Ordinal.{0}) = (F j).rank := by
      obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (fun he ↦ h ⟨j, he⟩)
      rw [← ha, WithTop.untopD_coe]
    induction r using WithTop.recTopCoe with
    | top => simp
    | coe a =>
      rw [WithTop.coe_le_coe, Ordinal.iSup_le_iff]
      exact forall_congr' (fun j ↦ by rw [← WithTop.coe_le_coe, hr])

/-- A normal form for the coproduct carrier. The two distinguished points collect
the prescribed identifications, including the second point when the supremum is unattained. -/
private inductive CoproductPoint {J : Type} (F : J → RankedObj) : Type
  | base
  | second (h : coproductRank F ≠ ⊤)
  | free (j : J) (x : (F j).carrier) (hb : x ≠ (F j).b) (hc : x ≠ (F j).c)

private noncomputable abbrev coproductObj {J : Type} (F : J → RankedObj) : RankedObj where
  rank := coproductRank F
  carrier := CoproductPoint F
  b := .base
  c := if h : coproductRank F ≠ ⊤ then .second h else .base
  hbc h := by simp [h]
  hbc_top h := by simp [h]

private noncomputable def coproductInj {J : Type} (F : J → RankedObj) (j : J) :
    F j ⟶ coproductObj F where
  toFun := by
    classical
    exact fun x ↦ if hb : x = (F j).b then .base
      else if hc : x = (F j).c then
        (if (F j).rank = coproductRank F then (coproductObj F).c else .base)
      else .free j x hb hc
  rank_le := (coproductRank_le_iff F).mp le_rfl j
  map_b := by simp [coproductObj]
  map_c := by
    classical
    change (if hb : (F j).c = (F j).b then CoproductPoint.base
      else if hc : (F j).c = (F j).c then
        (if (F j).rank = coproductRank F then (coproductObj F).c else .base)
      else .free j (F j).c hb hc) =
        if (F j).rank = coproductRank F then (coproductObj F).c else .base
    by_cases h : (F j).c = (F j).b
    · have ht : (F j).rank = ⊤ := by
        by_contra hn
        exact (F j).hbc hn h.symm
      rw [dite_eq_left h]
      by_cases hr : (F j).rank = coproductRank F
      · rw [ite_eq_left hr]
        exact ((coproductObj F).hbc_top (hr.symm.trans ht)).symm
      · rw [ite_eq_right hr]
    · rw [dite_eq_right h, dite_eq_left rfl]

private noncomputable def coproductDesc {J : Type} {F : J → RankedObj} (s : Cofan F) :
    coproductObj F ⟶ s.pt where
  toFun
    | .base => s.pt.b
    | .second _ => if coproductRank F = s.pt.rank then s.pt.c else s.pt.b
    | .free j x _ _ => (s.inj j).toFun x
  rank_le := (coproductRank_le_iff F).mpr (fun j ↦ (s.inj j).rank_le)
  map_b := rfl
  map_c := by
    change _ = if coproductRank F = s.pt.rank then s.pt.c else s.pt.b
    by_cases h : coproductRank F = ⊤
    · have ht : s.pt.rank = ⊤ := top_unique (h ▸
        (coproductRank_le_iff F).mpr (fun j ↦ (s.inj j).rank_le))
      simp [h, ht, s.pt.hbc_top ht]
    · simp [h]

private noncomputable def coproductIsColimit {J : Type} (F : J → RankedObj) :
    IsColimit (Cofan.mk (coproductObj F) (coproductInj F)) := by
  classical
  refine Cofan.IsColimit.mk _ coproductDesc ?_ ?_
  · intro s j
    apply hom_ext
    intro x
    change (coproductDesc s).toFun ((coproductInj F j).toFun x) = (s.inj j).toFun x
    by_cases hb : x = (F j).b
    · subst x
      exact (congrArg (coproductDesc s).toFun (coproductInj F j).map_b).trans
        ((coproductDesc s).map_b.trans (s.inj j).map_b.symm)
    by_cases hc : x = (F j).c
    · subst x
      rw [(coproductInj F j).map_c]
      by_cases hr : (F j).rank = coproductRank F
      · rw [ite_eq_left hr, (coproductDesc s).map_c]
        by_cases he : coproductRank F = s.pt.rank
        · rw [ite_eq_left he]
          exact ((s.inj j).map_c.trans (ite_eq_left (hr.trans he))).symm
        · rw [ite_eq_right he]
          exact ((s.inj j).map_c.trans (ite_eq_right (fun h ↦ he (hr.symm.trans h)))).symm
      · have hlt : (F j).rank < s.pt.rank :=
          (lt_of_le_of_ne (coproductInj F j).rank_le hr).trans_le (coproductDesc s).rank_le
        rw [ite_eq_right hr]
        exact ((s.inj j).map_c.trans (ite_eq_right hlt.ne)).symm
    · simp only [coproductInj, dite_eq_right hb, dite_eq_right hc, coproductDesc]
  · intro s m hm
    apply hom_ext
    intro x
    change CoproductPoint F at x
    cases x with
    | base => exact m.map_b.trans (coproductDesc s).map_b.symm
    | second h =>
      have he : (coproductObj F).c = .second h := by simp [coproductObj, h]
      rw [← he]
      exact m.map_c.trans (coproductDesc s).map_c.symm
    | free j x hb hc =>
      have h := congrArg (fun f : F j ⟶ s.pt ↦ f.toFun x) (hm j)
      change m.toFun ((coproductInj F j).toFun x) = (s.inj j).toFun x at h
      simpa only [coproductInj, dite_eq_right hb, dite_eq_right hc, coproductDesc] using h

private lemma hasCoproduct_rankedObj {J : Type} (F : J → RankedObj) : HasCoproduct F := by
  classical
  by_cases h : Nonempty J
  · exact ⟨_, coproductIsColimit F⟩
  · let : IsEmpty J := not_nonempty_iff.mp h
    let c := Cofan.mk initH (fun j : J ↦ isEmptyElim j : ∀ j, F j ⟶ initH)
    exact ⟨c, Cofan.IsColimit.mk c (fun s ↦ isInitial_initH.to s.pt)
      (fun _ j ↦ isEmptyElim j) (fun s m _ ↦ isInitial_initH.hom_ext m _)⟩

private def coequalizingFunction {X Y : RankedObj} {f g : X ⟶ Y} (s : Cofork f g) :
    Function.Coequalizer f.toFun g.toFun → s.pt.carrier :=
  Function.Coequalizer.desc f.toFun g.toFun s.π.toFun
    (funext fun x ↦ congrArg (fun a : X ⟶ s.pt ↦ a.toFun x) s.condition)

private lemma hasCoequalizer_sameRank {X Y : RankedObj} (f g : X ⟶ Y)
    (h : Y.rank ≠ ⊤ → Function.Coequalizer.mk f.toFun g.toFun Y.b ≠
      Function.Coequalizer.mk f.toFun g.toFun Y.c) : HasCoequalizer f g := by
  let q := Function.Coequalizer.mk f.toFun g.toFun
  let Q : RankedObj :=
    { rank := Y.rank
      carrier := Function.Coequalizer f.toFun g.toFun
      b := q Y.b
      c := q Y.c
      hbc := h
      hbc_top := fun ht ↦ congrArg q (Y.hbc_top ht) }
  let π : Y ⟶ Q :=
    { toFun := q
      rank_le := le_rfl
      map_b := rfl
      map_c := by simp [Q] }
  let c := Cofork.ofπ π (hom_ext (Function.Coequalizer.condition f.toFun g.toFun))
  let desc (s : Cofork f g) : Q ⟶ s.pt :=
    { toFun := coequalizingFunction s
      rank_le := s.π.rank_le
      map_b := s.π.map_b
      map_c := s.π.map_c }
  refine ⟨c, Cofork.IsColimit.mk c desc (fun _ ↦ rfl) ?_⟩
  intro s m hm
  apply hom_ext
  intro x
  obtain ⟨y, rfl⟩ := Function.Coequalizer.mk_surjective f.toFun g.toFun x
  exact congrArg (fun a : Y ⟶ s.pt ↦ a.toFun y) hm

private lemma hasCoequalizer_succRank {X Y : RankedObj} (f g : X ⟶ Y)
    (β : Ordinal.{0}) (hr : Y.rank = ↑β)
    (h : Function.Coequalizer.mk f.toFun g.toFun Y.b =
      Function.Coequalizer.mk f.toFun g.toFun Y.c) : HasCoequalizer f g := by
  classical
  let q := Function.Coequalizer.mk f.toFun g.toFun
  let Q : RankedObj :=
    { rank := ↑(β + 1)
      carrier := Option (Function.Coequalizer f.toFun g.toFun)
      b := some (q Y.b)
      c := none
      hbc := fun _ ↦ Option.some_ne_none _
      hbc_top := fun ht ↦ by cases ht }
  have hrQ : Y.rank < Q.rank := by
    change Y.rank < ((β + 1 : Ordinal.{0}) : WithTop Ordinal.{0})
    rw [hr, WithTop.coe_lt_coe, ← Order.succ_eq_add_one]
    exact Order.lt_succ β
  let π : Y ⟶ Q :=
    { toFun := some ∘ q
      rank_le := hrQ.le
      map_b := rfl
      map_c := by
        rw [ite_eq_right hrQ.ne]
        exact congrArg some h.symm }
  let c := Cofork.ofπ π (hom_ext (fun x ↦
    congrArg some (Function.Coequalizer.condition f.toFun g.toFun x)))
  let desc (s : Cofork f g) : Q ⟶ s.pt :=
    { toFun
        | none => if Q.rank = s.pt.rank then s.pt.c else s.pt.b
        | some x => coequalizingFunction s x
      rank_le := by
        have hlt : Y.rank < s.pt.rank := by
          refine lt_of_le_of_ne s.π.rank_le (fun he ↦ ?_)
          have hbc : s.π.toFun Y.b = s.π.toFun Y.c := congrArg (coequalizingFunction s) h
          have hn : s.pt.rank ≠ ⊤ := by rw [← he, hr]; exact WithTop.coe_ne_top
          exact s.pt.hbc hn (s.π.map_b.symm.trans
            (hbc.trans (s.π.map_c.trans (ite_eq_left he))))
        rw [hr] at hlt
        change ((β + 1 : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ s.pt.rank
        generalize s.pt.rank = r at hlt ⊢
        cases r using WithTop.recTopCoe with
        | top => exact le_top
        | coe a =>
          rw [WithTop.coe_le_coe, ← Order.succ_eq_add_one, Order.succ_le_iff]
          exact WithTop.coe_lt_coe.mp hlt
      map_b := s.π.map_b
      map_c := rfl }
  refine ⟨c, Cofork.IsColimit.mk c desc (fun _ ↦ rfl) ?_⟩
  intro s m hm
  apply hom_ext
  intro x
  change Option (Function.Coequalizer f.toFun g.toFun) at x
  cases x with
  | none => exact m.map_c.trans (desc s).map_c.symm
  | some x =>
    obtain ⟨y, rfl⟩ := Function.Coequalizer.mk_surjective f.toFun g.toFun x
    exact congrArg (fun a : Y ⟶ s.pt ↦ a.toFun y) hm

private lemma hasCoequalizer_rankedObj {X Y : RankedObj} (f g : X ⟶ Y) :
    HasCoequalizer f g := by
  classical
  by_cases ht : Y.rank = ⊤
  · exact hasCoequalizer_sameRank f g (fun hn ↦ (hn ht).elim)
  by_cases h : Function.Coequalizer.mk f.toFun g.toFun Y.b =
      Function.Coequalizer.mk f.toFun g.toFun Y.c
  · obtain ⟨β, hβ⟩ := WithTop.ne_top_iff_exists.mp ht
    exact hasCoequalizer_succRank f g β hβ.symm h
  · exact hasCoequalizer_sameRank f g (fun _ ↦ h)

/-- Small coproducts and coequalizers give all small colimits. -/
instance hasColimits_rankedObj : HasColimitsOfSize.{0, 0} RankedObj := by
  let : HasCoproducts.{0} RankedObj := fun J ↦
    { has_colimit := fun F ↦ by
        let : HasCoproduct (F.obj ∘ Discrete.mk) := hasCoproduct_rankedObj _
        exact hasColimit_of_iso (Discrete.natIsoFunctor (F := F)) }
  let : ∀ {X Y : RankedObj} {f g : X ⟶ Y}, HasCoequalizer f g :=
    fun {X Y f g} ↦ hasCoequalizer_rankedObj f g
  let : HasCoequalizers RankedObj := hasCoequalizers_of_hasColimit_parallelPair RankedObj
  exact has_colimits_of_hasCoequalizers_and_coproducts

private def carrierFunctor : RankedObj ⥤ Type where
  obj := RankedObj.carrier
  map f := ↾f.toFun
  map_id _ := rfl
  map_comp _ _ := rfl

private noncomputable def genPointIso : coyoneda.obj (Opposite.op genG) ≅ carrierFunctor :=
  NatIso.ofComponents
    (fun Y ↦ (show (genG ⟶ Y) ≃ Y.carrier from
      { toFun := genPoint
        invFun := fromGen Y
        left_inv := fun f ↦ genPoint_injective Y (genPoint_fromGen Y (genPoint f))
        right_inv := genPoint_fromGen Y }).toIso)
    (fun _ ↦ rfl)

/-- In a directed diagram of monos the common rank and both points descend
to the ordinary colimit of carriers. -/
lemma isFinitelyGenerated_genG : IsFinitelyGeneratedObject.{0} genG := by
  classical
  intro I _ _ _ D hD
  let i₀ : I := Classical.choice inferInstance
  have rank_map {i j : I} (f : i ⟶ j) : (D.obj i).rank = (D.obj j).rank := by
    have : Mono (D.map f) := hD f
    exact rank_eq_of_mono (D.map f)
  have rank_const (i : I) : (D.obj i).rank = (D.obj i₀).rank := by
    obtain ⟨k, hik, h₀k⟩ := exists_ge_ge i i₀
    exact (rank_map (homOfLE hik)).trans (rank_map (homOfLE h₀k)).symm
  let F := D ⋙ carrierFunctor
  let u (i : I) : (D.obj i).carrier → F.ColimitType := F.ιColimitType i
  have map_c {i j : I} (f : i ⟶ j) : (D.map f).toFun (D.obj i).c = (D.obj j).c :=
    (D.map f).map_c.trans (ite_eq_left (rank_map f))
  have base_eq (i : I) : u i (D.obj i).b = u i₀ (D.obj i₀).b := by
    obtain ⟨k, hik, h₀k⟩ := exists_ge_ge i i₀
    apply (F.ιColimitType_eq_iff_of_isFiltered _ _).mpr
    exact ⟨k, homOfLE hik, homOfLE h₀k,
      (D.map (homOfLE hik)).map_b.trans (D.map (homOfLE h₀k)).map_b.symm⟩
  have second_eq (i : I) : u i (D.obj i).c = u i₀ (D.obj i₀).c := by
    obtain ⟨k, hik, h₀k⟩ := exists_ge_ge i i₀
    apply (F.ιColimitType_eq_iff_of_isFiltered _ _).mpr
    exact ⟨k, homOfLE hik, homOfLE h₀k, (map_c (homOfLE hik)).trans (map_c (homOfLE h₀k)).symm⟩
  let L : RankedObj :=
    { rank := (D.obj i₀).rank
      carrier := F.ColimitType
      b := u i₀ (D.obj i₀).b
      c := u i₀ (D.obj i₀).c
      hbc := by
        intro ht h
        obtain ⟨j, f, hf⟩ := (F.ιColimitType_eq_iff_of_isFiltered' _ _).mp h
        exact (D.obj i₀).hbc ht ((mono_iff_injective (D.map f)).mp (hD f) hf)
      hbc_top := fun ht ↦ congrArg (u i₀) ((D.obj i₀).hbc_top ht) }
  let leg (i : I) : D.obj i ⟶ L :=
    { toFun := u i
      rank_le := (rank_const i).le
      map_b := base_eq i
      map_c := (second_eq i).trans (ite_eq_left (rank_const i)).symm }
  let c : Cocone D :=
    { pt := L
      ι :=
        { app := leg
          naturality := by
            intro i j f
            exact hom_ext (F.ιColimitType_map f) } }
  let underlyingColimit := Types.TypeMax.colimitCoconeIsColimit F
  let desc (s : Cocone D) : L ⟶ s.pt :=
    { toFun := underlyingColimit.desc (carrierFunctor.mapCocone s)
      rank_le := (s.ι.app i₀).rank_le
      map_b := by
        have h := underlyingColimit.fac (carrierFunctor.mapCocone s) i₀
        exact (ConcreteCategory.congr_hom h (D.obj i₀).b).trans (s.ι.app i₀).map_b
      map_c := by
        have h := underlyingColimit.fac (carrierFunctor.mapCocone s) i₀
        exact (ConcreteCategory.congr_hom h (D.obj i₀).c).trans (s.ι.app i₀).map_c }
  have hc : IsColimit c :=
    { desc := desc
      fac := fun s i ↦ hom_ext
        (ConcreteCategory.congr_hom (underlyingColimit.fac (carrierFunctor.mapCocone s) i))
      uniq := by
        intro s m hm
        apply hom_ext
        intro x
        obtain ⟨i, y, rfl⟩ := F.ιColimitType_jointly_surjective x
        have h := congrArg (fun a : D.obj i ⟶ s.pt ↦ a.toFun y) (hm i)
        exact h.trans (ConcreteCategory.congr_hom
          (underlyingColimit.fac (carrierFunctor.mapCocone s) i) y).symm }
  let : PreservesColimit D carrierFunctor :=
    preservesColimit_of_preserves_colimit_cocone hc
      (underlyingColimit : IsColimit (carrierFunctor.mapCocone c))
  exact preservesColimit_of_natIso D genPointIso.symm

/-- Each ordinal-rank two-point object is a strong quotient of the initial object. -/
lemma strongEpi_quotMap (α : Ordinal.{0}) : StrongEpi (quotMap α) := by
  let : Epi (quotMap α) := ⟨fun g h _ ↦ objX_hom_unique g h⟩
  apply StrongEpi.mk'
  intro C D m hm u v sq
  let d : objX α ⟶ C := fromObjX α C ((rank_eq_of_mono m).symm ▸ v.rank_le)
  exact CommSq.HasLift.mk' ⟨d, isInitial_initH.hom_ext _ _, objX_hom_unique _ _⟩

lemma not_iso_objX {α β : Ordinal.{0}} (h : α ≠ β) : IsEmpty (objX α ≅ objX β) :=
  ⟨fun e ↦ h (WithTop.coe_injective (rank_eq_of_mono e.hom))⟩

/-- An essentially small family misses arbitrarily high ordinal ranks. -/
lemma not_isDense_of_essentiallySmall (S : ObjectProperty RankedObj)
    (hS : S.EssentiallySmall.{0}) : ¬ S.ι.IsDense := by
  classical
  intro hDense
  obtain ⟨Q, hQ, hSQ⟩ := hS.exists_small_le'
  obtain ⟨J, F, rfl⟩ := ObjectProperty.Small.exists_eq_ofObj.{0} Q
  let ranks (j : J) := (F j).rank.untopD 0
  let α := ⨆ j, ranks j + 1
  let β := α + 1
  have hαβ : α < β := by simp [β, ← Order.succ_eq_add_one]
  have hbound {X : RankedObj} (hX : S X) (ht : X.rank ≠ ⊤) :
      X.rank < (α : WithTop Ordinal.{0}) := by
    obtain ⟨Y, hY, ⟨e⟩⟩ := hSQ X hX
    obtain ⟨j⟩ := hY
    have hr := rank_eq_of_mono e.hom
    rw [hr]
    obtain ⟨r, he⟩ := WithTop.ne_top_iff_exists.mp (hr ▸ ht)
    rw [← he]
    exact WithTop.coe_lt_coe.mpr (by
      have hj := Ordinal.lt_iSup_add_one ranks j
      change (F j).rank.untopD 0 < α at hj
      simpa only [← he, WithTop.untopD_coe] using hj)
  let leg (A : CostructuredArrow S.ι (objX β)) : A.left.obj ⟶ objX α := by
    have ht : A.left.obj.rank ≠ ⊤ := by
      intro ht
      have h : A.left.obj.rank ≤ (β : WithTop Ordinal.{0}) := A.hom.rank_le
      rw [ht] at h
      exact WithTop.coe_ne_top (top_unique h)
    have ha := hbound A.left.2 ht
    have hb := ha.trans (WithTop.coe_lt_coe.mpr hαβ)
    exact
      { toFun := A.hom.toFun
        rank_le := ha.le
        map_b := A.hom.map_b
        map_c := (A.hom.map_c.trans (ite_eq_right hb.ne)).trans (ite_eq_right ha.ne).symm }
  let c : Cocone (CostructuredArrow.proj S.ι (objX β) ⋙ S.ι) :=
    { pt := objX α
      ι :=
        { app := leg
          naturality := by
            intro A B f
            change S.ι.map f.left ≫ leg B = leg A ≫ 𝟙 (objX α)
            rw [Category.comp_id]
            exact hom_ext (fun x ↦
              congrArg (fun a : A.left.obj ⟶ objX β ↦ a.toFun x) (CostructuredArrow.w f)) } }
  let d : objX β ⟶ objX α := (S.ι.denseAt (objX β)).desc c
  exact hαβ.not_ge (WithTop.coe_le_coe.mp d.rank_le)

lemma not_isAccessible_rankedObj : ¬ IsAccessibleCategory.{0} RankedObj := by
  intro h
  obtain ⟨κ, hκ, hacc⟩ := IsAccessibleCategory.exists_cardinal.{0} RankedObj
  exact not_isDense_of_essentiallySmall (isCardinalPresentable RankedObj κ)
    inferInstance inferInstance

lemma not_isLocallyPresentable_rankedObj : ¬ IsLocallyPresentable.{0} RankedObj := by
  intro h
  exact not_isAccessible_rankedObj inferInstance

/-- Main theorem matching `LPAC.Challenges.Problem03.problem03_main`. -/
theorem problem03_main :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : HasColimitsOfSize.{0, 0} C) (G : C),
      (ObjectProperty.singleton G).IsStrongGenerator ∧
      IsFinitelyGeneratedObject.{0} G ∧
      (∃ (H : C) (_ : IsInitial H) (X : Ordinal.{0} → C) (q : ∀ α, H ⟶ X α),
        (∀ α, StrongEpi (q α)) ∧ (∀ α β, α ≠ β → IsEmpty (X α ≅ X β))) ∧
      (∀ (S : ObjectProperty C), S.EssentiallySmall.{0} → ¬ S.ι.IsDense) ∧
      ¬ IsLocallyPresentable.{0} C ∧
      ¬ IsAccessibleCategory.{0} C :=
  ⟨RankedObj, inferInstance, inferInstance, genG,
    isStrongGenerator_genG, isFinitelyGenerated_genG,
    ⟨initH, isInitial_initH, objX, quotMap, strongEpi_quotMap, fun _ _ h ↦ not_iso_objX h⟩,
    not_isDense_of_essentiallySmall,
    not_isLocallyPresentable_rankedObj,
    not_isAccessible_rankedObj⟩

end LPAC.Problem03
