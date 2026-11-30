import LPAC.Solutions.Problem13.RankedTypes
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Types.Equalizers
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Presentable.Directed
import Mathlib.Order.Filter.AtTopBot.Basic

open CategoryTheory CategoryTheory.Limits Cardinal LPAC.Defs

namespace LPAC.Problem13

/-- Stage 4 (`Proposition XIII.6.1` in `latex/chapters/13.tex`):
If `D` is closed under all small limits and under all proper `κ`-complete reduced products
for a regular cardinal `κ`, then `D` is closed under all `κ`-filtered colimits in `Gᵒᵖ ⥤ Type 0`.
(Prove first for `κ`-directed posets via the equalizer diagram `B ↪ R ⇉ Q`, then lift to
arbitrary `κ`-filtered categories using `IsCardinalFiltered.exists_cardinal_directed`.) -/
theorem isClosedUnderCardinalFilteredColimits_of_reducedProd
    (G : Type 0) [SmallCategory G]
    (D : ObjectProperty (Gᵒᵖ ⥤ Type 0))
    [D.IsClosedUnderIsomorphisms]
    (hB1 : ∀ (J : Type 0) [SmallCategory J], D.IsClosedUnderLimitsOfShape J)
    (κ : Cardinal.{0}) [Fact κ.IsRegular]
    (hRP : ∀ (I : Type 0) [Nonempty I] (A : I → (Gᵒᵖ ⥤ Type 0)),
      (∀ i, D (A i)) →
      ∀ (F : Filter I) [F.NeBot],
        IsFilterComplete κ F →
        D (reducedProdPresheaf F A)) :
    D.IsClosedUnderCardinalFilteredColimits κ := by
  classical
  refine ⟨fun J _ _ ↦ ⟨?_⟩⟩
  rintro B ⟨colim⟩
  obtain ⟨I, _, _, Φ, _⟩ := IsCardinalFiltered.exists_cardinal_directed J κ
  let cJ := colim.toColimitPresentation.cocone
  let diag := Φ ⋙ colim.diag
  let c : Cocone diag := cJ.whisker Φ
  have hc : IsColimit c := (Functor.Final.isColimitWhiskerEquiv Φ cJ).symm colim.isColimit
  have hdiag (i : I) : D (diag.obj i) := colim.prop_diag_obj (Φ.obj i)

  -- A common upper bound of the tail witnesses gives a tail in the intersection.
  have : IsFiltered I := isFiltered_of_isCardinalFiltered I κ
  have : Nonempty I := IsFiltered.nonempty
  have : IsDirectedOrder I := IsFiltered.isDirectedOrder I
  let F : Filter I := Filter.atTop
  have : F.NeBot := Filter.atTop_neBot
  have htail (i : I) : Set.Ici i ∈ F :=
    Filter.mem_atTop_sets.mpr ⟨i, fun _ hij ↦ hij⟩
  have hF : IsFilterComplete κ F := by
    intro ι hι A hA
    choose a ha using fun t ↦ Filter.mem_atTop_sets.mp (hA t)
    have hsmall : HasCardinalLT ι κ := (hasCardinalLT_iff_cardinal_mk_lt ι κ).2 hι
    obtain ⟨i, ⟨hi⟩⟩ := IsCardinalFiltered.exists_max a hsmall
    exact Filter.mem_atTop_sets.mpr ⟨i, fun j hij ↦
      Set.mem_iInter.mpr fun t ↦ ha t j ((leOfHom (hi t)).trans hij)⟩
  let R := reducedProdPresheaf F (fun i ↦ diag.obj i)
  let Q := reducedProdPresheaf F (fun _ ↦ R)
  have hR : D R := hRP I _ hdiag F hF
  have hQ : D Q := hRP I _ (fun _ ↦ hR) F hF

  -- The cocone into R sends each element to its images on the corresponding tail.
  let tail (i : I) (g : Gᵒᵖ) (x : (diag.obj i).obj g) :
      FilterPartialSection F (fun j ↦ (diag.obj j).obj g) :=
    ⟨Set.Ici i, htail i, fun j ↦ (diag.map (homOfLE j.2)).app g x⟩
  let cR : Cocone diag :=
    { pt := R
      ι.app i :=
        { app g := TypeCat.ofHom fun x ↦ Quotient.mk _ (tail i g x)
          naturality g h f := by
            ext x
            apply Quotient.sound
            refine Filter.mem_of_superset (htail i) fun j hj ↦ ⟨hj, hj, ?_⟩
            exact congrArg (fun m ↦ m x) ((diag.map (homOfLE hj)).naturality f) }
      ι.naturality i j f := by
        ext g x
        apply Quotient.sound
        refine Filter.mem_of_superset (htail j) fun k hk ↦
          ⟨hk, (leOfHom f).trans hk, ?_⟩
        exact congrArg (fun m : diag.obj i ⟶ diag.obj k ↦ m.app g x)
          (diag.map_comp f (homOfLE hk)).symm }
  let e : c.pt ⟶ R := hc.desc cR
  have he (i : I) : c.ι.app i ≫ e = cR.ι.app i := hc.fac cR i
  have he_app (i : I) (g : Gᵒᵖ) (x : (diag.obj i).obj g) :
      e.app g ((c.ι.app i).app g x) = Quotient.mk _ (tail i g x) :=
    congrArg (fun m : diag.obj i ⟶ R ↦ m.app g x) (he i)

  -- Compare the constant class with the class obtained by applying the cocone legs.
  let constSection (g : Gᵒᵖ) (r : R.obj g) : FilterPartialSection F (fun _ ↦ R.obj g) :=
    ⟨Set.univ, Filter.univ_mem, fun _ ↦ r⟩
  let evalSection (g : Gᵒᵖ) (s : FilterPartialSection F (fun i ↦ (diag.obj i).obj g)) :
      FilterPartialSection F (fun _ ↦ R.obj g) :=
    ⟨s.dom, s.dom_mem, fun i ↦ e.app g ((c.ι.app i.1).app g (s.val i))⟩
  let p : R ⟶ Q :=
    { app g := TypeCat.ofHom fun r ↦ Quotient.mk _ (constSection g r)
      naturality g h f := by
        ext r
        rfl }
  let q : R ⟶ Q :=
    { app g := TypeCat.ofHom (Quotient.lift
        (fun s ↦ Quotient.mk _ (evalSection g s))
        (fun s t hst ↦ Quotient.sound <|
          Filter.mem_of_superset hst fun i ⟨hs, ht, heq⟩ ↦
            ⟨hs, ht, congrArg (fun x ↦ e.app g ((c.ι.app i).app g x)) heq⟩))
      naturality g h f := by
        ext r
        refine Quotient.inductionOn r fun s ↦ Quotient.sound ?_
        refine Filter.mem_of_superset s.dom_mem fun i hi ↦ ⟨hi, hi, ?_⟩
        exact congrArg (fun m ↦ m (s.val ⟨i, hi⟩)) ((c.ι.app i ≫ e).naturality f) }
  have heq : e ≫ p = e ≫ q := by
    apply hc.hom_ext
    intro j
    ext g x
    change p.app g (e.app g ((c.ι.app j).app g x)) =
      q.app g (e.app g ((c.ι.app j).app g x))
    rw [he_app]
    apply Quotient.sound
    refine Filter.mem_of_superset (htail j) fun i hi ↦ ⟨Set.mem_univ i, hi, ?_⟩
    change Quotient.mk _ (tail j g x) =
      e.app g ((c.ι.app i).app g ((diag.map (homOfLE hi)).app g x))
    rw [← he_app j g x]
    exact congrArg (fun m : diag.obj j ⟶ c.pt ↦ e.app g (m.app g x))
      (c.w (homOfLE hi)).symm

  -- Equality of two tail classes gives equality at a common stage of the diagram.
  have hinj (g : Gᵒᵖ) : Function.Injective (e.app g) := by
    let ev := (evaluation Gᵒᵖ (Type 0)).obj g
    have hcg : IsColimit (ev.mapCocone c) := isColimitOfPreserves ev hc
    intro x y hxy
    obtain ⟨i, a, rfl⟩ := Types.jointly_surjective_of_isColimit hcg x
    obtain ⟨j, b, rfl⟩ := Types.jointly_surjective_of_isColimit hcg y
    change e.app g ((c.ι.app i).app g a) = e.app g ((c.ι.app j).app g b) at hxy
    rw [he_app, he_app] at hxy
    obtain ⟨k, hi, hj, hab⟩ := Filter.nonempty_of_mem (Quotient.exact hxy)
    exact (Types.FilteredColimit.isColimit_eq_iff _ hcg).2
      ⟨k, homOfLE hi, homOfLE hj, hab⟩

  have hrange (g : Gᵒᵖ) : Set.range (e.app g) = {r | p.app g r = q.app g r} := by
    ext r
    constructor
    · rintro ⟨x, rfl⟩
      exact congrArg (fun m : c.pt ⟶ Q ↦ m.app g x) heq
    · change p.app g r = q.app g r → r ∈ Set.range (e.app g)
      refine Quotient.inductionOn r fun s hr ↦ ?_
      change Quotient.mk _ (constSection g (Quotient.mk _ s)) =
        Quotient.mk _ (evalSection g s) at hr
      obtain ⟨i, _, hi, h⟩ := Filter.nonempty_of_mem (Quotient.exact hr)
      exact ⟨(c.ι.app i).app g (s.val ⟨i, hi⟩), h.symm⟩
  have hlim : IsLimit (Fork.ofι e heq) := by
    refine evaluationJointlyReflectsLimits _ fun g ↦ ?_
    refine (isLimitMapConeForkEquiv ((evaluation Gᵒᵖ (Type 0)).obj g) heq).symm ?_
    apply Types.typeEqualizerOfUnique
    intro r
    change p.app g r = q.app g r → ∃! x, e.app g x = r
    intro hr
    apply (hinj g).existsUnique_iff_exists.mpr
    show r ∈ Set.range (e.app g)
    rw [hrange]
    exact hr
  have := hB1 WalkingParallelPair
  exact D.prop_of_isLimit hlim (fun | .zero => hR | .one => hQ)

end LPAC.Problem13
