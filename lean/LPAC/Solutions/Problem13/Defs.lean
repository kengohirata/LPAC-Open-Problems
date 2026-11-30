import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape
import Mathlib.CategoryTheory.ObjectProperty.IsClosedUnderCardinalFilteredColimits
import Mathlib.Order.Filter.Basic
import Mathlib.SetTheory.Cardinal.Order
import LPAC.Defs.InfinitaryLogic

open CategoryTheory CategoryTheory.Limits Cardinal LPAC.Defs

namespace LPAC.Problem13

/-!
# Shared constructions for Problem XIII (`Theorem XIII.1.2`)

Defines small `χ`-shapes, `κ`-complete proper filters, partial-section reduced products of
presheaves, and `Σ_A⁺`-subalgebras of powers `A^J`.
-/

/-- A small shape of length `< χ` in `G`, living in `Type 0`. -/
abbrev Shape (G : Type 0) (χ : Cardinal.{0}) : Type 0 :=
  {p : Σ (S : Set χ.out), (S → G) // Cardinal.mk p.1 < χ}

/-- Tuples in a presheaf `P` of shape `s`. -/
abbrev PresheafTuple {G : Type 0} [SmallCategory G] {χ : Cardinal.{0}}
    (P : Gᵒᵖ ⥤ Type 0) (s : Shape G χ) : Type 0 :=
  ∀ k : s.1.1, P.obj (Opposite.op (s.1.2 k))

/-- A filter `F` on `I` is `κ`-complete if it is closed under `< κ`-sized intersections. -/
def IsFilterComplete {I : Type 0} (κ : Cardinal.{0}) (F : Filter I) : Prop :=
  ∀ (ι : Type 0), Cardinal.mk ι < κ → ∀ (A : ι → Set I), (∀ i, A i ∈ F) → (⋂ i, A i) ∈ F

/-- Partial section of a family of types `X : I → Type 0` over a filter `F`. -/
structure FilterPartialSection {I : Type 0} (F : Filter I) (X : I → Type 0) : Type 0 where
  dom : Set I
  dom_mem : dom ∈ F
  val : ∀ i : dom, X i.1

/-- Equivalence relation on partial sections: agreement on a set in `F`. -/
def filterPartialSectionSetoid {I : Type 0} (F : Filter I) (X : I → Type 0) :
    Setoid (FilterPartialSection F X) where
  r s t := {i : I | ∃ (hs : i ∈ s.dom) (ht : i ∈ t.dom), s.val ⟨i, hs⟩ = t.val ⟨i, ht⟩} ∈ F
  iseqv :=
    { refl := fun s ↦ Filter.mem_of_superset s.dom_mem (fun _ hi ↦ ⟨hi, hi, rfl⟩)
      symm := fun {s t} h ↦ Filter.mem_of_superset h (fun _ ⟨hs, ht, heq⟩ ↦ ⟨ht, hs, heq.symm⟩)
      trans := fun {s t u} hst htu ↦
        Filter.mem_of_superset (Filter.inter_mem hst htu)
          (fun _ ⟨⟨hs, ht, h₁⟩, ⟨ht', hu, h₂⟩⟩ ↦ ⟨hs, hu, h₁.trans h₂⟩) }

/-- Partial-section reduced product of a family of types modulo a filter `F`. -/
def ReducedProdType {I : Type 0} (F : Filter I) (X : I → Type 0) : Type 0 :=
  Quotient (filterPartialSectionSetoid F X)

/-- Sortwise partial-section reduced product of a family of presheaves `A : I → (Gᵒᵖ ⥤ Type 0)`
modulo a filter `F`. -/
def reducedProdPresheaf {G : Type 0} [SmallCategory G] {I : Type 0} (F : Filter I)
    (A : I → (Gᵒᵖ ⥤ Type 0)) : Gᵒᵖ ⥤ Type 0 where
  obj g := ReducedProdType F (fun i ↦ (A i).obj g)
  map {g h} f := TypeCat.ofHom (Quotient.lift
    (fun (s : FilterPartialSection F (fun i ↦ (A i).obj g)) ↦
      Quotient.mk (filterPartialSectionSetoid F (fun i ↦ (A i).obj h))
        ⟨s.dom, s.dom_mem, fun i ↦ (A i.1).map f (s.val i)⟩)
    (fun s t hst ↦ Quotient.sound <|
      Filter.mem_of_superset hst fun _ ⟨hs, ht, heq⟩ ↦ ⟨hs, ht, congrArg _ heq⟩))
  map_id g := by
    ext x
    refine Quotient.inductionOn x fun s ↦ Quotient.sound ?_
    refine Filter.mem_of_superset s.dom_mem fun i hi ↦ ⟨hi, hi, ?_⟩
    simp
  map_comp f₁ f₂ := by
    ext x
    refine Quotient.inductionOn x fun s ↦ Quotient.sound ?_
    refine Filter.mem_of_superset s.dom_mem fun i hi ↦ ⟨hi, hi, ?_⟩
    simp

/-- Componentwise power presheaf `A^J`. -/
def powerPresheaf {G : Type 0} [SmallCategory G]
    (A : Gᵒᵖ ⥤ Type 0) (J : Type 0) : Gᵒᵖ ⥤ Type 0 where
  obj g := J → A.obj g
  map f := TypeCat.ofHom (fun x j ↦ A.map f (x j))
  map_id _ := by ext x j; simp
  map_comp _ _ := by ext x j; simp

/-- A `Σ_A⁺`-subalgebra of `(A^+)^J`: a sortwise subset `carrier g ⊆ (J → A(g))` closed under
every `< χ`-ary operation `f : PresheafTuple A s → A(g')` applied coordinatewise. -/
structure AllOpSubalgebra {G : Type 0} [SmallCategory G]
    (A : Gᵒᵖ ⥤ Type 0) (χ : Cardinal.{0}) (J : Type 0) : Type 0 where
  carrier : ∀ g : G, Set (J → A.obj (Opposite.op g))
  closed_op : ∀ (s : Shape G χ) (g' : G)
    (f : PresheafTuple A s → A.obj (Opposite.op g'))
    (h : ∀ k : s.1.1, J → A.obj (Opposite.op (s.1.2 k))),
    (∀ k, h k ∈ carrier (s.1.2 k)) →
    (fun j ↦ f (fun k ↦ h k j)) ∈ carrier g'

/-- Restriction of a `Σ_A⁺`-subalgebra `H ⊆ (A^+)^J` to a presheaf `H|_G : Gᵒᵖ ⥤ Type 0`. -/
def AllOpSubalgebra.toPresheaf {G : Type 0} [SmallCategory G]
    {A : Gᵒᵖ ⥤ Type 0} {χ : Cardinal.{0}} [Fact χ.IsRegular] {J : Type 0}
    (H : AllOpSubalgebra A χ J) : Gᵒᵖ ⥤ Type 0 where
  obj g := H.carrier g.unop
  map {g h} p := TypeCat.ofHom fun x ↦
    ⟨fun j ↦ A.map p (x.1 j), by
      have h1 : (1 : Cardinal.{0}) < χ :=
        Cardinal.one_lt_aleph0.trans_le (Fact.out : χ.IsRegular).aleph0_le
      have hne : Nonempty χ.out := by
        rw [← Cardinal.mk_ne_zero_iff, Cardinal.mk_out]
        exact ne_of_gt (lt_of_lt_of_le (zero_lt_one : (0 : Cardinal.{0}) < 1) h1.le)
      let x₀ : χ.out := Classical.arbitrary χ.out
      let s : Shape G χ := ⟨⟨{x₀}, fun _ ↦ g.unop⟩, by simpa using h1⟩
      have hcl := H.closed_op s h.unop
        (fun tup ↦ A.map p (tup ⟨x₀, Set.mem_singleton x₀⟩))
        (fun _ ↦ x.1)
        (fun _ ↦ x.2)
      exact hcl⟩
  map_id _ := by ext x j; simp
  map_comp _ _ := by ext x j; simp

end LPAC.Problem13
