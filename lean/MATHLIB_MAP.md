# Mathlib v4.36.0 API Map for LPAC Open Problems

This file documents the exact official Mathlib definitions and theorems used in `LPAC/Challenges/` and `LPAC/Solutions/`. Always prefer these official Mathlib definitions over custom duplicates.

## 1. Locally Presentable & Accessible Categories
- `Mathlib.CategoryTheory.Presentable.LocallyPresentable`
  - `CategoryTheory.IsCardinalLocallyPresentable C κ`
  - `CategoryTheory.IsCardinalAccessibleCategory C κ`
  - `CategoryTheory.IsLocallyFinitelyPresentable C` (`= IsCardinalLocallyPresentable C ℵ₀`)
  - `CategoryTheory.IsFinitelyAccessibleCategory C` (`= IsCardinalAccessibleCategory C ℵ₀`)
  - `CategoryTheory.IsLocallyPresentable C`
  - `CategoryTheory.IsAccessibleCategory C`
- `Mathlib.CategoryTheory.Presentable.Finite`
  - `CategoryTheory.IsFinitelyPresentable X` (`= IsCardinalPresentable X ℵ₀`)
  - `CategoryTheory.ObjectProperty.isFinitelyPresentable C`
  - `CategoryTheory.isFinitelyPresentable_iff_preservesFilteredColimitsOfSize`
  - `CategoryTheory.HasCardinalFilteredColimits_iff_hasFilteredColimitsOfSize`
- `Mathlib.CategoryTheory.Presentable.CardinalFilteredPresentation`
  - `CategoryTheory.HasCardinalFilteredGenerator C κ`
  - `CategoryTheory.ObjectProperty.IsCardinalFilteredGenerator`
- `Mathlib.CategoryTheory.Presentable.Dense`
  - `CategoryTheory.IsCardinalAccessibleCategory`: `(isCardinalPresentable C κ).ι.IsDense`
  - `CategoryTheory.IsFinitelyAccessibleCategory`: `(ObjectProperty.isFinitelyPresentable C).ι.IsDense`
- `Mathlib.CategoryTheory.Presentable.Directed`
  - `CategoryTheory.IsFiltered.exists_directed` (Deligne's theorem: final functor from a directed poset into any small filtered category)
  - `CategoryTheory.IsCardinalFiltered.exists_cardinal_directed`

## 2. Pure Morphisms & Regular / Strong Morphisms
- `Mathlib.CategoryTheory.Presentable.CardinalPure`
  - `CategoryTheory.IsCardinalPure κ f` (exact Adámek–Rosický definition: lifting against `t : X' ⟶ Y'` between `κ`-presentable objects)
  - `CategoryTheory.isCardinalPure C κ`
  - `CategoryTheory.IsCardinalPure.mono` (AR Prop 2.29)
- `Mathlib.CategoryTheory.Limits.Shapes.RegularMono`
  - `CategoryTheory.RegularMono f` (data) / `CategoryTheory.IsRegularMono f` (`Prop`-valued class)
  - `CategoryTheory.RegularEpi f` / `CategoryTheory.IsRegularEpi f`
- `Mathlib.CategoryTheory.Limits.Shapes.StrongEpi`
  - `CategoryTheory.StrongEpi f`

## 3. Generators
- `Mathlib.CategoryTheory.Generator.StrongGenerator`
  - `CategoryTheory.ObjectProperty.IsStrongGenerator P`
  - `CategoryTheory.ObjectProperty.isStrongGenerator_iff`
- `Mathlib.CategoryTheory.Generator.Basic`
  - `CategoryTheory.ObjectProperty.IsSeparating P`

## 4. Orthogonality / Local & Colocal Classes & Limit/Colimit Closure
- `Mathlib.CategoryTheory.ObjectProperty.Local`
  - `CategoryTheory.MorphismProperty.isLocal W` ($W^\perp$, right orthogonality class)
  - `CategoryTheory.MorphismProperty.isColocal W` (${}^\perp W$, left orthogonality / co-orthogonality class)
- `Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape`
  - `CategoryTheory.ObjectProperty.IsClosedUnderLimitsOfShape P J`
- `Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape`
  - `CategoryTheory.ObjectProperty.IsClosedUnderColimitsOfShape P J`
- `Mathlib.CategoryTheory.Presentable.OrthogonalReflection`
  - `MorphismProperty.isRightAdjoint_ι_isLocal`, `MorphismProperty.isLocallyPresentable_isLocal`

## 5. Custom Definitions Needed in `LPAC/Defs/` (Keep Minimal!)
Only concepts genuinely absent from Mathlib go into `LPAC/Defs/`, each short, elementary, and independently auditable:
1. `LPAC/Defs/Injectivity.lean`: `IsInjectiveWithRespectTo` / `MorphismProperty.isInjective` (injectivity classes in a category, i.e., existence — without uniqueness — of extensions along `u : A ⟶ B`, used in Problem VIII(a)).
2. `LPAC/Defs/GeneratedObject.lean`: `IsFinitelyGeneratedObject` / `IsCardinalGeneratedObject` ($\Hom(G, -)$ preserves ($\lambda$-)directed colimits of monomorphisms, used in Problem III).
3. `LPAC/Defs/Sketch.lean`: Finitary sketches and their category of `Type`-valued models (used in Problem XV).
4. `LPAC/Defs/Measurable.lean`: Uncountable measurable cardinals / countably complete nonprincipal ultrafilters (used in Problems XV and I/II).
