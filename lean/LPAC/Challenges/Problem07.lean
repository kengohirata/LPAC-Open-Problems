import LPAC.Defs.Problem07

open Cardinal LPAC.Defs

namespace LPAC.Problem07

/-- Problem VII of Adámek–Rosický (`Theorem VII.1.1` & `Theorem VII.4.1` in
`latex/chapters/07.tex`):
1. Exact set-theoretic characterization: `P7 ↔ StarPrinciple`.
2. Almost strongly compact upper bound: `ASC_infty → P7`.
3. Measurable-cardinal lower bound: `P7 → ∀ ρ, ℵ₀ ≤ ρ → ∃ κ, ρ < κ ∧ IsMeasurableCardinal κ`. -/
theorem problem07_main :
    (P7 ↔ StarPrinciple) ∧
    (ASC_infty → P7) ∧
    (P7 → ∀ ρ : Cardinal.{0}, ℵ₀ ≤ ρ → ∃ κ : Cardinal.{0}, ρ < κ ∧ IsMeasurableCardinal κ) := by
  sorry

end LPAC.Problem07
