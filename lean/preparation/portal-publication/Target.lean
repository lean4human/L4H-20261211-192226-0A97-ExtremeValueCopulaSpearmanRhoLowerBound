import Mathlib

open MeasureTheory Set

def wishpool_target_prop : Prop :=
  ∀ μ : Measure (ℝ × ℝ),
    let uniform : Measure ℝ := volume.restrict (Icc 0 1)
    let copula : ℝ → ℝ → ℝ := fun u v ↦ (μ (Iic u ×ˢ Iic v)).toReal
    IsProbabilityMeasure μ →
    μ.map Prod.fst = uniform →
    μ.map Prod.snd = uniform →
    (∀ u v r : ℝ, u ∈ Icc 0 1 → v ∈ Icc 0 1 → 0 < r →
      copula (u ^ r) (v ^ r) = (copula u v) ^ r) →
    let tau : ℝ := 4 * (∫ p : ℝ × ℝ, copula p.1 p.2 ∂μ) - 1
    let rho : ℝ := 12 * (∫ p : ℝ × ℝ, p.1 * p.2 ∂μ) - 3
    3 * tau / (2 + tau) ≤ rho
