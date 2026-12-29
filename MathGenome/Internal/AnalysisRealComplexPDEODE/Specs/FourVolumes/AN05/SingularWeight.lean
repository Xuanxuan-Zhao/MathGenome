import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.PSH
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Holo
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

open MeasureTheory TopologicalSpace Filter
open scoped ContDiff ENNReal Topology
namespace FourVolumes.AN05.SingularWeight.Expected

/-- Holomorphy of χ − u expresses the equation globally. The singular
density is written as a quotient in the extended nonnegative reals. -/
def solve : Prop :=
  ∀ {n : ℕ} (D : Opens (Cn n)) (ρ : Cn n → ℝ), IsContinuousPSHExhaustion D ρ →
    ∀ (K K' : Set (Cn n)), K.Nonempty → IsCompact K → K ⊆ interior K' →
    IsCompact K' → K' ⊆ D → ∀ M : ℝ, IsGreatest (ρ '' K') M →
    ∀ a ∈ D, M + 2 < ρ a →
    ∃ (r : ℝ) (χ : Cn n → ℂ) (C : ℝ), 0 < r ∧
      euclideanBall a r ⊆ (D : Set (Cn n)) \ K' ∧
      ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ euclideanBall a r ∧
      (∀ᶠ z in 𝓝 a, χ z = 1) ∧ (∀ z ∈ tsupport χ, M + 1 < ρ z) ∧
      0 < C ∧ ∀ t : ℝ, 0 < t →
      ∃ (u : Cn n → ℂ) (U : Set (Cn n)), IsOpen U ∧ insert a K' ⊆ U ∧ U ⊆ D ∧
        HolomorphicOn u U ∧ u a = 0 ∧ HolomorphicOn (χ - u) D ∧
        (∫⁻ z in D, ‖u z‖ₑ ^ 2 *
          (ENNReal.ofReal (Real.exp (-(euclideanLength z ^ 2 + t * ρ z))) /
            ENNReal.ofReal (euclideanDist z a) ^ (2 * n)) ∂lebesgueVolume n)
          ≤ ENNReal.ofReal (C * Real.exp (-t * (M + 1)))

end FourVolumes.AN05.SingularWeight.Expected
