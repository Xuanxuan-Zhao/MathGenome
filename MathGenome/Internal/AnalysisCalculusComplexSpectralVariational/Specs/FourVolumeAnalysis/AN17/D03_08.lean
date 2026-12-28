import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.DefectMeasures
import MathGenome.Internal.VariationalMethods.Specs.VariationalNotes.Sobolev.DominatedEulerLagrange
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

noncomputable section
open MeasureTheory Filter TopologicalSpace VariationalNotes.Sobolev
open scoped Topology
namespace FourVolumeAnalysis.AN17.Concentration
open DefectMeasures.Spec EulerLagrange

variable {d : ℕ}

/-- Scalar fields use the shared one-dimensional Euclidean target. -/
def bubble (φ : VectorTest (⊤ : Opens (Domain d)) 1) (a : Domain d) (t : ℝ)
    (x : Domain d) := t ^ (((d : ℝ) - 2) / 2) • φ (t • (x - a))

def Statement : Prop :=
  ∀ {d : ℕ}, 3 ≤ d → ∀ (Ω : Opens (Domain d)) (a : Domain d), a ∈ Ω →
  ∀ (φ : VectorTest (⊤ : Opens (Domain d)) 1), φ ≠ 0 →
  ∀ (l : ℕ → ℝ), (∀ j, 0 < l j) → Tendsto l atTop atTop →
  let q := criticalExponent d
  let G := lpNorm (testGradient φ) 2 volume
  let P := lpNorm φ (ENNReal.ofReal q) volume
  ∃ (N : ℕ) (u : ℕ → H1Zero Ω 1),
    (∀ j, tsupport (bubble φ a (l (N+j))) ⊆ (Ω : Set (Domain d)) ∧
      (value Ω 1 Exponent.two (u j).val : Domain d → _) =ᵐ[domainMeasure Ω]
        bubble φ a (l (N+j)) ∧
      ‖value Ω 1 Exponent.two (u j).val‖ = (l (N+j))⁻¹ * lpNorm φ 2 volume ∧
      ‖gradient Ω 1 Exponent.two (u j).val‖ = G ∧
      lpNorm (value Ω 1 Exponent.two (u j).val) (ENNReal.ofReal q) (domainMeasure Ω) = P) ∧
    (∀ f : H1Zero Ω 1 →L[ℝ] ℝ, Tendsto (fun j => f (u j)) atTop (𝓝 0)) ∧
    DefectPair Ω u 0 (ENNReal.ofReal (G ^ 2) • Measure.dirac a)
      (ENNReal.ofReal (P ^ q) • Measure.dirac a)

end FourVolumeAnalysis.AN17.Concentration
