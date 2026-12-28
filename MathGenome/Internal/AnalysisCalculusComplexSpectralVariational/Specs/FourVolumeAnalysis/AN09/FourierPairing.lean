import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.WaveDefs
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.CyclicPvm
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

noncomputable section
open ExpandedFA.Unbounded MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace ComplexConjugate
namespace FourVolumeAnalysis.AN09.FourierSpec
open WaveSpec SymmetricSpec
universe u

def densityApproximation : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : Operator ℂ H H) (ha : selfAdjoint A) (x : H), x ∈ acSpaceValue A ha →
    let E := realResolutionValue A ha
    ∃ w : ℝ → ℝ, Measurable w ∧ (∀ r, 0 ≤ w r) ∧
      E.diagonalMeasure x = volume.withDensity (fun r => ENNReal.ofReal (w r)) ∧
      Integrable w ∧ (∫ r, w r) = ‖x‖ ^ 2 ∧
      let B := fun n : ℕ => {r | w r ≤ (n : ℝ)}
      Tendsto (fun n => E (B n) x) atTop (𝓝 x) ∧
      ∀ n, E (B n) x ∈ acSpaceValue A ha ∧ MemLp ((B n).indicator w) ∞ volume ∧
        E.diagonalMeasure (E (B n) x) =
          volume.withDensity (fun r => ENNReal.ofReal ((B n).indicator w r))

def orbitPairing : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : Operator ℂ H H) (ha : selfAdjoint A) (x v : H) (w : ℝ → ℝ),
    Measurable w → (∀ r, 0 ≤ w r) →
    let μ := (realResolutionValue A ha).diagonalMeasure x
    μ = volume.withDensity (fun r => ENNReal.ofReal (w r)) →
    ∃ h : Lp ℂ 2 μ, ‖h‖ ≤ ‖v‖ ∧
      let g := fun r => conj (h r) * (w r : ℂ)
      Integrable g ∧ (∫ r, ‖g r‖) ≤ ‖x‖ * ‖v‖ ∧
      (∀ t : ℝ, ⟪v, waveEvolutionValue A ha (-t) x⟫_ℂ =
        ∫ r : ℝ, Complex.exp (Complex.I * ↑(-t) * r) * g r) ∧
      (MemLp w ∞ volume → MemLp g 2 volume ∧
        (∫ r, ‖g r‖ ^ 2) ≤ lpNorm w ∞ volume * ‖v‖ ^ 2)

end FourVolumeAnalysis.AN09.FourierSpec
