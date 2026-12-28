import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.TransportPotential

open MeasureTheory Filter
open scoped ContDiff Topology Real
namespace FourVolumeAnalysis.AN09.TransportScatteringSpec
open FreeTransportSpec TransportGaugeSpec WaveSpec

def statement : Prop := ∀ v : ℝ → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
  multiplier ∧
  Tendsto (Q v) atTop (𝓝 (Qplus v)) ∧ Tendsto (Q v) atBot (𝓝 (Qminus v)) ∧
  ∃ (k : selfAdjoint) (V : Space →L[ℂ] Space) (A : operatorType)
    (h : SymmetricSpec.selfAdjoint A) (M : Space ≃ₗᵢ[ℂ] Space),
    (∀ f, ⇑(V f) =ᵐ[volume] fun x => (v x : ℂ) * f x) ∧
    (∀ f g : Space, (f,g) ∈ A.graph ↔ (f,g - V f) ∈ operatorValue.graph) ∧
    (∀ f, ⇑(M f) =ᵐ[volume] fun x => Complex.exp (-Complex.I * Q v x) * f x) ∧
    (v ≠ 0 → ¬ IsCompactOperator V) ∧
    acSpaceValue operatorValue k = ⊤ ∧
    let W := fun b : Bool =>
      Complex.exp (Complex.I * (if b then Qplus v else Qminus v : ℝ)) • M.toContinuousLinearEquiv.toContinuousLinearMap
    (∀ b, HasOrdinaryWaveOperatorValue b A h operatorValue k (W b) ∧
      WaveCompleteValue A h (W b)) ∧
    (ContinuousLinearMap.adjoint (W true)).comp (W false) =
      Complex.exp (-Complex.I * Qplus v) • ContinuousLinearMap.id ℂ Space ∧
    ((¬ ∃ n : ℤ, Qplus v = n * (2 * π)) → Complex.exp (-Complex.I * Qplus v) ≠ 1)

end FourVolumeAnalysis.AN09.TransportScatteringSpec
