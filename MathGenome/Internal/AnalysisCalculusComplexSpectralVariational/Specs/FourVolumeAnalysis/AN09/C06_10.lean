import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.Multiplication
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C06_09
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C06_06

noncomputable section
open MeasureTheory ExpandedFA.Models.CoordinateMultiplicationModel
open ExpandedFA.Semigroups.Stone
open scoped NNReal
namespace FourVolumeAnalysis.AN09.CoordinateOrbitSpec

abbrev Space := Lp ℂ 2 (volume : Measure ℝ)

def statement : Prop :=
  let Q := PVMSpec.pvmIntegralValue (coordinatePVM (M := ℂ) (volume : Measure ℝ)) Complex.ofReal
  SymmetricSpec.selfAdjoint Q ∧
  (∀ f : Space, f ∈ Q.domain ↔ MemLp (fun r : ℝ => (r : ℂ) * f r) 2 volume) ∧
  (∀ f : Q.domain, ⇑(Q f) =ᵐ[volume] fun r : ℝ => (r : ℂ) * f.val r) ∧
  ∃ U : UnitaryGroup Space, StoneSpec.formula Q U ∧ StoneSpec.graphs U Q ∧
    (∀ f : Space, Continuous (fun t => U.operators t f)) ∧
    (∀ (t : ℝ) (f : Space), ⇑(U.operators t f) =ᵐ[volume] fun r : ℝ =>
      Complex.exp (Complex.I * (t : ℂ) * (r : ℂ)) * f r) ∧
    (∀ (t : ℝ) (f : Space), U.operators t f ∈ Q.domain ↔ f ∈ Q.domain) ∧
    (∀ (t : ℝ) (f : Q.domain) (h : U.operators t f.val ∈ Q.domain),
      ‖GraphSpec.graphPoint Q ⟨U.operators t f.val, h⟩‖ = ‖GraphSpec.graphPoint Q f‖) ∧
    (∀ t : ℝ, t ≠ 0 →
      ‖(U.operators t).toLinearIsometry.toContinuousLinearMap - ContinuousLinearMap.id ℂ Space‖ = 2) ∧
    ∃ x : Space, (⇑x =ᵐ[volume] fun r : ℝ => (((1 + |r|)⁻¹ : ℝ) : ℂ)) ∧
      x ∉ Q.domain ∧
      (∀ b : ℝ≥0, 0 < b →
        MildSpec.IsMildSolution U.positive b x 0 (fun t => U.operators t x) ∧
        MildSpec.IsWeakSolution U.positive b x 0 (fun t => U.operators t x)) ∧
      ¬ ∃ y : Space, HasDerivative U x y

end FourVolumeAnalysis.AN09.CoordinateOrbitSpec
