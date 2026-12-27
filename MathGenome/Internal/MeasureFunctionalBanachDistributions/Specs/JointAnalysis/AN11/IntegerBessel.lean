import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.Bessel
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C04_01

open MeasureTheory P102.U4
open P102.U2.CZLpData (Exponent)
open Specs.JointAnalysis.AN11.Bessel
open Specs.AN06.Fourier.Tempered (regularLp)

namespace Specs.JointAnalysis.AN11

/-- Identify whole-space Sobolev classes by their regular tempered distributions. -/
def integerBessel : Prop :=
  ∀ (d m : ℕ) (p : Exponent), ∃ C : ℝ, 0 < C ∧
    (∀ u : Sobolev (d := d) ℂ ⊤ m p.val,
      ∃ v : HValue (d := d) m p,
        (∀ φ, v.val φ = ∫ x, sobolevUnderlying u x * φ x) ∧
        normHValue m p v ≤ C * ‖u‖) ∧
    (∀ v : HValue (d := d) m p,
      ∃ u : Sobolev (d := d) ℂ ⊤ m p.val,
        (∀ φ, v.val φ = ∫ x, sobolevUnderlying u x * φ x) ∧
        ‖u‖ ≤ C * normHValue m p v)

end Specs.JointAnalysis.AN11
