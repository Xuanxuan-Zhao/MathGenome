import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.Schwartz
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.FunctionSpaces.BesselData
import MathGenome.Internal.FourierSobolev.Specs.P102.U2.CZLp

noncomputable section
open MeasureTheory
open P102.Specs.U3 (Euclidean WeakTempered)
open P102.U2.CZLpData (Exponent)
open Specs.AN06.Fourier.Tempered (regularLp)

namespace Specs.JointAnalysis.AN11.Bessel

/-- AN11-C04-11 and AN11-C06-06 use the 2π Fourier convention. -/
abbrev JType : Type := {d : ℕ} → ℝ → WeakTempered d →L[ℂ] WeakTempered d
abbrev JValue : JType := fun {_} s =>
  AN06.Fourier.Tempered.multiplier (fun ξ =>
    Complex.ofReal (Real.rpow (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) (s / 2)))

abbrev HType : Type := {d : ℕ} → ℝ → Exponent → Set (WeakTempered d)
abbrev HValue : HType := fun {d} s p =>
  {u | ∃ f : Lp ℂ p.val (volume : Measure (Euclidean d)), regularLp f = JValue s u}

abbrev normHType : Type := {d : ℕ} → (s : ℝ) → (p : Exponent) →
  ↥(HValue (d := d) s p) → ℝ
abbrev normHValue : normHType := fun {_} _ _ u => ‖Classical.choose u.property‖

end Specs.JointAnalysis.AN11.Bessel
