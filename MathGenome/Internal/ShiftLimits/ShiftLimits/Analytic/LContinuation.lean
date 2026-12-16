import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Analytic.LContinuation
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.LDisc

open Filter

namespace ShiftLimits.Analytic.LContinuation

open OrdinaryV89

theorem discrepancyBound : LContinuationSpec.discrepancyBound := by
  intro q _ ψ _ x hx
  exact OrdinaryV89.LContinuation.discrepancyBound ψ x hx

theorem holomorphy : LContinuationSpec.holomorphy := by
  intro q _ ψ _ s _ hs
  exact OrdinaryV89.LContinuation.holomorphy ψ s hs

theorem integralFormula : LContinuationSpec.integralFormula := by
  intro q _ ψ _ s hs hregular
  exact OrdinaryV89.LContinuation.integralFormula ψ s hs hregular

theorem integralDerivative : LContinuationSpec.integralDerivative := by
  intro q _ ψ _ n s hs
  exact OrdinaryV89.LContinuation.integralDerivative ψ n s hs

theorem integralLocallyUniform : LContinuationSpec.integralLocallyUniform := by
  intro q _ ψ _ n
  exact OrdinaryV89.LContinuation.integralLocallyUniform ψ n

theorem eventualCoefficientDecay : LContinuationSpec.eventualCoefficientDecay := by
  intro q _ ψ v hprimitive heligible
  obtain ⟨m₀, hm₀, hbound⟩ := SexticMoment.prime_power_coefficients
  have hheight : Tendsto (fun m : ℕ ↦ Real.exp ((1 / 10 ^ 7 : ℝ) * m)) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  filter_upwards [eventually_ge_atTop m₀,
    hheight.eventually_ge_atTop (Real.log (sexticHeight ψ v))] with m hm hsize
  exact ⟨hm₀.trans hm, hbound m hm ψ v hprimitive heligible hsize⟩

/-- The upstream proof uses the eventual B.1 bound to lower-bound the
power-series radius by `discRadius`. -/
theorem absoluteConvergence : LContinuationSpec.absoluteConvergence :=
  LDisc.absolute_convergence

/-- The upstream identity theorem extends the Euler-log identity from the
unit disc to the connected disc of radius `discRadius`. When the character
is principal, primitivity forces level one and eligibility gives `2 < |v|`,
placing the pole outside this disc. -/
theorem logIdentity : LContinuationSpec.logIdentity :=
  LDisc.log_identity

theorem discNonvanishing : LContinuationSpec.discNonvanishing :=
  LDisc.disc_nonvanishing

theorem lineNonvanishing : LContinuationSpec.lineNonvanishing :=
  LDisc.line_nonvanishing

end ShiftLimits.Analytic.LContinuation
