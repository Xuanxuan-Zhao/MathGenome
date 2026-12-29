import MathGenome.SingleVariableAnalysis.PowerSeries

open SingleVariableAnalysis Filter Set
open scoped Topology

namespace Specs.FourVolumes.AN01

noncomputable def alternatingLogCoeff : ℕ → ℝ
  | 0 => 0
  | n+1 => (-1 : ℝ)^n / (n+1 : ℝ)

def finiteEndpointSlope : Prop :=
  let a := alternatingLogCoeff
  let d := realFormalDerivativeTerm a 0 1
  ∃ F : ℝ → ℝ,
    (∀ x ∈ Icc (0 : ℝ) 1, RealSeriesHasSum (fun n => a n * x^n) (F x)) ∧
    Monotone (fun n : ℕ => realPartialSum a (2*n)) ∧
    Antitone (fun n : ℕ => realPartialSum a (2*n+1)) ∧
    Tendsto (fun n : ℕ => realPartialSum a (2*n)) atTop (𝓝 (F 1)) ∧
    Tendsto (fun n : ℕ => realPartialSum a (2*n+1)) atTop (𝓝 (F 1)) ∧
    Tendsto (fun n : ℕ => realPartialSum a (2*n+1) - realPartialSum a (2*n)) atTop (𝓝 0) ∧
    ContinuousWithinAt F (Iic 1) 1 ∧
    1 ≤ realPowerSeriesRadius a ∧
    (∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F (1/(1+x)) x ∧
      RealSeriesHasSum (d x) (1/(1+x)) ∧
      RealSeriesHasSum (fun n : ℕ => (-1 : ℝ)^n * x^n) (1/(1+x))) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1, ∃ ξ ∈ Ioo x 1, (F 1 - F x)/(1-x) = 1/(1+ξ)) ∧
    Tendsto (fun x => (F 1 - F x)/(1-x)) (𝓝[<] 1) (𝓝 (1/2)) ∧
    (∀ n : ℕ, d 1 (n+1) = (-1 : ℝ)^n) ∧
    ¬ Tendsto (d 1) atTop (𝓝 0) ∧ ¬ RealSeriesConverges (d 1)

end Specs.FourVolumes.AN01
