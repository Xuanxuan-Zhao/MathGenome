import MathGenome.SingleVariableAnalysis.PowerSeries

open SingleVariableAnalysis

namespace Specs.FourVolumes.AN01

def powerSeries_center : Prop :=
  ∀ (a : ℕ → ℝ) (c : ℝ),
    RealPowerSeriesHasSum a c c (a 0) ∧ RealPowerSeriesAbsolutelyConverges a c c

def powerSeries_interior_absolute : Prop :=
  ∀ (a : ℕ → ℝ) (c x : ℝ), ENNReal.ofReal |x-c| < realPowerSeriesRadius a →
    RealPowerSeriesAbsolutelyConverges a c x

def powerSeries_exterior_diverges : Prop :=
  ∀ (a : ℕ → ℝ) (c x : ℝ), realPowerSeriesRadius a < ENNReal.ofReal |x-c| →
    ¬ RealPowerSeriesConverges a c x

def formalDerivative_uniform : Prop :=
  ∀ (a : ℕ → ℝ) (c r : ℝ), 0 ≤ r → ENNReal.ofReal r < realPowerSeriesRadius a →
    ∀ k : ℕ, (∃ f : {x : ℝ // |x-c| ≤ r} → ℝ, RealUniformConverges
      (fun N (x : {x : ℝ // abs (x-c) ≤ r}) => realPartialSum (realFormalDerivativeTerm a c k x) N) f) ∧
    (∃ g : {x : ℝ // |x-c| ≤ r} → ℝ, RealUniformConverges
      (fun N (x : {x : ℝ // abs (x-c) ≤ r}) => realPartialSum (fun n => |realFormalDerivativeTerm a c k x n|) N) g) ∧
    ∀ x : {x : ℝ // |x-c| ≤ r}, RealSeriesConverges (fun n => |realFormalDerivativeTerm a c k x n|)

def powerSeries_uniform : Prop :=
  ∀ (a : ℕ → ℝ) (c r : ℝ), 0 ≤ r → ENNReal.ofReal r < realPowerSeriesRadius a →
    (∃ f : {x : ℝ // |x-c| ≤ r} → ℝ, RealUniformConverges
      (fun N (x : {x : ℝ // abs (x-c) ≤ r}) => realPartialSum (realPowerSeriesTerm a c x) N) f) ∧
    (∃ g : {x : ℝ // |x-c| ≤ r} → ℝ, RealUniformConverges
      (fun N (x : {x : ℝ // abs (x-c) ≤ r}) => realPartialSum (fun n => |realPowerSeriesTerm a c x n|) N) g) ∧
    ∀ x : {x : ℝ // |x-c| ≤ r}, RealSeriesConverges (fun n => |realPowerSeriesTerm a c x n|)

end Specs.FourVolumes.AN01
