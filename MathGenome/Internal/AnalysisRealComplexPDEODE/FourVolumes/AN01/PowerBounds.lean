import MathGenome.SingleVariableAnalysis.PowerSeries

open SingleVariableAnalysis

namespace FourVolumes.AN01

theorem powerSeries_center :
  ∀ (a : ℕ → ℝ) (c : ℝ),
    RealPowerSeriesHasSum a c c (a 0) ∧ RealPowerSeriesAbsolutelyConverges a c c :=
  real_powerSeries_center_hasSum

theorem powerSeries_interior_absolute :
  ∀ (a : ℕ → ℝ) (c x : ℝ), ENNReal.ofReal |x-c| < realPowerSeriesRadius a →
    RealPowerSeriesAbsolutelyConverges a c x :=
  real_powerSeries_radius_absolute

theorem powerSeries_exterior_diverges :
  ∀ (a : ℕ → ℝ) (c x : ℝ), realPowerSeriesRadius a < ENNReal.ofReal |x-c| →
    ¬ RealPowerSeriesConverges a c x :=
  real_powerSeries_radius_diverges

theorem formalDerivative_uniform :
  ∀ (a : ℕ → ℝ) (c r : ℝ), 0 ≤ r → ENNReal.ofReal r < realPowerSeriesRadius a →
    ∀ k : ℕ, (∃ f : {x : ℝ // |x-c| ≤ r} → ℝ, RealUniformConverges
      (fun N (x : {x : ℝ // abs (x-c) ≤ r}) => realPartialSum (realFormalDerivativeTerm a c k x) N) f) ∧
    (∃ g : {x : ℝ // |x-c| ≤ r} → ℝ, RealUniformConverges
      (fun N (x : {x : ℝ // abs (x-c) ≤ r}) => realPartialSum (fun n => |realFormalDerivativeTerm a c k x n|) N) g) ∧
    ∀ x : {x : ℝ // |x-c| ≤ r}, RealSeriesConverges (fun n => |realFormalDerivativeTerm a c k x n|) :=
  real_formalDerivative_compact_uniform

theorem powerSeries_uniform :
  ∀ (a : ℕ → ℝ) (c r : ℝ), 0 ≤ r → ENNReal.ofReal r < realPowerSeriesRadius a →
    (∃ f : {x : ℝ // |x-c| ≤ r} → ℝ, RealUniformConverges
      (fun N (x : {x : ℝ // abs (x-c) ≤ r}) => realPartialSum (realPowerSeriesTerm a c x) N) f) ∧
    (∃ g : {x : ℝ // |x-c| ≤ r} → ℝ, RealUniformConverges
      (fun N (x : {x : ℝ // abs (x-c) ≤ r}) => realPartialSum (fun n => |realPowerSeriesTerm a c x n|) N) g) ∧
    ∀ x : {x : ℝ // |x-c| ≤ r}, RealSeriesConverges (fun n => |realPowerSeriesTerm a c x n|) :=
  by
    intro a c r hr hR
    have h : realFormalDerivativeTerm a c 0 = realPowerSeriesTerm a c := by
      funext x n
      simp [realFormalDerivativeTerm, realPowerSeriesTerm]
    simpa only [h] using formalDerivative_uniform a c r hr hR 0

end FourVolumes.AN01
