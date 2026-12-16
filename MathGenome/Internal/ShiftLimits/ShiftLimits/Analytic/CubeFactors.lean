import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Analytic.CubeFactors
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.RealCube
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ShortFactor

open Filter LocalUniformity
open scoped Topology

namespace ShiftLimits.Analytic.CubeFactors

noncomputable section

open CubeFactorsSpec

abbrev localFactor : localFactorType := @CubeFactorsSpec.localFactor
abbrev localCubeFactor : localCubeFactorType := @CubeFactorsSpec.localCubeFactor
abbrev realFactor : realFactorType := @CubeFactorsSpec.realFactor

theorem model_decomposition : modelDecompositionStatement := by
  intro f X a hf hmul hq n hn
  exact OrdinaryV89.CubeFactors.model_decomposition f X a hf hmul hq
    (fun _ => 0) (by simp) n hn

theorem local_cube_bound : localCubeBoundStatement := by
  intro j q hq ξ f hf τ p hp c
  exact OrdinaryV89.CubeFactors.local_cube_bound ξ f hf τ p 0 (by simp) c

theorem real_factor_bound : realFactorBoundStatement :=
  OrdinaryV89.CubeFactors.real_factor_bound

theorem uniform_separation : uniformSeparationStatement := by
  intro j hj A C ε hε
  filter_upwards [OrdinaryV89.RealCube.uniformSeparation j hj A C ε hε,
    eventually_ge_atTop (1 : ℝ)] with X hsep hX
  intro f a hf hmul hq hτ N c hN hc
  have hlevel : ((a.xi.level : ℕ) : ℝ) ≤ modelLog X ^ C := by
    rw [← a.xi.primitive]
    exact hq
  have hτ' : |a.tau| ≤ 3 * X ^ A :=
    hτ.trans (le_mul_of_one_le_left (Real.rpow_nonneg (by linarith) A) (by norm_num))
  have hnonzero : ¬ ModelSpec.ZeroOnPositive f := by
    intro hzero
    exact one_ne_zero (hmul.1.symm.trans (hzero 1 Nat.one_pos))
  have h := hsep a.xi.character a.xi.primitive hlevel f hf hmul.2 hmul.1 a.tau hτ'
    (fun _ => 0) (by simp) N c hN hc
  simpa only [cubeMean, ModelSpec.model, ite_eq_right hnonzero, CubeFactorsSpec.realFactor,
    localProduct, CubeFactorsSpec.localCubeFactor, CubeFactorsSpec.localFactor] using h

theorem oscillation_bound : oscillationBoundStatement :=
  OrdinaryV89.ShortFactor.oscillation_bound

theorem short_factor : shortFactorStatement := by
  intro A C j hAj hj ε hε
  filter_upwards [OrdinaryV89.ShortFactor.short_factor A C j hAj hj ε hε] with X hshort
  intro f a hf hmul hq hτ N c hN hc
  exact hshort f a hf hmul hq hτ (fun _ => 0) (by simp) N c hN hc

end

end ShiftLimits.Analytic.CubeFactors
