import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.FieldConsequences
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MNonsummability
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LocalEquivalence
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.SingularRecurrence
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.TwoBands
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Finite

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MNonsummability
open Filter
open scoped BigOperators Topology
open Specs.YeChenExp

namespace YeChenExp

theorem field_consequences_conditional
    (hNonsummable : MNonsummability.reciprocalDerivative_diverges_type) :
    FieldConsequences.field_consequences_type := by
  intro c hc μ hμ
  let p : Exp.Parameter := ⟨c, hc⟩
  have hp := (invariant_line_field_iff_interior_nonhyperbolic p).mp ⟨μ, hμ⟩
  obtain ⟨ν, hν⟩ := standing_of_interior_nonhyperbolic p hp
  have hStanding : Standing.Standing_value c μ := ⟨hc, hν.2.1, hν.2.2.1, hμ⟩
  have hRegime : MRegime.MRegime c μ := ⟨hStanding, singular_recurrence c μ hStanding⟩
  obtain ⟨_, _, _, _, _, _, k, _, hBoundary, _, _⟩ :=
    two_bands hc ({0} : Set ℂ) isCompact_singleton
  obtain ⟨L, C, hL, hC, _, hReturn, hSum⟩ :=
    hNonsummable c μ (TwoBands.highBandBoundary c k) hRegime hBoundary
  constructor
  · let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
    have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
    choose u hu hSmall hLower hUpper _ using fun n => hReturn n (ε n) (hε n)
    obtain ⟨φ, hφ, huφ⟩ := strictMono_subseq_of_id_le (fun n => (hu n).le)
    refine ⟨L, C, hL, hC, u ∘ φ, huφ, fun n => (Nat.zero_le (φ n)).trans_lt (hu (φ n)),
      ?_, fun n => ⟨hLower (φ n), hUpper (φ n)⟩⟩
    have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hSmall (φ n)).le)
      (hεlim.comp hφ.tendsto_atTop)
  · apply (tendsto_add_atTop_iff_nat 1).mp
    refine tendsto_atTop_mono ?_ hSum
    intro n
    have hD₀ : Exp.D c 0 = 1 := by simp [Exp.D]
    rw [Finset.sum_range_succ', hD₀, norm_one, inv_one]
    exact le_add_of_nonneg_right zero_le_one

end YeChenExp

theorem _root_.«YeChenExp».«field_consequences» : _root_.«Specs».«YeChenExp».«FieldConsequences».«field_consequences_type» :=
  @_root_.«YeChenExp».«field_consequences_conditional» (@_root_.«YeChenExp».«reciprocalDerivative_diverges»)
