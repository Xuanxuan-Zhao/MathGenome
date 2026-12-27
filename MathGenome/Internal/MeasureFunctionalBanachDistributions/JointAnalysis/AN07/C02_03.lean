import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C02_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.BoundedSets
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.SeminormModel

open ExpandedFA.P1

namespace JointAnalysis.AN07.C02_03

open BoundedSets

theorem bounded_iff_seminorm_bddAbove : C02_03Spec.bounded_iff_seminorm_bddAbove := by
  intro 𝕜 E _ _ _ _ _ _ _ ι p B hp
  let := hp.isTopologicalAddGroup
  let := hp.continuousSMul
  exact (bounded_iff_isVonNBounded 𝕜 B).trans hp.isVonNBounded_iff_seminorm_bddAbove

theorem bounded_closure : C02_03Spec.bounded_closure := by
  intro 𝕜 E _ _ _ _ _ _ _ B hE hB
  let := hE.1.1
  let := hE.1.2
  exact (bounded_iff_isVonNBounded 𝕜 _).mpr ((bounded_iff_isVonNBounded 𝕜 B).mp hB).closure

theorem bounded_aconv : C02_03Spec.bounded_aconv := by
  intro 𝕜 E _ _ _ _ _ _ _ B hE hB
  let := hE.1.1
  let := hE.1.2
  have hp := with_continuous_seminorms hE
  have hb := hp.isVonNBounded_iff_seminorm_bounded.mp ((bounded_iff_isVonNBounded 𝕜 B).mp hB)
  apply (bounded_iff_isVonNBounded 𝕜 _).mpr
  apply hp.isVonNBounded_iff_seminorm_bddAbove.mpr
  intro q
  obtain ⟨r, hr, hq⟩ := hb q
  refine ⟨r, ?_⟩
  rintro _ ⟨_, ⟨n, c, x, hx, hc, rfl⟩, rfl⟩
  calc
    q.val (∑ i, c i • x i) ≤ ∑ i, q.val (c i • x i) :=
      Finset.le_sum_of_subadditive _ (map_zero q.val).le (map_add_le_add q.val) _ _
    _ ≤ ∑ i, ‖c i‖ * r := by
      apply Finset.sum_le_sum
      intro i _
      rw [map_smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hq _ (hx i)).le (norm_nonneg _)
    _ = (∑ i, ‖c i‖) * r := (Finset.sum_mul ..).symm
    _ ≤ r := mul_le_of_le_one_left hr.le hc

theorem bounded_of_isCompact : C02_03Spec.bounded_of_isCompact := by
  intro 𝕜 E _ _ _ _ _ _ _ B hE hB
  let := hE.1.1
  let := hE.1.2
  exact (bounded_iff_isVonNBounded 𝕜 B).mpr (IsCompact.isVonNBounded (𝕜 := 𝕜) hB)

end JointAnalysis.AN07.C02_03
