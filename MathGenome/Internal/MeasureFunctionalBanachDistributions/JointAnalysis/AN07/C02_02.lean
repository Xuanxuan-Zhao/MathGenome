import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C02_02

open scoped NNReal

namespace JointAnalysis.AN07.C02_02

theorem seminormCriterion : C02_02Spec.SeminormCriterion := by
  intro 𝕜 E I _ _ _ _ p hp q
  constructor
  · intro hq
    obtain ⟨s, C, hC, hbound⟩ := Seminorm.bound_of_continuous hp q hq
    exact ⟨s, C, NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hC), hbound⟩
  · rintro ⟨s, C, hC, hbound⟩
    let := hp.isTopologicalAddGroup
    have hs : Continuous (s.sup p : Seminorm 𝕜 E) :=
      Seminorm.continuous_finsetSup fun i _ => hp.continuous_seminorm i
    let c : ℝ≥0 := ⟨C, hC.le⟩
    have hle : q ≤ c • s.sup p := hbound
    exact Seminorm.continuous_of_le (hs.const_smul c) hle

theorem linearMapCriterion : C02_02Spec.LinearMapCriterion := by
  intro 𝕜 E F I J _ _ _ _ _ _ _ p q hp hq T
  let := hp.isTopologicalAddGroup
  rw [hq.continuous_iff_continuous_comp T]
  exact forall_congr' fun j => seminormCriterion hp ((q j).comp T)

end JointAnalysis.AN07.C02_02
