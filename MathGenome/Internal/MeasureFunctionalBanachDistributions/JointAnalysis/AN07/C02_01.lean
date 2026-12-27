import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C02_01
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.SeminormModel

open ExpandedFA.P1 Set
open scoped Topology Pointwise

namespace JointAnalysis.AN07.C02_01
open C02_01Spec

theorem finiteTests_of_withSeminorms {𝕜 E ι : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] {p : ι → Seminorm 𝕜 E}
    (hp : WithSeminorms p) : FiniteTests p := by
  refine ⟨fun U => ?_⟩
  rw [(seminorm_neighborhood_basis p hp).mem_iff]
  constructor
  · rintro ⟨⟨s, r⟩, hr, hU⟩
    exact ⟨(s, fun _ => r), fun _ _ => hr, hU⟩
  · rintro ⟨⟨s, r⟩, hr, hU⟩
    by_cases hs : s.Nonempty
    · obtain ⟨j, hj, hmin⟩ := s.exists_min_image r hs
      exact ⟨(s, r j), hr j hj, fun x hx => hU fun i hi =>
        (hx i hi).trans_le (hmin i hi)⟩
    · exact ⟨(s, 1), one_pos, fun x _ => hU fun i hi => (hs ⟨i, hi⟩).elim⟩

theorem construction : Construction := by
  intro 𝕜 E ι _ _ _ _ _ p hsep
  let : TopologicalSpace E := (SeminormFamily.moduleFilterBasis p).topology
  obtain ⟨hl, ht, _, hc⟩ := seminorm_topology_construction 𝕜 E ι p hsep
  have hp : WithSeminorms p := ⟨rfl⟩
  exact ⟨hl, ht, hp, finiteTests_of_withSeminorms hp, hc⟩

theorem converse : Converse := by
  intro 𝕜 E _ _ _ _ _ _ _ h
  have hp := with_continuous_seminorms h
  exact ⟨hp, finiteTests_of_withSeminorms hp, hp.separating_of_T1⟩

theorem openGauge : OpenGauge := by
  intro 𝕜 E _ _ _ _ _ _ h U ho hn ha
  let := h.1
  let := h.2
  let : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have h0 := mem_of_mem_nhds hn
  exact ⟨(C06.minkowskiGauge_continuous_seminorm U ha.2 h0 ho ha.1).1,
    C06.minkowskiGauge_open_unit U ha.2 h0 ho⟩

theorem algebraicGauge : AlgebraicGauge := by
  intro 𝕜 E _ _ _ _ _ U ha hr
  have hab : Absorbent ℝ U := by
    intro x
    obtain ⟨t, ht, hx⟩ := hr x
    apply Absorbs.of_norm
    refine ⟨t, fun c hc => singleton_subset_iff.mpr ?_⟩
    have hle : ‖t • (1 : 𝕜)‖ ≤ ‖c‖ := by
      rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs, abs_of_pos ht]
      exact hc
    apply ha.1.smul_mono hle
    rw [smul_assoc, one_smul]
    exact hx
  exact ⟨hab, ⟨gaugeSeminorm ha.1 ha.2 hab, fun _ => rfl⟩,
    setOfPred_gauge_lt_one_subset_self ha.2 hab.zero_mem hab⟩

end JointAnalysis.AN07.C02_01
