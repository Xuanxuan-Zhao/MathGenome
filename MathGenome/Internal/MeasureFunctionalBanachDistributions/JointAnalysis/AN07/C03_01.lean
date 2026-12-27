import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C03_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C02_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.SeminormMetric
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.TvsDefinitions

open Filter Topology TopologicalSpace ExpandedFA.P1
namespace JointAnalysis.AN07.C03_01
open C03_01Spec

theorem metricResult : Metric := SeminormMetric.metricResult
theorem netTests : Nets := SeminormMetric.netTests

theorem increasingFamily {𝕜 E ι : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [FirstCountableTopology E] {p : ι → Seminorm 𝕜 E}
    (hp : WithSeminorms p) :
    ∃ q : ℕ → Seminorm 𝕜 E, WithSeminorms q ∧ Monotone q := by
  let := hp.isTopologicalAddGroup
  obtain ⟨s, hs, hb⟩ := hp.hasBasis_zero_ball.exists_antitone_subbasis
  let r := fun n => (s n).1.sup p
  let q := fun n : ℕ => (Finset.range (n+1)).sup r
  have hc : ∀ n, Continuous (q n) := fun n =>
    Seminorm.continuous_finsetSup fun i _ =>
      Seminorm.continuous_finsetSup fun j _ => hp.continuous_seminorm j
  refine ⟨q, ?_, fun _ _ h => Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h))⟩
  apply SeminormFamily.withSeminorms_of_hasBasis
  refine ⟨fun U => ⟨fun hU => ?_, ?_⟩⟩
  · obtain ⟨n, hn⟩ := hb.mem_iff.mp hU
    refine ⟨_, SeminormFamily.basisSets_singleton_mem q n (hs n), fun x hx => hn ?_⟩
    have hle : r n ≤ q n := Finset.le_sup (f := r) (Finset.mem_range.mpr (Nat.lt_succ_self n))
    exact (Seminorm.le_def.mp hle (x - 0)).trans_lt hx
  · rintro ⟨V, hV, hVU⟩
    exact mem_of_superset (SeminormFamily.basisSets_mem_nhds q hc V hV) hVU

theorem criterion : Criterion := by
  intro 𝕜 E _ _ _ _ _ _ _ h
  have forward : MetrizableSpace E → ∃ p : ℕ → Seminorm 𝕜 E, WithSeminorms p ∧ Monotone p :=
    fun _hm => increasingFamily (C02_01.converse 𝕜 E h).1
  refine ⟨⟨fun hm => ?_, ?_⟩, forward⟩
  · obtain ⟨p, hp, _⟩ := forward hm
    exact ⟨p, hp⟩
  · rintro ⟨p, hp⟩
    let := hp.firstCountableTopology
    obtain ⟨q, hq, hm⟩ := increasingFamily hp
    obtain ⟨m, ht, _⟩ := SeminormMetric.metricResult q hq hm hq.separating_of_T1
    let := m.replaceTopology ht.symm
    infer_instance

theorem completeness : Completeness := by
  intro 𝕜 E _ _ _ _ _ p hp
  let := hp.isTopologicalAddGroup
  intro H
  let := hp.firstCountableTopology
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have : (uniformity E).IsCountablyGenerated := comap.isCountablyGenerated _ _
  apply UniformSpace.complete_of_cauchySeq_tendsto
  intro u hu
  exact H u ((SeminormMetric.netTests p hp u).2.mp
    ((cauchy_net_iff_differences E ℕ u).mp hu))

end JointAnalysis.AN07.C03_01
