import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.C02_01
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.SingularityCoefficients
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.Casorati
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.ScalarSphereBridge

open D12Complex Set
open Specs.FourVolumeAnalysis.AN04.C02_01

namespace FourVolumeAnalysis.AN04.C02_01

theorem expansion : expansion_type := Laurent.laurent_expansion

theorem classification : classification_type :=
  ⟨SingularityCoefficients.removable_iff, SingularityCoefficients.poleOfOrder_iff,
    SingularityCoefficients.essential_iff, SingularityCoefficients.singularity_trichotomy⟩

theorem bounded_removable : bounded_removable_type := SingularityGrowth.bounded_removable

theorem essential_dense : essential_dense_type := by
  intro f a he U hU
  obtain ⟨R, hR, hf⟩ := he.1
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hU
  apply Metric.dense_iff.mpr
  intro w ε hε
  obtain ⟨z, hz, hw⟩ := Casorati.approximation f a R hR hf he
    (min r R) (lt_min hr hR) (min_le_right _ _) w ε hε
  refine ⟨f z, Metric.mem_ball.mpr (by rwa [dist_eq_norm]), z, hsub ⟨?_, ?_⟩, rfl⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_lt_of_le hz.2 (min_le_left _ _)
  · exact sub_ne_zero.mp (norm_pos_iff.mp hz.1)

theorem sphere_correspondence : sphere_correspondence_type := by
  intro Ω F hΩ
  constructor
  · intro h
    exact ⟨scalarMeromorphic_planeSphereHolomorphic h,
      scalarMeromorphicOn_not_identicallyInfty Ω F h⟩
  · rintro ⟨hF, hn⟩
    apply plane_scalarMeromorphic_of_no_infty_germ hF
    intro a ha
    have hm := mem_connectedComponentIn ha
    have hd : IsDomain (connectedComponentIn Ω a) :=
      ⟨⟨a, hm⟩, hΩ.connectedComponentIn, isPreconnected_connectedComponentIn⟩
    have hc : PlaneSphereHolomorphicOn (connectedComponentIn Ω a) F :=
      ⟨hd.2.1, fun z hz => hF.2 z (connectedComponentIn_subset Ω a hz)⟩
    exact plane_no_infty_germ hd hc (hn a ha) a hm

theorem poles_and_orders : poles_and_orders_type := by
  intro Ω F h
  refine ⟨h.2.1, h.2.2.1, ?_⟩
  intro a ha
  refine ⟨scalarSignedOrder_exists_iff Ω F h a ha, ?_⟩
  intro hi
  obtain ⟨m, hp⟩ := h.2.2.2.2.1 a ha hi
  have ho : meromorphicOrderAt (scalarFinitePart F) a = (↑(-(m : ℤ)) : WithTop ℤ) :=
    scalarSignedOrder_pole F a m hp
  have hc := (scalarMeromorphic_planeSphereHolomorphic h).2 a ha
  refine ⟨m, hp.1, hp, ho, ?_, ((planeSphereHolomorphicAt_infty F a hi).1.mp hc).2, ?_⟩
  · rw [ho, ← WithTop.coe_zero, WithTop.coe_lt_coe]
    have hm : 0 < m := hp.1
    omega
  · rw [hi, infinityCoordinate_sphereInfty]

end FourVolumeAnalysis.AN04.C02_01
