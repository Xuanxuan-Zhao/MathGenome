import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Geodesics
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Complete
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0301
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0302
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.CoveringMetricCompleteness

set_option autoImplicit false

namespace Geo0702

open Set
open SmoothManifolds.MaximalFlowData
open P202.CompleteExponentialData (FullExponentialAt)
open Specs.Geo0702.Core.Complete

universe u v

abbrev LengthMetricComplete := @lengthMetricCompleteValue
abbrev GeodesicallyComplete := @geodesicallyCompleteValue
abbrev ComponentwiseComplete := @componentwiseCompleteValue
abbrev SmoothCovering := @smoothCoveringValue

theorem complete_iff_geodesicallyComplete : CompleteIffGeodesicallyComplete.{u} := by
  intro n M _ _ S g
  exact (Geo0701.C0301.hopfRinow S g (leviCivitaConnection g)
    (leviCivitaConnection_spec g)).1

theorem complete_iff_closedBoundedCompact : CompleteIffClosedBoundedCompact.{u} := by
  intro n M _ _ S g
  exact (Geo0701.C0301.hopfRinow S g (leviCivitaConnection g)
    (leviCivitaConnection_spec g)).2.1

theorem complete_of_fullExponential : CompleteOfFullExponential.{u} := by
  intro n M _ _ S g p hp
  exact (Geo0701.C0301.hopfRinow S g (leviCivitaConnection g)
    (leviCivitaConnection_spec g)).2.2.2
      (riemannianGeodesicFamily g) (riemannianGeodesicFamily_spec g) p hp

theorem complete_geodesicDomain : CompleteGeodesicDomain.{u} := by
  intro n M _ _ S g hc w
  exact (complete_iff_geodesicallyComplete g).mp hc w _ _
    (riemannianGeodesicFamily_spec g w)

theorem minimizingInitialVector_exists : MinimizingInitialVectorExists.{u} := by
  intro n M _ _ S g hc p q
  let F := riemannianGeodesicFamily g
  obtain ⟨v, hq, hv⟩ := Geo0701.C0301.minimizingInitialVectorExists g (leviCivitaConnection g)
    (leviCivitaConnection_spec g) hc F (riemannianGeodesicFamily_spec g) p q
  have hdom : (⟨p, v⟩ : GeodesicPhase S) ∈ exponentialDomain F := by
    change (1 : ℝ) ∈ (F.interval ⟨p, v⟩).carrier
    rw [complete_geodesicDomain g hc ⟨p, v⟩]
    exact mem_univ _
  exact ⟨⟨v, hdom⟩, hq, hv⟩

theorem minimizingGeodesicSegment_exists : MinimizingGeodesicSegmentExists.{u} := by
  intro n M _ _ S g hc p q
  let C := leviCivitaConnection g
  let F := riemannianGeodesicFamily g
  have hF := riemannianGeodesicFamily_spec g
  obtain ⟨v, c, h0, h1, _, hpos, _, _, _, hlength, _, hconst⟩ :=
    (P202.Geometry.HopfRinow.complete_conclusions g C (leviCivitaConnection_spec g)
      hc F hF p).1 q
  have hmax := hF ⟨p, v⟩
  have hsub : Icc (0 : ℝ) 1 ⊆ (F.interval ⟨p, v⟩).carrier := by
    rw [complete_geodesicDomain g hc ⟨p, v⟩]
    exact subset_univ _
  let γ : GeodesicSegment C 0 1 := GeodesicSegment.restrict C
    (F.interval ⟨p, v⟩) (F.curve ⟨p, v⟩) hmax.2.2.1 zero_lt_one hsub
  have hγ (s : Icc (0 : ℝ) 1) : c s.val = (γ.phase s).1 := hpos s.property
  refine ⟨γ, c, ?_, ?_, hγ, hlength, ?_⟩
  · exact (hγ γ.left).symm.trans h0
  · exact (hγ γ.right).symm.trans h1
  · intro hqp
    obtain ⟨hv, hcp⟩ := hconst hqp
    refine ⟨?_, fun s => (hγ s).symm.trans (hcp s.val s.property)⟩
    change (F.curve ⟨p, v⟩ 0).2 = 0
    rw [hmax.2.1]
    exact hv

theorem componentwiseComplete_iff : ComponentwiseCompleteIff.{u} := by
  intro n M _ _ S g
  exact P202.Geometry.CoveringMetricCompleteness.connected_complete_iff g

theorem covering_iff : CoveringIff.{u, v} :=
  fun f => P202.Topology.coveringBridge _ _ f

theorem smoothCovering_iff : SmoothCoveringIff.{u} :=
  P202.Geometry.CoveringMetricCompleteness.smoothCovering_iff_branches

theorem completeLocalIsometry : CompleteLocalIsometry.{u} := by
  intro n m X Y _ _ _ _ S T g h f hf hc
  obtain ⟨hcover, hsheets⟩ := Geo0701.C0302.completeLocalIsometry S T g h f hf hc
  obtain ⟨hmap, hsurj⟩ := (covering_iff f).mp hcover
  exact ⟨hmap, hsurj, hsheets⟩

theorem coveringComplete : CoveringComplete.{u} :=
  Geo0701.C0302.coveringComplete

end Geo0702
