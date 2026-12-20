import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.NormalData

set_option autoImplicit false

namespace Geo0702.Causal

noncomputable section

abbrev IsAffineSegmentIn.{u} :
    Specs.Geo0702.Causal.NormalData.IsAffineSegmentInType.{u} :=
  @Specs.Geo0702.Causal.NormalData.IsAffineSegmentIn.{u}

abbrev SmoothFiberInversePair.{u} :
    Specs.Geo0702.Causal.NormalData.SmoothFiberInversePairType.{u} :=
  @Specs.Geo0702.Causal.NormalData.SmoothFiberInversePair.{u}

abbrev ConvexNormalNeighborhood.{u} :
    Specs.Geo0702.Causal.NormalData.ConvexNormalNeighborhoodType.{u} :=
  @Specs.Geo0702.Causal.NormalData.ConvexNormalNeighborhood.{u}

abbrev ConvexNormalNeighborhood.fiberDomain.{u} :
    Specs.Geo0702.Causal.NormalData.ConvexNormalNeighborhood.fiberDomainType.{u} :=
  @Specs.Geo0702.Causal.NormalData.ConvexNormalNeighborhood.fiberDomain.{u}

abbrev ConvexNormalNeighborhood.logEnergy.{u} :
    Specs.Geo0702.Causal.NormalData.ConvexNormalNeighborhood.logEnergyType.{u} :=
  @Specs.Geo0702.Causal.NormalData.ConvexNormalNeighborhood.logEnergy.{u}

abbrev ConvexNormalNeighborhood.radialVector.{u} :
    Specs.Geo0702.Causal.NormalData.ConvexNormalNeighborhood.radialVectorType.{u} :=
  @Specs.Geo0702.Causal.NormalData.ConvexNormalNeighborhood.radialVector.{u}

abbrev ConvexNormalNeighborhood.futureTimelikeLog.{u} :
    Specs.Geo0702.Causal.NormalData.ConvexNormalNeighborhood.futureTimelikeLogType.{u} :=
  @Specs.Geo0702.Causal.NormalData.ConvexNormalNeighborhood.futureTimelikeLog.{u}

abbrev ConvexNormalNeighborhood.closedFutureLog.{u} :
    Specs.Geo0702.Causal.NormalData.ConvexNormalNeighborhood.closedFutureLogType.{u} :=
  @Specs.Geo0702.Causal.NormalData.ConvexNormalNeighborhood.closedFutureLog.{u}

abbrev ConvexNormalNeighborhood.radialTime.{u} :
    Specs.Geo0702.Causal.NormalData.ConvexNormalNeighborhood.radialTimeType.{u} :=
  @Specs.Geo0702.Causal.NormalData.ConvexNormalNeighborhood.radialTime.{u}

abbrev ConvexNormalNeighborhood.radialLength.{u} :
    Specs.Geo0702.Causal.NormalData.ConvexNormalNeighborhood.radialLengthType.{u} :=
  @Specs.Geo0702.Causal.NormalData.ConvexNormalNeighborhood.radialLength.{u}

abbrev IsInTimeChart.{u} :
    Specs.Geo0702.Causal.NormalData.IsInTimeChartType.{u} :=
  @Specs.Geo0702.Causal.NormalData.IsInTimeChart.{u}

theorem ConvexNormalNeighborhood.fiberInverseLaws.{u} :
    Specs.Geo0702.Causal.NormalData.FiberInverseLaws.{u} := by
  intro n M inst S C F U N p
  have exp_log (q : M) (hq : q ∈ U) :
      P202.ExponentialData.fiberExponential F p (N.log p q) = q :=
    (N.segment p p.property q hq).2.1
  refine ⟨?_, fun q hq => exp_log q hq, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    rwa [exp_log q hq]
  · rintro _ ⟨q, hq, rfl⟩
    rw [exp_log q hq]
  · rintro _ ⟨q, hq, rfl⟩
    exact N.timeOne p p.property q hq

end

end Geo0702.Causal
