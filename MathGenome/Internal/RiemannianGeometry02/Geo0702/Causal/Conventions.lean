import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.Conventions

set_option autoImplicit false

namespace Geo0702.Causal

noncomputable section

/- The public causal conventions use the same types and operations as the independent interface. -/

abbrev HasSignature.{u} : Specs.Geo0702.Causal.Conventions.HasSignatureType.{u} :=
  @Specs.Geo0702.Causal.Conventions.HasSignature.{u}

abbrev PseudoRiemannianMetric.{u} :
    Specs.Geo0702.Causal.Conventions.PseudoRiemannianMetricType.{u} :=
  @Specs.Geo0702.Causal.Conventions.PseudoRiemannianMetric.{u}

abbrev LorentzMetric.{u} : Specs.Geo0702.Causal.Conventions.LorentzMetricType.{u} :=
  @Specs.Geo0702.Causal.Conventions.LorentzMetric.{u}

abbrev IsTimelike.{u} : Specs.Geo0702.Causal.Conventions.IsTimelikeType.{u} :=
  @Specs.Geo0702.Causal.Conventions.IsTimelike.{u}

abbrev IsNull.{u} : Specs.Geo0702.Causal.Conventions.IsNullType.{u} :=
  @Specs.Geo0702.Causal.Conventions.IsNull.{u}

abbrev IsSpacelike.{u} : Specs.Geo0702.Causal.Conventions.IsSpacelikeType.{u} :=
  @Specs.Geo0702.Causal.Conventions.IsSpacelike.{u}

abbrev IsCausal.{u} : Specs.Geo0702.Causal.Conventions.IsCausalType.{u} :=
  @Specs.Geo0702.Causal.Conventions.IsCausal.{u}

@[instance_reducible]
def fiberTopology.{u} : Specs.Geo0702.Causal.Conventions.fiberTopologyType.{u} :=
  @Specs.Geo0702.Causal.Conventions.fiberTopology.{u}

abbrev TimeOrientation.{u} : Specs.Geo0702.Causal.Conventions.TimeOrientationType.{u} :=
  @Specs.Geo0702.Causal.Conventions.TimeOrientation.{u}

section

open SmoothManifolds.AtlasData SmoothManifolds.TangentData

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
  {g : LorentzMetric S}

abbrev TimeOrientation.past (o : TimeOrientation g) (p : M) : Set (TangentSpace S p) :=
  Specs.Geo0702.Causal.Conventions.TimeOrientation.past o p

abbrev TimeOrientation.closedFuture (o : TimeOrientation g) (p : M) :
    Set (TangentSpace S p) :=
  Specs.Geo0702.Causal.Conventions.TimeOrientation.closedFuture o p

abbrev TimeOrientation.futureCausal (o : TimeOrientation g) (p : M) :
    Set (TangentSpace S p) :=
  Specs.Geo0702.Causal.Conventions.TimeOrientation.futureCausal o p

end

abbrev Spacetime.{u} : Specs.Geo0702.Causal.Conventions.SpacetimeType.{u} :=
  @Specs.Geo0702.Causal.Conventions.Spacetime.{u}

abbrev LocallyLipschitzInChartsOn.{u} :
    Specs.Geo0702.Causal.Conventions.LocallyLipschitzInChartsOnType.{u} :=
  @Specs.Geo0702.Causal.Conventions.LocallyLipschitzInChartsOn.{u}

abbrev IsFutureCausalOn.{u} : Specs.Geo0702.Causal.Conventions.IsFutureCausalOnType.{u} :=
  @Specs.Geo0702.Causal.Conventions.IsFutureCausalOn.{u}

abbrev IsFutureCausalOnInterval.{u} :
    Specs.Geo0702.Causal.Conventions.IsFutureCausalOnIntervalType.{u} :=
  @Specs.Geo0702.Causal.Conventions.IsFutureCausalOnInterval.{u}

def lorentzianSpeed.{u} : Specs.Geo0702.Causal.Conventions.lorentzianSpeedType.{u} :=
  @Specs.Geo0702.Causal.Conventions.lorentzianSpeed.{u}

def lorentzianLength.{u} : Specs.Geo0702.Causal.Conventions.lorentzianLengthType.{u} :=
  @Specs.Geo0702.Causal.Conventions.lorentzianLength.{u}

abbrev IsFutureTimelikeOn.{u} :
    Specs.Geo0702.Causal.Conventions.IsFutureTimelikeOnType.{u} :=
  @Specs.Geo0702.Causal.Conventions.IsFutureTimelikeOn.{u}

abbrev IsFutureTimelikeConnector.{u} :
    Specs.Geo0702.Causal.Conventions.IsFutureTimelikeConnectorType.{u} :=
  @Specs.Geo0702.Causal.Conventions.IsFutureTimelikeConnector.{u}

end

end Geo0702.Causal
