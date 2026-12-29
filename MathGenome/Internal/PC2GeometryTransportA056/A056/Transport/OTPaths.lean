import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPaths

noncomputable section
open scoped unitInterval
universe u

namespace A056.Transport.OTPaths

-- Reuse the canonical objects available to downstream Specs.
abbrev IsGeo {X : Type u} [MetricSpace X] (γ : C(I, X)) : Prop :=
  A056.Transport.IsGeo γ

abbrev Geo (X : Type u) [MetricSpace X] := A056.Transport.Geo X

abbrev eval {X : Type u} [MetricSpace X] (t : I) (γ : Geo X) : X :=
  A056.Transport.Geo.eval t γ

abbrev endpoints {X : Type u} [MetricSpace X] (γ : Geo X) : X × X :=
  A056.Transport.Geo.endpoints γ

abbrev IsGeodesicSpace (X : Type u) [MetricSpace X] : Prop :=
  A056.Transport.IsGeodesicSpace X

variable {X : Type u} [MetricSpace X]

theorem isGeo_const (x : X) : IsGeo (ContinuousMap.const I x) := by
  intro s t
  simp

theorem dist_eq_iSup (γ η : Geo X) :
    dist γ η = ⨆ t : I, dist (eval t γ) (eval t η) :=
  ContinuousMap.dist_eq_iSup (f := γ.val) (g := η.val)

end A056.Transport.OTPaths
