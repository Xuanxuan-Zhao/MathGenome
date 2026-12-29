import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPaths
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

open scoped unitInterval
open TopologicalSpace
universe u

namespace Specs.A056.OTPathPolish
open _root_.A056.Transport

def pathComplete : Prop :=
  ∀ (X : Type u) [MetricSpace X] [CompleteSpace X], CompleteSpace C(I, X)

def pathSecondCountable : Prop :=
  ∀ (X : Type u) [MetricSpace X] [SecondCountableTopology X], SecondCountableTopology C(I, X)

def pathSeparable : Prop :=
  ∀ (X : Type u) [MetricSpace X] [SecondCountableTopology X], SeparableSpace C(I, X)

def geoClosed : Prop :=
  ∀ (X : Type u) [MetricSpace X], IsClosed {γ : C(I, X) | IsGeo γ}

def geoComplete : Prop :=
  ∀ (X : Type u) [MetricSpace X] [CompleteSpace X], CompleteSpace (Geo X)

def geoSeparable : Prop :=
  ∀ (X : Type u) [MetricSpace X] [SecondCountableTopology X], SeparableSpace (Geo X)

def continuousPathEval : Prop :=
  ∀ {X : Type u} [MetricSpace X] (t : I), Continuous (fun γ : C(I, X) => γ t)

def continuousGeoEval : Prop :=
  ∀ {X : Type u} [MetricSpace X] (t : I), Continuous (Geo.eval (X := X) t)

def continuousEndpoints : Prop :=
  ∀ {X : Type u} [MetricSpace X], Continuous (Geo.endpoints (X := X))

end Specs.A056.OTPathPolish
