import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPathPolish

open scoped unitInterval
open TopologicalSpace
universe u

namespace A056.Transport

theorem pathComplete (X : Type u) [MetricSpace X] [CompleteSpace X] :
    CompleteSpace C(I, X) := inferInstance

theorem pathSecondCountable (X : Type u) [MetricSpace X] [SecondCountableTopology X] :
    SecondCountableTopology C(I, X) := inferInstance

theorem pathSeparable (X : Type u) [MetricSpace X] [SecondCountableTopology X] :
    SeparableSpace C(I, X) := inferInstance

theorem continuousPathEval {X : Type u} [MetricSpace X] (t : I) :
    Continuous (fun γ : C(I, X) => γ t) :=
  continuous_eval_const t

/-- Each pair of times imposes a closed equality on the uniform path space. -/
theorem geoClosed (X : Type u) [MetricSpace X] :
    IsClosed {γ : C(I, X) | IsGeo γ} := by
  unfold IsGeo
  simp only [Set.setOf_forall]
  apply isClosed_iInter
  intro s
  apply isClosed_iInter
  intro t
  exact isClosed_eq ((continuousPathEval s).dist (continuousPathEval t))
    (continuous_const.mul ((continuousPathEval 0).dist (continuousPathEval 1)))

theorem geoComplete (X : Type u) [MetricSpace X] [CompleteSpace X] :
    CompleteSpace (Geo X) :=
  (geoClosed X).isComplete.completeSpace_coe

theorem geoSeparable (X : Type u) [MetricSpace X] [SecondCountableTopology X] :
    SeparableSpace (Geo X) := inferInstance

theorem continuousGeoEval {X : Type u} [MetricSpace X] (t : I) :
    Continuous (Geo.eval (X := X) t) :=
  (continuousPathEval t).comp continuous_subtype_val

theorem continuousEndpoints {X : Type u} [MetricSpace X] :
    Continuous (Geo.endpoints (X := X)) :=
  (continuousGeoEval 0).prodMk (continuousGeoEval 1)

end A056.Transport
