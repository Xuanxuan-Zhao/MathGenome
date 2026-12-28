import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.RelativeIndisc
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Nonfork
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Coheir

namespace Specs.JointFoundations.FND03
universe u v w t z

/-- FND03-D01-02. Include extension both for complete types and for tuples.
The final clause applies to every finitely satisfiable global type. -/
def dividingForkingIndependence_type : Prop :=
  relativeIndisc_type.{u,v,w,t,z} ∧
  independent_finite_type.{u,v,w,t} ∧
  independent_map_type.{u,v,w,t} ∧
  independent_mono_type.{u,v,w,t,z} ∧
  independent_base_type.{u,v,w,t} ∧
  extend_nonforking_type.{u,v,w,t} ∧
  independent_extension_type.{u,v,w,t} ∧
  exists_coheir_type.{u,v,w,t} ∧
  coheir_nonforking_type.{u,v,w,t}

end Specs.JointFoundations.FND03
