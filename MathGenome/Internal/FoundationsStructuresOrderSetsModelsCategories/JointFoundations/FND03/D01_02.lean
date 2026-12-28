import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.D01_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RelativeIndisc
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Nonfork
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Coheir

namespace JointFoundations.FND03
universe u v w t z

/-- Dividing, forking, and independence over models (FND03-D01-02). -/
theorem dividingForkingIndependence :
    Specs.JointFoundations.FND03.dividingForkingIndependence_type.{u,v,w,t,z} :=
  ⟨@relativeIndisc, @independent_finite, @independent_map, @independent_mono,
   @independent_base, @extend_nonforking, @independent_extension,
   @exists_coheir, @coheir_nonforking⟩

end JointFoundations.FND03
