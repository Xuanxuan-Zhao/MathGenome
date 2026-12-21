import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.ReductiveExistence
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.ReductiveInfinitesimal
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.ReductiveTensors
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.ReductivePresentation

namespace GeoEleven

/-- Compact existence, tensor and metric correspondence, and stability under the
identity component for a reductive homogeneous space. -/
theorem reductivePresentation :
    Specs.GeoEleven.ReductivePresentation.reductivePresentationType := by
  intro E G _ _ _ _ _ _ _ _ _ _ H hH
  refine ⟨compactSubgroup_reductivePresentation (E := E) H, ?_, ?_⟩
  · intro P
    exact reductiveTensorCorrespondence (E := E) P
  · intro m hCompl hBracket h hh
    exact adjointPreservesComplement (E := E) H hH m hCompl hBracket h hh

end GeoEleven
