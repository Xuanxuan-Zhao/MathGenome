import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RegularEvaluation
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RegularTraceUnit
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RegularStalkDetection

open CategoryTheory

universe u

namespace GeoVolumeTwo.RegularEvaluation

/-- The global evaluation map is invertible on shifted structure sheaves.
Stalk detection extends this to the whole unbounded derived category. -/
theorem comparison : Specs.GeoVolumeTwo.RegularEvaluation.comparison.{u} := by
  intro Z X i _ c cover _ P R a d D hD _ _ _ top
  obtain ⟨η, hη⟩ := traceUnit i c cover P R a d hD top
  have : IsIso η := detection i c cover P R a d hD top η hη
  exact ⟨asIso η⟩

end GeoVolumeTwo.RegularEvaluation
