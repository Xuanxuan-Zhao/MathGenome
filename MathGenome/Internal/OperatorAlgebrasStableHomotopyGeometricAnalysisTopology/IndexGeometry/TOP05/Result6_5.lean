import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result6_5
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PrimeAdams

universe u
namespace IndexGeometry.TOP05.ModTwoAdams
open ModTwoAdamsSpec

theorem result : ModTwoAdamsSpec.result.{u} := by
  refine ⟨PrimeAdams.model two, ?_⟩
  intro P H R hH hR
  obtain ⟨coop, calculate⟩ := PrimeAdams.result P two H R hH hR
  refine ⟨coop, ?_⟩
  rintro X ⟨A, cell, retract⟩
  obtain ⟨F, loc, D, V, U, _, hcalc, algebraic, _⟩ :=
    calculate X ⟨A, Or.inl cell, retract⟩
  exact ⟨fun _ _ => rfl, F, loc, D, V, U, hcalc, algebraic⟩

end IndexGeometry.TOP05.ModTwoAdams
