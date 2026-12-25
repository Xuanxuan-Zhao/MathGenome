import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOSplitting
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Partitions

namespace JointGeometry.Bordism.Specs.Expected

open JointGeometry.EMSpaces.Specs (F₂)
open _root_.Specs.JointGeometry.GEO13 (hilbertProduct bordismParts RestrictedPartition)

/-- The degree series of the finite-dimensional unoriented smooth bordism groups,
with its restricted-partition interpretation in every degree. -/
def dimensionSeries : Prop :=
  (∀ d : ℕ, FiniteDimensional F₂ (JointGeometry.Bordism.N d)) ∧
  PowerSeries.mk (fun d => (Module.finrank F₂ (JointGeometry.Bordism.N d) : ℤ)) =
    hilbertProduct bordismParts ∧
  (∀ d : ℕ, Module.finrank F₂ (JointGeometry.Bordism.N d) =
    Nat.card (RestrictedPartition bordismParts d)) ∧
  Module.finrank F₂ (JointGeometry.Bordism.N 0) = 1

end JointGeometry.Bordism.Specs.Expected
