import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.StableReduction

open HomotopicalAlgebra SSet.modelCategoryQuillen
namespace IndexGeometry.TOP08.Support.UnitSphereHornsSpec
open Stable.UnitSphere

def Horns : Prop := ∀ n : ℕ, Fibration (TopCat.toSSet.map (proj n))

def Smallness : Prop := ∀ n : ℕ, Extension.SmallLifts (TopCat.toSSet.map (proj n))

end IndexGeometry.TOP08.Support.UnitSphereHornsSpec
