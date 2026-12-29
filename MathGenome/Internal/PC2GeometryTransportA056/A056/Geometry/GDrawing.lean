import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GDrawing

noncomputable section
universe u

namespace A056.GDrawing

-- Keep downstream statements and implementations on the shared drawing type.
abbrev planeCoordinates := A056.planeCoordinates
abbrev PlaneDrawing {V : Type u} [Finite V] (G : SimpleGraph V) := A056.PlaneDrawing G

variable {V : Type u} [Finite V] {G : SimpleGraph V} (D : PlaneDrawing G)

abbrev edgeInterior := D.edgeInterior
abbrev TransverseAt := D.TransverseAt
abbrev Good := D.Good
abbrev crossings := D.crossings
abbrev crossingCount := D.crossingCount

end A056.GDrawing
