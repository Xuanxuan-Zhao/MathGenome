import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GLines

namespace A056

-- Reuse the canonical objects available to downstream specifications.
namespace GLines
noncomputable section
abbrev PlanarLine := A056.PlanarLine
abbrev incidenceCount := A056.incidenceCount
abbrev arrangementVertices := A056.arrangementVertices
abbrev arrangementEdges := A056.arrangementEdges
abbrev arrangementRegions := A056.arrangementRegions
end
end GLines

theorem PlanarLine.ext {l k : PlanarLine} (h : ∀ x, x ∈ l.val ↔ x ∈ k.val) : l = k :=
  Subtype.ext (SetLike.ext h)

@[simp] theorem incidenceCount_empty_points (L : Finset PlanarLine) :
    incidenceCount ∅ L = 0 := by simp [incidenceCount]

@[simp] theorem incidenceCount_empty_lines (P : Finset (E 2)) :
    incidenceCount P ∅ = 0 := by simp [incidenceCount]

end A056
