import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GComplexData

namespace A056.Geometry.GPlanarIncidenceSpec

def boundaryEdges : Prop :=
  ∀ {C : Set (Set (E 2))} {P : Set (E 2)}, IsTriangulation C P →
    Convex ℝ P → (interior P).Nonempty →
    let B := {F ∈ C | affineDim F = 1 ∧ F ⊆ frontier P}
    ⋃₀ B = frontier P ∧ B.ncard = (complexVertices C ∩ frontier P).ncard

def edgeIncidence : Prop :=
  ∀ {C : Set (Set (E 2))} {P : Set (E 2)}, IsTriangulation C P →
    Convex ℝ P → (interior P).Nonempty →
    ∀ F ∈ C, affineDim F = 1 →
    let T := {D ∈ C | affineDim D = 2 ∧ F ⊆ D}
    (F ⊆ frontier P → T.ncard = 1) ∧ (¬ F ⊆ frontier P → T.ncard = 2)

def sectors : Prop :=
  ∀ {C : Set (Set (E 2))} {P : Set (E 2)}, IsTriangulation C P →
    Convex ℝ P → (interior P).Nonempty →
    ∀ x ∈ complexVertices C, ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r < ε →
    let S := Metric.sphere x r
    let T := {D ∈ C | affineDim D = 2 ∧ x ∈ D}
    (∀ D ∈ C, (S ∩ D).Nonempty → x ∈ D) ∧
    S ∩ P = ⋃ D ∈ T, S ∩ D ∧
    ∀ D ∈ T, ∀ G ∈ T, D ≠ G → (S ∩ (D ∩ G)).Nonempty →
      D ∩ G ∈ C ∧ affineDim (D ∩ G) = 1 ∧ x ∈ D ∩ G ∧
      (S ∩ (D ∩ G)).Subsingleton

end A056.Geometry.GPlanarIncidenceSpec
