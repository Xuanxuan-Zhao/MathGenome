import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GComplexData

universe u
namespace A056.Geometry.Pulling
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def cells (D : Set (Set V)) (P : Set V) := {S ∈ D | S ⊆ P}

def First (r : V → V → Prop) (P : Set V) (v : V) : Prop :=
  v ∈ P.extremePoints ℝ ∧ ∀ w ∈ P.extremePoints ℝ, r v w

def Last (P : Set V) (v x y : V) : Prop :=
  y ∈ P ∧ x ∈ segment ℝ v y ∧ ∀ z ∈ P, y ∈ segment ℝ v z → z = y

def Ordered (C : Set (Set V)) (r : V → V → Prop) : Prop :=
  (∀ x ∈ complexVertices C, ∀ y ∈ complexVertices C, r x y ∨ r y x) ∧
  (∀ x ∈ complexVertices C, ∀ y ∈ complexVertices C, r x y → r y x → x = y) ∧
  (∀ x ∈ complexVertices C, ∀ y ∈ complexVertices C, ∀ z ∈ complexVertices C,
    r x y → r y z → r x z)

def triangulateType : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : Set (Set V)} (r : V → V → Prop), IsPolytopeComplex C → Ordered C r →
    ∃ D : Set (Set V), IsTriangulation D (complexSupport C) ∧
      complexVertices D = complexVertices C ∧
      (∀ S ∈ D, ∃ P ∈ C, S ⊆ P) ∧
      ∀ P ∈ C, IsTriangulation (cells D P) P ∧
        (∀ F, IsFace P F → IsTriangulation (cells D F) F) ∧
        (∀ S ∈ cells D P, (∀ T ∈ cells D P, S ⊆ T → T ⊆ S) → affineDim S = affineDim P) ∧
        ∃ v, First r P v ∧
          (∀ x ∈ P, x ≠ v → ∃! y, Last P v x y ∧ ∃ F, IsFacet P F ∧ v ∉ F ∧ y ∈ F) ∧
          ∀ S, S ∈ cells D P ↔ S = {v} ∨
            ∃ F, IsFacet P F ∧ v ∉ F ∧ ∃ T ∈ cells D F, S = T ∨ S = convexHull ℝ (insert v T)

end A056.Geometry.Pulling
