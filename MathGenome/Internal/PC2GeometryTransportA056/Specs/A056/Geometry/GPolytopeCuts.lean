import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GComplexData

open scoped RealInnerProductSpace
universe u
namespace A056.Geometry.GPolytopeCuts
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- S selects the lower side of each plane, with both sides closed. -/
def piece (P : Set V) (H S : Set (V × ℝ)) : Set V :=
  {x ∈ P | ∀ h ∈ H, (h ∈ S → ⟪h.1, x⟫ ≤ h.2) ∧ (h ∉ S → h.2 ≤ ⟪h.1, x⟫)}

def subdivision (C : Set (Set V)) (H : Set (V × ℝ)) : Set (Set V) :=
  {F | ∃ P ∈ C, ∃ S ⊆ H, IsFace (piece P H S) F ∧ F.Nonempty}

/-- A full ambient presentation, allowing pairs of opposite rows for equations. -/
def presents (H : Set (V × ℝ)) (P : Set V) : Prop :=
  ∃ R ⊆ H, ∀ x, x ∈ P ↔ ∀ h ∈ R, ⟪h.1, x⟫ ≤ h.2

def refines (C : Set (Set V)) (H : Set (V × ℝ)) : Prop :=
  IsPolytopeComplex (subdivision C H) ∧
  complexSupport (subdivision C H) = complexSupport C ∧
  ∀ P ∈ C, ∀ F, IsFace P F →
    ∃ D, IsSubcomplex D (subdivision C H) ∧ complexSupport D = F

namespace Spec
def single : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P : Set V} {H : Set (V × ℝ)}, IsPolytope P → H.Finite → refines {P} H

def complex : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : Set (Set V)} {H : Set (V × ℝ)}, IsPolytopeComplex C → H.Finite → refines C H

def common : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : Set (Set V)}, C.Finite → (∀ P ∈ C, IsPolytope P) →
    ∃ H : Set (V × ℝ), H.Finite ∧ (∀ P ∈ C, presents H P) ∧ refines C H
end Spec
end A056.Geometry.GPolytopeCuts
