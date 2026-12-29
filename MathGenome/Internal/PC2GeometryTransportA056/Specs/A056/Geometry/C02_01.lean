import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolyRows

universe u v
namespace A056.Geometry.C02_01Spec

open VariationalNotes.ConvexGeometry in
def fourierMotzkin : Prop :=
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E]
    (s : Finset ((ℝ × E) →ᵃ[ℝ] ℝ)) (x : E),
    (∃ t : ℝ, ∀ a ∈ s, a (t, x) ≤ 0) ↔
      (∀ a ∈ s, scalarCoefficient a = 0 → scalarResidual a x ≤ 0) ∧
      (∀ a ∈ s, scalarCoefficient a < 0 → ∀ b ∈ s,
        0 < scalarCoefficient b → scalarBound a x ≤ scalarBound b x)

def projection : Prop :=
  ∀ {E : Type u} {F : Type v} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (P : Set (E × F)), VariationalNotes.ConvexGeometry.IsPolyhedron P →
      IsPolyhedron (Prod.snd '' P)

def affineImage : Prop :=
  ∀ {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E →ᵃ[ℝ] F) {P : Set E}, IsPolyhedron P → IsPolyhedron (f '' P)

def coordinateProjection : Prop :=
  ∀ {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]
    (p : κ → ι) {P : Set (EuclideanSpace ℝ ι)}, IsPolyhedron P →
    IsPolyhedron ((fun x : EuclideanSpace ℝ ι =>
      (WithLp.toLp 2 (fun j => x (p j)) : EuclideanSpace ℝ κ)) '' P)

end A056.Geometry.C02_01Spec
