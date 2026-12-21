import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.EffectiveSymmetricAlgebra
import Mathlib.Algebra.Lie.Killing

open scoped ContDiff Manifold
open Specs.GeoEleven.EffectiveSymmetricAlgebra Specs.GeoEleven.CurvatureDefs
open _root_.GeoEleven (RiemannianMetricData)

namespace Specs.GeoEleven.SymmetricKilling

section Algebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {R : V →ₗ[ℝ] V →ₗ[ℝ] Module.End ℝ V} {g : V → V → ℝ}

/-- The Killing form for the accepted bracket on the effective symmetric algebra. -/
noncomputable abbrev killingForm (D : Model R g) :
    (D.isotropy × V) →ₗ[ℝ] (D.isotropy × V) →ₗ[ℝ] ℝ :=
  letI := D.lieRing
  letI := D.lieAlgebra
  _root_.killingForm ℝ (D.isotropy × V)

/-- The positive and negative involution summands are orthogonal. -/
def orthogonalType : Prop :=
  ∀ {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {R : V →ₗ[ℝ] V →ₗ[ℝ] Module.End ℝ V} {g : V → V → ℝ}
    (D : Model R g) (A : D.isotropy) (X : V),
    killingForm D (A, 0) (0, X) = 0

end Algebra

section Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The Killing form is negative definite on the isotropy algebra. -/
def negativeType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : RiemannianMetricData (M := M) 𝓘(ℝ, E))
    (R : CurvatureTensorData (M := M) 𝓘(ℝ, E)) (p : M)
    (D : Model (R.val p) (fun x y ↦ g.inner p x y))
    (A : D.isotropy), A ≠ 0 → killingForm D (A, 0) (A, 0) < 0

/-- The tangent block of the Killing form is minus twice the Ricci contraction,
with the curvature and Ricci conventions of the source. -/
def ricciType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : RiemannianMetricData (M := M) 𝓘(ℝ, E))
    (R : CurvatureTensorData (M := M) 𝓘(ℝ, E)) (p : M)
    (D : Model (R.val p) (fun x y ↦ g.inner p x y))
    (X Y : TangentSpace 𝓘(ℝ, E) p),
    killingForm D (0, X) (0, Y) = -2 * ricciValue R p X Y

end Geometry
end Specs.GeoEleven.SymmetricKilling
