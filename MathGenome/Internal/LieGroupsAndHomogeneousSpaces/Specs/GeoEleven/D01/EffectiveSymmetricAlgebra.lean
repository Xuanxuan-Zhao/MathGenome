import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.GenomeCurvature
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Subalgebra

open scoped ContDiff Manifold

namespace Specs.GeoEleven.EffectiveSymmetricAlgebra

open Specs.GeoEleven.AffineDefs Specs.GeoEleven.CurvatureDefs Specs.GeoEleven.LeviCivitaBasic
open _root_.GeoEleven (RiemannianMetricData)

scoped instance endLieRing {V : Type*} [AddCommGroup V] [Module ℝ V] :
    LieRing (Module.End ℝ V) := LieRing.ofAssociativeRing

section Algebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The span of the curvature operators, with the first two inputs fixed. -/
def curvatureSpan (R : V →ₗ[ℝ] V →ₗ[ℝ] Module.End ℝ V) :
    Submodule ℝ (Module.End ℝ V) :=
  Submodule.span ℝ (Set.range fun xy : V × V ↦ R xy.1 xy.2)

/-- The symmetric Lie algebra on the direct sum, using its ordinary product module. -/
structure Model (R : V →ₗ[ℝ] V →ₗ[ℝ] Module.End ℝ V)
    (g : V → V → ℝ) where
  isotropy : LieSubalgebra ℝ (Module.End ℝ V)
  span_eq : isotropy.toSubmodule = curvatureSpan R
  skewAdjoint : ∀ (A : isotropy) (x y : V),
    g (A.val x) y = -g x (A.val y)
  derivesCurvature : ∀ (A : isotropy) (x y : V),
    ⁅A.val, R x y⁆ = R (A.val x) y + R x (A.val y)
  bracket : (isotropy × V) →ₗ[ℝ] (isotropy × V) →ₗ[ℝ] (isotropy × V)
  bracket_first : ∀ u v, (bracket u v).1.val = ⁅u.1.val, v.1.val⁆ - R u.2 v.2
  bracket_second : ∀ u v, (bracket u v).2 = u.1.val v.2 - v.1.val u.2
  alternating : ∀ u, bracket u u = 0
  jacobi : ∀ u v w, bracket u (bracket v w) = bracket (bracket u v) w + bracket v (bracket u w)
  involution_bracket : ∀ u v,
    bracket (u.1, -u.2) (v.1, -v.2) = ((bracket u v).1, -(bracket u v).2)
  effective : ∀ A : isotropy, (∀ x : V, (bracket (A, 0) (0, x)).2 = 0) → A = 0

@[instance_reducible] def Model.lieRing {R : V →ₗ[ℝ] V →ₗ[ℝ] Module.End ℝ V}
    {g : V → V → ℝ} (D : Model R g) : LieRing (D.isotropy × V) where
  __ := (inferInstance : AddCommGroup (D.isotropy × V))
  bracket u v := D.bracket u v
  add_lie u v w := by
    change D.bracket (u + v) w = _
    rw [map_add, LinearMap.add_apply]
  lie_add u v w := map_add (D.bracket u) v w
  lie_self := D.alternating
  leibniz_lie := D.jacobi

@[instance_reducible] def Model.lieAlgebra {R : V →ₗ[ℝ] V →ₗ[ℝ] Module.End ℝ V}
    {g : V → V → ℝ} (D : Model R g) :
    @LieAlgebra ℝ (D.isotropy × V) _ D.lieRing :=
  letI := D.lieRing
  { toModule := (inferInstance : Module ℝ (D.isotropy × V))
    lie_smul := fun s u v ↦ map_smul (D.bracket u) s v }

def Model.involution {R : V →ₗ[ℝ] V →ₗ[ℝ] Module.End ℝ V}
    {g : V → V → ℝ} (D : Model R g) :
    @LieEquiv ℝ (D.isotropy × V) (D.isotropy × V) _ D.lieRing D.lieAlgebra
      D.lieRing D.lieAlgebra :=
  letI := D.lieRing
  letI := D.lieAlgebra
  { toFun := fun u ↦ (u.1, -u.2)
    invFun := fun u ↦ (u.1, -u.2)
    left_inv := fun u ↦ by simp
    right_inv := fun u ↦ by simp
    map_add' := fun u v ↦ Prod.ext rfl (neg_add _ _)
    map_smul' := fun s u ↦ Prod.ext rfl (smul_neg s u.2).symm
    map_lie' := fun {u v} ↦ (D.involution_bracket u v).symm }

end Algebra

/-- At every point of a Riemannian manifold with parallel curvature, the actual
Levi-Civita curvature defines the effective symmetric Lie algebra. -/
def constructionType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : RiemannianMetricData (M := M) 𝓘(ℝ, E))
    (C : AffineConnectionValue (M := M) 𝓘(ℝ, E))
    (R : CurvatureTensorData (M := M) 𝓘(ℝ, E)),
    IsLeviCivitaValue g C → RepresentsAffineCurvatureValue C R →
      HasParallelCurvatureValue C R → ∀ p : M, Nonempty (Model (R.val p) (fun x y ↦ g.inner p x y))

end Specs.GeoEleven.EffectiveSymmetricAlgebra
