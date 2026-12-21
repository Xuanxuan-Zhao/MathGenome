import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.HolonomyDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.CurvatureDefs
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.ImmersedSubgroup
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.AmbroseSinger

open scoped Manifold ContDiff Matrix

namespace Specs.GeoEleven.TransportedCurvatureSpan
universe u

open _root_.GeoEleven (RiemannianMetricData)
open Specs.GeoEleven.AffineDefs Specs.GeoEleven.HolonomyDefs Specs.GeoEleven.CurvatureDefs
open SmoothManifolds.ModelData (Euclidean)
open Specs.Geo0702.Core.OrthogonalGroup (O Mat dim)

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The real linear span of the curvature endomorphisms transported back to
the base point along all piecewise smooth paths. -/
def spanValue [FiniteDimensional ℝ E]
    (C : AffineConnectionValue (M := M) 𝓘(ℝ, E))
    (R : CurvatureTensorData (M := M) 𝓘(ℝ, E)) (p : M) :
    Submodule ℝ (TangentSpace 𝓘(ℝ, E) p →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) p) :=
  Submodule.span ℝ {A | ∃ (q : M) (a b : ℝ) (γ : BasedSmoothPathValue 𝓘(ℝ, E) a b p q)
      (x y : TangentSpace 𝓘(ℝ, E) q)
      (P : TangentSpace 𝓘(ℝ, E) p ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, E) q),
    (∀ v, IsParallelTransportValue C γ v (P v)) ∧
      A = P.symm.arrowCongr P.symm (R.val q x y)}

abbrev spanType := type_of% @spanValue

/-- The loop transports, in an orthonormal frame, form a connected immersed
Lie subgroup. Its identity differential in matrix entries, expressed in the
original tangent fiber, has image equal to the transported curvature span. -/
def transportedCurvatureSpanType : Prop :=
  ∀ {E : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E]
    [SimplyConnectedSpace M]
    (g : RiemannianMetricData (M := M) 𝓘(ℝ, E))
    (C : AffineConnectionValue (M := M) 𝓘(ℝ, E))
    (hC : IsLeviCivitaConnectionValue g C)
    (R : CurvatureTensorData (M := M) 𝓘(ℝ, E)),
    RepresentsAffineCurvatureValue C R → ∀ p : M,
    let r := Module.finrank ℝ E
    ∃ (e : Euclidean r ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, E) p)
      (J : Subgroup (ULift.{u} (O r))) (k : ℕ) (t : TopologicalSpace J),
      letI : TopologicalSpace J := t
      ∃ (c₁ : ChartedSpace (Euclidean k) J)
        (c₂ : ChartedSpace (Euclidean (dim r)) (ULift.{u} (O r))),
        letI := c₁
        letI := c₂
        ∃ (_ : T2Space J) (_ : SecondCountableTopology J)
          (_ : T2Space (ULift.{u} (O r))) (_ : SecondCountableTopology (ULift.{u} (O r)))
          (_ : IsManifold 𝓘(ℝ, Euclidean k) ∞ J)
          (_ : IsManifold 𝓘(ℝ, Euclidean (dim r)) ∞ (ULift.{u} (O r)))
          (_ : LieGroup 𝓘(ℝ, Euclidean k) ∞ J)
          (_ : LieGroup 𝓘(ℝ, Euclidean (dim r)) ∞ (ULift.{u} (O r)))
          (_ : ConnectedSpace J)
          (ι : Specs.GeoEleven.ImmersedSubgroup.Inclusion
            (Euclidean k) J (Euclidean (dim r)) (ULift.{u} (O r)))
          (B : TangentSpace 𝓘(ℝ, Euclidean (dim r)) (1 : ULift.{u} (O r)) →ₗ[ℝ] Mat r),
          (∀ x y, g.inner p (e x) (e y) = dotProduct x y) ∧
          ι.inclusion = J.subtype ∧
          (∀ A : TangentSpace 𝓘(ℝ, E) p ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, E) p,
            A ∈ fullHolonomyValue g C hC p ↔
              ∃ j : J, ∀ z : Euclidean r, A (e z) = e ((j.val.down : Mat r) *ᵥ z)) ∧
          (∀ v i j, B v i j =
            mfderiv 𝓘(ℝ, Euclidean (dim r)) 𝓘(ℝ, ℝ)
              (fun a : ULift.{u} (O r) => (a.down : Mat r) i j) 1 v) ∧
          LinearMap.range ((Specs.Geo0702.Holonomy.AmbroseSinger.matrixToFiber e).toLinearMap.comp
            (B.comp (mfderiv 𝓘(ℝ, Euclidean k) 𝓘(ℝ, Euclidean (dim r))
              (Subtype.val : J → ULift.{u} (O r)) 1).toLinearMap)) = spanValue C R p

end

end Specs.GeoEleven.TransportedCurvatureSpan
