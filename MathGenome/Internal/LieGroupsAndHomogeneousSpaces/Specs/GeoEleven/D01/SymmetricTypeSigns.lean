import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.IrreducibleRicci
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.SymmetricKilling
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.CartanData
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.SemisimpleAlgebra

open scoped ContDiff Manifold

namespace Specs.GeoEleven.D01.SymmetricTypeSigns

open Specs.GeoEleven.AffineDefs Specs.GeoEleven.CurvatureDefs
  Specs.GeoEleven.HolonomyDefs Specs.GeoEleven.LeviCivitaBasic
open Specs.GeoEleven.EffectiveSymmetricAlgebra Specs.GeoEleven.SymmetricKilling
open _root_.GeoEleven (RiemannianMetricData)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The Killing form and curvature signs at a point, using the effective bracket
and the fixed and negative summands of its involution. -/
def PointwiseSigns (g : RiemannianMetricData (M := M) 𝓘(ℝ, E))
    (R : CurvatureTensorData (M := M) 𝓘(ℝ, E)) (q : M) (c : ℝ)
    (D : Model (R.val q) (fun x y ↦ g.inner q x y)) : Prop :=
  let V := TangentSpace 𝓘(ℝ, E) q
  letI := D.lieRing
  letI := D.lieAlgebra
  let B := killingForm D
  LieAlgebra.radical ℝ (D.isotropy × V) = ⊥ ∧
  (∀ X Y : V, curvatureFormValue g R q X Y Y X =
    -B (D.bracket (0, X) (0, Y)) (D.bracket (0, X) (0, Y)) / (2 * c)) ∧
  (0 < c →
    (∀ u : D.isotropy × V, u ≠ 0 → B u u < 0) ∧
    (∀ X : V, X ≠ 0 → 0 < ricciValue R q X X) ∧
    (∀ X Y : V, ∀ h : LinearIndependent ℝ ![X, Y], 0 ≤ sectionalCurvatureValue g R q X Y h)) ∧
  (c < 0 →
    (∀ A : D.isotropy, A ≠ 0 → B (A, 0) (A, 0) < 0) ∧
    (∀ X : V, X ≠ 0 → 0 < B (0, X) (0, X)) ∧
    (∃ d : CartanData.Data (D.isotropy × V), d.theta = D.involution) ∧
    (∀ X : V, X ≠ 0 → ricciValue R q X X < 0) ∧
    (∀ X Y : V, ∀ h : LinearIndependent ℝ ![X, Y], sectionalCurvatureValue g R q X Y h ≤ 0))

/-- A connected nonflat manifold with parallel curvature and irreducible tangent
holonomy has one nonzero Ricci scalar and the corresponding type at every point. -/
def classificationType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : RiemannianMetricData (M := M) 𝓘(ℝ, E))
    (C : AffineConnectionValue (M := M) 𝓘(ℝ, E))
    (R : CurvatureTensorData (M := M) 𝓘(ℝ, E))
    (hC : IsLeviCivitaValue g C),
    RepresentsAffineCurvatureValue C R → HasParallelCurvatureValue C R → ¬ IsFlatValue R →
    ∀ p : M, HolonomyIrreducibleAtValue g C hC p →
      ∃ c : ℝ, c ≠ 0 ∧
        (∀ q : M, ∀ X Y : TangentSpace 𝓘(ℝ, E) q, ricciValue R q X Y = c * g.inner q X Y) ∧
        ∀ q : M, ∃ D : Model (R.val q) (fun X Y ↦ g.inner q X Y), PointwiseSigns g R q c D

end Specs.GeoEleven.D01.SymmetricTypeSigns
