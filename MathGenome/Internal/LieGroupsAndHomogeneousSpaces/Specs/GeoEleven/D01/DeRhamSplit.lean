import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.HolonomyTransportBridge
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.HopfRinow

open scoped ContDiff Manifold
open Specs.GeoEleven.HolonomyDefs Specs.GeoEleven.LengthDistance
open Specs.GeoEleven.AffineDefs
open _root_.GeoEleven (RiemannianMetricData)

namespace Specs.GeoEleven.DeRhamSplit

universe u

/-- A nontrivial orthogonal splitting invariant under full based holonomy
is realized by the two axes of a pointed global Riemannian product. -/
def splitType : Prop :=
  ∀ {E : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [ConnectedSpace M] [SimplyConnectedSpace M]
    (g : RiemannianMetricData (M := M) 𝓘(ℝ, E))
    (C : AffineConnectionValue (M := M) 𝓘(ℝ, E)) (hC : IsLeviCivitaConnectionValue g C),
    completeDef g → ∀ (p : M) (U V : Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)),
    IsCompl U V → U ≠ ⊥ → V ≠ ⊥ →
    (∀ v ∈ U, ∀ w ∈ V, g.inner p v w = 0) →
    HolonomyInvariantValue g C hC p U → HolonomyInvariantValue g C hC p V →
    ∃ (k l : ℕ) (X Y : Type u) (_ : TopologicalSpace X) (_ : TopologicalSpace Y)
      (_ : T2Space X) (_ : T2Space Y) (_ : SecondCountableTopology X)
      (_ : SecondCountableTopology Y)
      (_ : ChartedSpace (Fin k → ℝ) X) (_ : ChartedSpace (Fin l → ℝ) Y)
      (_ : IsManifold 𝓘(ℝ, Fin k → ℝ) ∞ X) (_ : IsManifold 𝓘(ℝ, Fin l → ℝ) ∞ Y)
      (h : RiemannianMetricData (M := X) 𝓘(ℝ, Fin k → ℝ))
      (j : RiemannianMetricData (M := Y) 𝓘(ℝ, Fin l → ℝ))
      (a : X) (b : Y)
      (f : Diffeomorph (𝓘(ℝ, Fin k → ℝ).prod 𝓘(ℝ, Fin l → ℝ))
        𝓘(ℝ, E) (X × Y) M ∞),
      ConnectedSpace X ∧ ConnectedSpace Y ∧ SimplyConnectedSpace X ∧ SimplyConnectedSpace Y ∧
      completeDef h ∧ completeDef j ∧ IsRiemannianProductValue h j g f ∧
      ∃ hab : f (a, b) = p,
        LinearMap.range (hab ▸ (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E)
          (fun x => f (x, b)) a).toLinearMap) = U ∧
        LinearMap.range (hab ▸ (mfderiv 𝓘(ℝ, Fin l → ℝ) 𝓘(ℝ, E)
          (fun y => f (a, y)) b).toLinearMap) = V

end Specs.GeoEleven.DeRhamSplit
