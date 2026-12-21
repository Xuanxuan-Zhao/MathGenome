import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.EmbeddedCharts
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

open Set
open scoped ContDiff Manifold

namespace Specs.GeoEleven.RegularFiber

open _root_.GeoEleven

/-- A regular fiber has the induced topology and an adapted smooth atlas.
The derivative of its inclusion has image precisely the kernel of the map's derivative. -/
def regularFiberType : Prop :=
  ∀ {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ChartedSpace F N]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]
    (f : M → N) (y : N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f →
  let S := f ⁻¹' {y}
  (∀ x : S, Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x.val)) →
  let A := EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ F))
  let B := EuclideanSpace ℝ (Fin (Module.finrank ℝ F))
  ∃ c : ChartedSpace A S,
    IsSliceAtlas (E := E) B S c ∧
    (letI := c
     IsManifold 𝓘(ℝ, A) ∞ S ∧
     SmoothEmbedding 𝓘(ℝ, A) 𝓘(ℝ, E) (Subtype.val : S → M) ∧
     ∀ x : S, Set.range (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, E) (Subtype.val : S → M) x) =
       (LinearMap.ker (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x.val).toLinearMap : Set _))

/-- The same-fiber pairs of a submersion form an embedded manifold. Its tangent
vectors are the pairs on which the two differentials agree in the common target fiber. -/
def submersionFiberProductType : Prop :=
  ∀ {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ChartedSpace F N]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]
    (p : M → N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p →
    (∀ x, Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) p x)) →
  letI : ChartedSpace (E × E) (M × M) := prodChartedSpace E M E M
  let S : Set (M × M) := {q | p q.1 = p q.2}
  let A := EuclideanSpace ℝ (Fin (Module.finrank ℝ (E × E) - Module.finrank ℝ F))
  let B := EuclideanSpace ℝ (Fin (Module.finrank ℝ F))
  ∃ c : ChartedSpace A S,
    IsSliceAtlas (E := E × E) B S c ∧
    (letI := c
     IsManifold 𝓘(ℝ, A) ∞ S ∧
     SmoothEmbedding 𝓘(ℝ, A) 𝓘(ℝ, E × E) (Subtype.val : S → M × M) ∧
     ∀ x : S, Set.range (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, E × E) (Subtype.val : S → M × M) x) =
       {v | tangentSpaceCast (I := 𝓘(ℝ, F)) (p x.val.1) (p x.val.2)
           (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) p x.val.1 ((show E × E from v).1)) =
         mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) p x.val.2 ((show E × E from v).2)})

end Specs.GeoEleven.RegularFiber
