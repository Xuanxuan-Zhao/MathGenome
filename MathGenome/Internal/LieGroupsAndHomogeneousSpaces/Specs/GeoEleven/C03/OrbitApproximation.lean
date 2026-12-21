import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.RealCoefficientKernels
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.SmoothActions
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.HaarProbability
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open Set MeasureTheory
open scoped ContDiff Manifold

namespace Specs.GeoEleven.C03.OrbitApproximation

open RealCoefficientKernels
open Specs.AN06.Groups.Haar (compactHaar_expected)

/-- Averaging inverse orbit translates by a real matrix coefficient kernel approximates a
smooth map uniformly and in full first coordinate derivatives on finitely many compact
chart pieces. The model allows ordinary boundary, with derivatives taken within the chart
target as linear maps on the full model space. The finite dimensional real normed target
allows in particular the Euclidean target of C03.10. -/
def orbitApproximationType : Prop :=
  ∀ {A E H G M V : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace A G] [IsManifold 𝓘(ℝ, A) ∞ G]
    [LieGroup 𝓘(ℝ, A) ∞ G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace H] [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace H M] [MulAction G M]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    [ContMDiffSMul 𝓘(ℝ, A) I ∞ G M]
    (i : M → V), ContMDiff I 𝓘(ℝ, V) ∞ i →
    ∀ (n : ℕ) (chart : Fin n → OpenPartialHomeomorph M H) (K : Fin n → Set E),
      (∀ k, chart k ∈ IsManifold.maximalAtlas I ∞ M) →
      (∀ k, IsCompact (K k)) →
      (∀ k, K k ⊆ ((chart k).extend I).target) →
      ∀ ε : ℝ, 0 < ε →
      ∃ p : C(G, ℝ), IsRealCoefficientKernel p ∧
        let j : M → V := fun x => ∫ h, p h • i (h⁻¹ • x) ∂compactHaar_expected G
        (∀ x, ‖j x - i x‖ < ε) ∧
        ∀ k, ∀ y ∈ K k,
          let c := (chart k).extend I
          DifferentiableWithinAt ℝ (j ∘ c.symm) c.target y ∧
          ‖fderivWithin ℝ (j ∘ c.symm) c.target y -
            fderivWithin ℝ (i ∘ c.symm) c.target y‖ < ε

end Specs.GeoEleven.C03.OrbitApproximation
