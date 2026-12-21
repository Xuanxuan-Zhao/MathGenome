import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.ClosedSubgroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

open scoped ContDiff Manifold

namespace Specs.GeoEleven.SplitKernel

open _root_.GeoEleven

/-- A smooth Lie homomorphism with a smooth normalized section is a submersion. -/
def submersionType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {F A : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [Group A] [TopologicalSpace A] [T2Space A]
    [SecondCountableTopology A] [ChartedSpace F A]
    [IsManifold 𝓘(ℝ, F) ∞ A] [LieGroup 𝓘(ℝ, F) ∞ A],
    ∀ (q : G →* A) (t : A → G),
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ q →
      ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ t →
      Function.RightInverse t q → t 1 = 1 →
      SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, F) (q : G → A)

/-- The closed embedded kernel has tangent algebra the differential kernel. The
section trivializes the total space as a product and retracts it onto the kernel. -/
def decompositionType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {F A : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [Group A] [TopologicalSpace A] [T2Space A]
    [SecondCountableTopology A] [ChartedSpace F A]
    [IsManifold 𝓘(ℝ, F) ∞ A] [LieGroup 𝓘(ℝ, F) ∞ A],
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    ∀ (q : G →* A) (t : A → G),
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ q →
      ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ t →
      Function.RightInverse t q → t 1 = 1 →
      IsClosed (q.ker : Set G) ∧
      ∃ L : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G),
        L.toSubmodule = (LieGroups.groupHomDifferentialValue (E := E) (F := F) q).ker ∧
        let K : Submodule ℝ E := L.toSubmodule
        ∃ c : ChartedSpace K q.ker,
          letI := c
          ∃ (m : IsManifold 𝓘(ℝ, K) ∞ q.ker) (g : LieGroup 𝓘(ℝ, K) ∞ q.ker),
            letI := m
            letI := g
            letI := TangentLie.tangentLieRingValue (E := K) (G := q.ker)
            letI := TangentLie.tangentLieAlgebraValue (E := K) (G := q.ker)
            SmoothEmbedding 𝓘(ℝ, K) 𝓘(ℝ, E) (q.ker.subtype : q.ker → G) ∧
            (∃ e : GroupLieAlgebra 𝓘(ℝ, K) q.ker ≃ₗ⁅ℝ⁆ L,
              ∀ v, (e v : GroupLieAlgebra 𝓘(ℝ, E) G) =
                LieGroups.groupHomDifferentialValue (E := K) (F := E) q.ker.subtype v) ∧
            (∃ d : Diffeomorph (𝓘(ℝ, K).prod 𝓘(ℝ, F)) 𝓘(ℝ, E) (q.ker × A) G ∞,
              (∀ p, d p = (p.1 : G) * t p.2) ∧
              (∀ x, ((d.symm x).1 : G) = x * (t (q x))⁻¹ ∧ (d.symm x).2 = q x)) ∧
            (ConnectedSpace G → ConnectedSpace q.ker) ∧
            (SimplyConnectedSpace G → SimplyConnectedSpace q.ker)

end Specs.GeoEleven.SplitKernel
