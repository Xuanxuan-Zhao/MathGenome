import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.SymmetricEigenspaces
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.GlobalSymmetryDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.Isotropy

open scoped ContDiff Manifold

namespace Specs.GeoEleven.SymmetricPairIsometries

open _root_.GeoEleven

/-- On the smooth left-coset space of a symmetric pair, every invariant metric
admits the translated symmetry at each coset. Taking `a = 1` gives the
symmetry induced by the automorphism at the identity coset. -/
def symmetricPairIsometriesType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (σ : G ≃* G), Function.Involutive σ → ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ σ →
    ∀ (H : Subgroup G), SymmetricEigenspaces.ContainsFixedIdentityComponent σ H →
    H ≤ SymmetricEigenspaces.fixedSubgroupValue σ →
    ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      [T2Space (G ⧸ H)] [SecondCountableTopology (G ⧸ H)]
      [ChartedSpace F (G ⧸ H)] [IsManifold 𝓘(ℝ, F) ∞ (G ⧸ H)],
      SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, F) (QuotientGroup.mk : G → G ⧸ H) →
      ∀ (g : RiemannianMetricData (M := G ⧸ H) 𝓘(ℝ, F)),
      (∀ (b : G) (q : G ⧸ H) (v w : TangentSpace 𝓘(ℝ, F) q),
        let L : G ⧸ H → G ⧸ H := fun y => b • y
        let D := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) L q
        g.inner (L q) (D v) (D w) = g.inner q v w) →
      ∀ a : G, ∃ s : RiemannianDefs.RiemannianIsometryValue g g,
        GlobalSymmetryDefs.IsPointSymmetryValue g (QuotientGroup.mk a) s ∧
          ∀ x : G, s.val (QuotientGroup.mk x) = QuotientGroup.mk (a * σ (a⁻¹ * x))

end Specs.GeoEleven.SymmetricPairIsometries
