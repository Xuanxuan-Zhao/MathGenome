import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.IwasawaSolvable

open scoped ContDiff Manifold

noncomputable section

namespace Specs.GeoEleven.D01.IwasawaAdjointProduct

open AutomorphismLie RestrictedRootDefs
open IwasawaAdjointN (expAd)

attribute [local instance] coordinateNorm coordinateNormedSpace endComplete
set_option backward.isDefEq.respectTransparency false

universe u

/-- Iwasawa multiplication in the identity component of the automorphism group,
for the embedded structures on that component and its Cartan fixed subgroup. -/
def adjointProductType : Prop :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (d : CartanData.Data L) (a : Submodule ℝ L), isMaximalAbelianValue L d a →
    ∀ (H₀ : a), isRegularValue L a H₀ →
    let H := identityComponentValue L
    let K := AdjointPolar.compactSubgroupValue d
    ∀ (V W : Submodule ℝ (End L))
      [ChartedSpace V H] [LieGroup 𝓘(ℝ, V) ∞ H]
      [ChartedSpace W K] [LieGroup 𝓘(ℝ, W) ∞ K],
      _root_.GeoEleven.SmoothEmbedding 𝓘(ℝ, V) 𝓘(ℝ, End L) (H.subtype : H → (End L)ˣ) →
      _root_.GeoEleven.SmoothEmbedding 𝓘(ℝ, W) 𝓘(ℝ, End L) (K.subtype : K → (End L)ˣ) →
      ∃ A N : Subgroup H,
        (∀ g : H, g ∈ A ↔ ∃ x : a, expAd (x : L) = g.val) ∧
        (∀ g : H, g ∈ N ↔ ∃ y : IwasawaAlgebra.positiveSubspaceValue L a H₀,
          expAd (y : L) = g.val) ∧
        ∃ (VA VN : Submodule ℝ V) (cA : ChartedSpace VA A) (cN : ChartedSpace VN N),
          letI := cA
          letI := cN
          ∃ (gA : LieGroup 𝓘(ℝ, VA) ∞ A) (gN : LieGroup 𝓘(ℝ, VN) ∞ N),
            letI := gA
            letI := gN
            _root_.GeoEleven.SmoothEmbedding 𝓘(ℝ, VA) 𝓘(ℝ, V) (A.subtype : A → H) ∧
            _root_.GeoEleven.SmoothEmbedding 𝓘(ℝ, VN) 𝓘(ℝ, V) (N.subtype : N → H) ∧
            ∃ e : Diffeomorph (𝓘(ℝ, W).prod (𝓘(ℝ, VA).prod 𝓘(ℝ, VN)))
                𝓘(ℝ, V) (K × A × N) H ∞,
              ∀ p, (e p).val = p.1.val * p.2.1.val.val * p.2.2.val.val

end Specs.GeoEleven.D01.IwasawaAdjointProduct
