import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.IwasawaAdjointA
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.IwasawaAdjointN
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.AdjointPolar

open scoped ContDiff Manifold

noncomputable section

namespace Specs.GeoEleven.D01.IwasawaSolvable

open AutomorphismLie
open RestrictedRootDefs
open IwasawaAdjointN (adEnd expAd)

attribute [local instance] coordinateNorm coordinateNormedSpace endComplete
set_option backward.isDefEq.respectTransparency false

universe u

/-- The product of the split and positive-root subgroups in the adjoint group. -/
def solvableType : Prop :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (d : CartanData.Data L) (a : Submodule ℝ L), isMaximalAbelianValue L d a →
    ∀ (H₀ : a), isRegularValue L a H₀ →
    let H := identityComponentValue L
    ∀ (V : Submodule ℝ (End L)) [ChartedSpace V H] [LieGroup 𝓘(ℝ, V) ∞ H],
      _root_.GeoEleven.SmoothEmbedding 𝓘(ℝ, V) 𝓘(ℝ, End L)
        (H.subtype : H → (End L)ˣ) →
      ∃ A N B : Subgroup H,
        (∀ g : H, g ∈ A ↔ ∃ x : a, expAd (x : L) = g.val) ∧
        (∀ g : H, g ∈ N ↔ ∃ y : IwasawaAlgebra.positiveSubspaceValue L a H₀,
          expAd (y : L) = g.val) ∧
        (∀ g : H, g ∈ B ↔ ∃ p : A × N, p.1.val * p.2.val = g) ∧
        IsClosed ((fun g : H => g.val) '' (B : Set H)) ∧
        (∀ b : B, b.val.val ∈ AdjointPolar.compactSubgroupValue d → b = 1) ∧
        ∃ (VA VN VB : Submodule ℝ V) (cA : ChartedSpace VA A)
          (cN : ChartedSpace VN N) (cB : ChartedSpace VB B),
          letI := cA
          letI := cN
          letI := cB
          ∃ (gA : LieGroup 𝓘(ℝ, VA) ∞ A) (gN : LieGroup 𝓘(ℝ, VN) ∞ N)
            (gB : LieGroup 𝓘(ℝ, VB) ∞ B),
            letI := gA
            letI := gN
            letI := gB
            _root_.GeoEleven.SmoothEmbedding 𝓘(ℝ, VA) 𝓘(ℝ, V) (A.subtype : A → H) ∧
            _root_.GeoEleven.SmoothEmbedding 𝓘(ℝ, VN) 𝓘(ℝ, V) (N.subtype : N → H) ∧
            _root_.GeoEleven.SmoothEmbedding 𝓘(ℝ, VB) 𝓘(ℝ, V) (B.subtype : B → H) ∧
            Set.range (fun v => (show End L from
              mfderiv 𝓘(ℝ, VB) 𝓘(ℝ, End L) (fun b : B => (b.val.val : End L)) 1 v)) =
                adEnd '' ((a ⊔ IwasawaAlgebra.positiveSubspaceValue L a H₀ : Submodule ℝ L) : Set L) ∧
            ∃ e : Diffeomorph (𝓘(ℝ, VA).prod 𝓘(ℝ, VN)) 𝓘(ℝ, VB) (A × N) B ∞,
              ∀ p, (e p).val = p.1.val * p.2.val

end Specs.GeoEleven.D01.IwasawaSolvable
