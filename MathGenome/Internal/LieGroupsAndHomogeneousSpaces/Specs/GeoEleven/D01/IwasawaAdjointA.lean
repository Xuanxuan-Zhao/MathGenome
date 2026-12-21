import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.AdjointCover
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.IwasawaAlgebra

open scoped ContDiff Manifold

namespace Specs.GeoEleven.D01.IwasawaAdjointA

open AutomorphismLie (End coordinateNorm coordinateNormedSpace endComplete identityComponentValue)
open RestrictedRootDefs (isMaximalAbelianValue isRegularValue)

attribute [local instance] coordinateNorm coordinateNormedSpace endComplete
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

/-- The split abelian subgroup in the adjoint group. The hypotheses on the
ambient Lie group structure are the embedded structure and differential
identification supplied by the adjoint covering. -/
def AdjointA : Prop :=
  ∀ (L : Type*) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (d : CartanData.Data L) (a : Submodule ℝ L), isMaximalAbelianValue L d a →
    ∀ (H₀ : a), isRegularValue L a H₀ →
    ∀ (V : Submodule ℝ (End L)),
      let H := identityComponentValue L
      let J := 𝓘(ℝ, V)
      ∀ [ChartedSpace V H] [IsManifold J ∞ H] [LieGroup J ∞ H],
        letI := TangentLie.tangentLieRingValue (E := V) (G := H)
        letI := TangentLie.tangentLieAlgebraValue (E := V) (G := H)
        _root_.GeoEleven.SmoothEmbedding J 𝓘(ℝ, End L) (H.subtype : H → (End L)ˣ) →
        ∀ e : GroupLieAlgebra J H ≃ₗ⁅ℝ⁆ LieDerivation ℝ L L,
          (∀ v x, e v x =
            (show End L from mfderiv J 𝓘(ℝ, End L) (fun h : H => (h.val : End L)) 1 v) x) →
          ∃ B : Subgroup H,
            IsClosed ((fun h : H => h.val) '' (B : Set H)) ∧
            ∃ (W : Submodule ℝ V) (c : ChartedSpace W B),
              letI := c
              let K := 𝓘(ℝ, W)
              ∃ (_ : IsManifold K ∞ B) (_ : LieGroup K ∞ B),
                _root_.GeoEleven.SmoothEmbedding K J (B.subtype : B → H) ∧
                (Set.range (fun v : GroupLieAlgebra K B =>
                    e (LieGroups.groupHomDifferentialValue B.subtype v)) =
                  Set.range (fun x : a => LieDerivation.ad ℝ L (x : L))) ∧
                ∃ φ : Diffeomorph 𝓘(ℝ, a) K a B ∞,
                  ∀ x, ((φ x).val.val : End L) =
                    NormedSpace.exp (LieDerivation.ad ℝ L (x : L)).toLinearMap.toContinuousLinearMap

end Specs.GeoEleven.D01.IwasawaAdjointA
