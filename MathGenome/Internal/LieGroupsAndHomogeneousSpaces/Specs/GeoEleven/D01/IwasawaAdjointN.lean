import Mathlib.Algebra.Lie.AdjointAction.Derivation
import Mathlib.Analysis.Normed.Operator.NormedSpace
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.AutomorphismLie
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.IwasawaAlgebra

open scoped ContDiff Manifold

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Specs.GeoEleven.D01.IwasawaAdjointN

open Specs.GeoEleven.AutomorphismLie
open RestrictedRootDefs

attribute [local instance] coordinateNorm coordinateNormedSpace endComplete

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

/-- The infinitesimal adjoint, in the same endomorphism space as the adjoint group. -/
def adEnd (x : L) : End L := (LieDerivation.ad ℝ L x).toLinearMap.toContinuousLinearMap

/-- The exponential of the infinitesimal adjoint, as an invertible endomorphism. -/
def expAd (x : L) : (End L)ˣ :=
  letI : NormedAlgebra ℚ (End L) := NormedAlgebra.restrictScalars ℚ ℝ _
  (NormedSpace.isUnit_exp (adEnd x)).unit

/-- The adjoint exponential lands in the identity component of the automorphism group. -/
def expAd_memType : Prop :=
  ∀ {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] (x : L),
    expAd x ∈ identityComponentValue L

/-- The positive-root subgroup in the adjoint group. The topology and group operations
are inherited. The Lie algebra identification is read through the differential of
the inclusion into endomorphisms. The theorem applies to the embedded atlas furnished
by the adjoint covering. -/
def adjointNType : Prop :=
  ∀ {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (d : CartanData.Data L) (a : Submodule ℝ L) (_ : isMaximalAbelianValue L d a)
    (H₀ : a), isRegularValue L a H₀ →
    let H := identityComponentValue L
    ∀ (A : Submodule ℝ (End L)) [ChartedSpace A H] [LieGroup 𝓘(ℝ, A) ∞ H],
    _root_.GeoEleven.SmoothEmbedding 𝓘(ℝ, A) 𝓘(ℝ, End L) (H.subtype : H → (End L)ˣ) →
    ∃ (n : LieSubalgebra ℝ L) (N : Subgroup H),
      n.toSubmodule = IwasawaAlgebra.positiveSubspaceValue L a H₀ ∧
      IsClosed (N : Set H) ∧
      (∀ g : H, g ∈ N ↔ ∃ x : n, expAd (x : L) = g.val) ∧
      ∃ (B : Submodule ℝ A) (c : ChartedSpace B N),
        letI := c
        ∃ lg : LieGroup 𝓘(ℝ, B) ∞ N,
          letI := lg
          letI := TangentLie.tangentLieRingValue (E := B) (G := N)
          letI := TangentLie.tangentLieAlgebraValue (E := B) (G := N)
          _root_.GeoEleven.SmoothEmbedding 𝓘(ℝ, B) 𝓘(ℝ, A) (N.subtype : N → H) ∧
          (∃ e : Diffeomorph 𝓘(ℝ, ↥n.toSubmodule) 𝓘(ℝ, B) ↥n.toSubmodule N ∞,
            ∀ x : n.toSubmodule, (e x).val.val = expAd (x : L)) ∧
          (∃ e : GroupLieAlgebra 𝓘(ℝ, B) N ≃ₗ⁅ℝ⁆ n,
            ∀ v, (show End L from mfderiv 𝓘(ℝ, B) 𝓘(ℝ, End L)
              (fun g : N => (g.val.val : End L)) 1 v) = adEnd (e v : L)) ∧
          (∀ (x : a) (s : H), s.val = expAd (x : L) →
            ∀ g : H, s * g * s⁻¹ ∈ N ↔ g ∈ N)

end Specs.GeoEleven.D01.IwasawaAdjointN
