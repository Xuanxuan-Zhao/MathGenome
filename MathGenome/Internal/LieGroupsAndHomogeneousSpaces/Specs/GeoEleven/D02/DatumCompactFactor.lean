import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.DatumCompactForm
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.MarkedIntegration
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.RealRootComparison
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.TorusDefs
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

open scoped ContDiff Manifold

namespace Specs.GeoEleven.D02.DatumCompactFactor

open _root_.GeoEleven.D02
open IntegralRootDatum IntegralDatumSpecs DatumSimpleBasesSpecs
open DatumCompactFormSpecs (periodScalar)
open Specs.GeoEleven.C05.AdjointWeights (complexSubalgebra)
open Specs.GeoEleven.C05.RealRootComparison (cartanPoint)
open Specs.LieAlgebrasAndRepresentations.RootDecomposition (rootSet_value)
open Specs.LieAlgebrasAndRepresentations.RootForm (coroot_value)

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The semisimple factor in D02.08. The maximal torus is the exponential
image of the marked coroot span. Its complex adjoint roots and algebraic
coroots are compared in full-turn units, and its periods are exactly the image
of the integral coroot lattice in the coroot span. -/
def realizationType : Prop :=
  ∀ {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ] (D : IntegralRootDatum Λ),
    ∃ (E K : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (_ : Group K) (_ : TopologicalSpace K)
      (_ : T2Space K) (_ : SecondCountableTopology K) (_ : ConnectedSpace K)
      (_ : SimplyConnectedSpace K) (_ : ChartedSpace E K)
      (_ : IsManifold 𝓘(ℝ, E) ∞ K) (_ : LieGroup 𝓘(ℝ, E) ∞ K)
      (_ : CompactSpace K),
      let L := GroupLieAlgebra 𝓘(ℝ, E) K
      letI := TangentLie.tangentLieRingValue (E := E) (G := K)
      letI := TangentLie.tangentLieAlgebraValue (E := E) (G := K)
      LieAlgebra.radical ℝ L = ⊥ ∧
      ∃ (T : Subgroup K) (A : LieSubalgebra ℝ L)
        (j : corootSpan D.coroots ≃ₗ[ℝ] A),
        TorusDefs.IsMaximalTorusValue T ∧
        (A : Set L) = ClosedDirections.directionsValue T ∧
        (T : Set K) = Exponential.expValue '' (A : Set L) ∧
        (∀ y : corootSpan D.coroots,
          Exponential.expValue (G := K) (j y : L) = 1 ↔
            y.val ∈ (corootLatticeValue D).map toReal) ∧
        let H := complexSubalgebra A
        ∃ r : D.roots ≃ rootSet_value H,
          (∀ (α : D.roots) (y : corootSpan D.coroots),
            (r α).val (cartanPoint A 1 (j y)) =
              periodScalar * (restrictRoot D.coroots α.val y : ℂ)) ∧
          (∀ α : D.roots, cartanPoint A 1 (j (corootVector D α)) =
            periodScalar • coroot_value H (r α).val)

end Specs.GeoEleven.D02.DatumCompactFactor
