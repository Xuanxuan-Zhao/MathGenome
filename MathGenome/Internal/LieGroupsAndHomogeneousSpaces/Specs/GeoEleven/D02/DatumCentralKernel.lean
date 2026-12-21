import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.DatumCompactFactor
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.DatumFullLattice
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.EmbeddedLie
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.VectorGroup
import Mathlib.LinearAlgebra.Projection

open scoped ContDiff Manifold

namespace Specs.GeoEleven.D02.DatumCentralKernel

open _root_.GeoEleven.D02
open IntegralRootDatum IntegralDatumSpecs DatumSimpleBasesSpecs
open DatumFullLatticeSpecs (realificationTopology)
open DatumCompactFormSpecs (periodScalar)
open Specs.GeoEleven.C05.AdjointWeights (complexSubalgebra)
open Specs.GeoEleven.C05.RealRootComparison (cartanPoint)
open Specs.LieAlgebrasAndRepresentations.RootDecomposition (rootSet_value)
open Specs.LieAlgebrasAndRepresentations.RootForm (coroot_value)

universe u

/-- The splitting in the realization of a root datum sends an element to
its central and semisimple torus coordinates, in that order. -/
noncomputable def split {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ]
    (D : IntegralRootDatum Λ) :
    Realification Λ ≃ₗ[ℝ] rootKernel D.roots × corootSpan D.coroots :=
  ((rootKernel D.roots).prodEquivOfIsCompl (corootSpan D.coroots) D.isCompl.symm).symm

set_option backward.isDefEq.respectTransparency false in
/-- The central kernel in the realization of a reduced integral root datum
in D02.08, with the torus and normalization of the semisimple factor retained. -/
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
        (let H := complexSubalgebra A
         ∃ r : D.roots ≃ rootSet_value H,
           (∀ (α : D.roots) (y : corootSpan D.coroots),
             (r α).val (cartanPoint A 1 (j y)) =
               periodScalar * (restrictRoot D.coroots α.val y : ℂ)) ∧
           (∀ α : D.roots, cartanPoint A 1 (j (corootVector D α)) =
             periodScalar • coroot_value H (r α).val)) ∧
        let F : Submodule ℝ E := A.toSubmodule
        ∃ (_ : ChartedSpace F T) (_ : IsManifold 𝓘(ℝ, F) ∞ T)
          (_ : LieGroup 𝓘(ℝ, F) ∞ T),
          _root_.GeoEleven.SmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) (T.subtype : T → K) ∧
          ∃ eT : GroupLieAlgebra 𝓘(ℝ, F) T ≃ₗ[ℝ] A,
            (∀ v, (eT v : L) = LieGroups.groupHomDifferentialValue T.subtype v) ∧
            let V := Realification Λ
            letI := D.finite
            letI := VectorGroup.basisNormValue V
            letI := VectorGroup.basisNormedSpaceValue V
            (inferInstance : TopologicalSpace V) = realificationTopology Λ ∧
            let Z := rootKernel D.roots
            letI := VectorGroup.chartedSpaceValue V
            letI := VectorGroup.chartedSpaceValue Z
            ∃ f : Multiplicative V →* Multiplicative Z × T,
              (∀ x : V, f (Multiplicative.ofAdd x) =
                (Multiplicative.ofAdd (split D x).1,
                  Exponential.expValue (eT.symm (j (split D x).2)))) ∧
              Function.Surjective f ∧
              IsLocalDiffeomorph 𝓘(ℝ, V) (𝓘(ℝ, Z).prod 𝓘(ℝ, F)) ∞ f ∧
              let lattice : Subgroup (Multiplicative V) := toReal.range.toAddSubgroup.toSubgroup
              let ΓT := lattice.map f
              let ι : Multiplicative Z × T →* Multiplicative Z × K :=
                (MonoidHom.id _).prodMap T.subtype
              let Γ := ΓT.map ι
              f ⁻¹' (ΓT : Set (Multiplicative Z × T)) = (lattice : Set _) ∧
              Γ ≤ Subgroup.center (Multiplicative Z × K) ∧
              IsClosed (ΓT : Set (Multiplicative Z × T)) ∧ IsDiscrete (ΓT : Set (Multiplicative Z × T)) ∧
              IsClosed (Γ : Set (Multiplicative Z × K)) ∧ IsDiscrete (Γ : Set (Multiplicative Z × K))

end Specs.GeoEleven.D02.DatumCentralKernel
