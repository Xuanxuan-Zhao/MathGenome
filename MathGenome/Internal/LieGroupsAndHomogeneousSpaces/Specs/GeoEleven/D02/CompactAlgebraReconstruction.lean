import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CompactSimpleRoots
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.MatchedSerreTriples

open scoped ContDiff Manifold TensorProduct

namespace Specs.GeoEleven.D02.CompactAlgebraReconstruction

open _root_.GeoEleven.D02
open IntegralRootDatum
open DatumSimpleBasesSpecs (corootVector)
open Specs.GeoEleven.C05.Complexification (space)
open Specs.GeoEleven.C05.AdjointWeights (complexSubalgebra)
open Specs.GeoEleven.C05.RealRootComparison (cartanPoint)
open Specs.LieAlgebrasAndRepresentations.RootDecomposition (rootSet_value)
open Specs.LieAlgebrasAndRepresentations.RootForm (coroot_value)

local notation "κ" => ((2 * Real.pi : ℝ) : ℂ) * Complex.I

/-- The full real extension of the specified period-lattice equivalence. -/
noncomputable def realExtension {Λ Λ' : Type*} [AddCommGroup Λ] [Module ℤ Λ]
    [AddCommGroup Λ'] [Module ℤ Λ'] (e : Λ ≃ₗ[ℤ] Λ') :
    Realification Λ ≃ₗ[ℝ] Realification Λ' :=
  LinearEquiv.baseChange ℤ ℝ Λ Λ' e

/-- Identify a period datum with the embedded torus Lie algebra. The root and
coroot equations are in the full-turn convention, and the common root kernel
maps onto the center. -/
def Realizes {Λ L : Type*} [AddCommGroup Λ] [Module ℤ Λ]
    [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] (datum : IntegralRootDatum Λ)
    (A : LieSubalgebra ℝ L) (f : Realification Λ ≃ₗ[ℝ] A) : Prop :=
  let D := LieAlgebra.derivedSeries ℝ L 1
  let C := A.comap D.incl
  letI : FiniteDimensional ℂ (space D) := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] D))
  let H := complexSubalgebra C
  let j := A.incl.toLinearMap.comp f.toLinearMap
  Submodule.map j (rootKernel datum.roots) = (LieAlgebra.center ℝ L).toSubmodule ∧
  ∃ (q : corootSpan datum.coroots ≃ₗ[ℝ] C) (r : datum.roots ≃ rootSet_value H),
    (∀ y : corootSpan datum.coroots, ((q y : D) : L) = j y.val) ∧
    (∀ α : datum.roots, ∀ y : corootSpan datum.coroots,
      (r α).val (cartanPoint C 1 (q y)) =
        κ * (restrictRoot datum.coroots α.val y : ℂ)) ∧
    (∀ α : datum.roots,
      cartanPoint C 1 (q (corootVector datum α)) = κ • coroot_value H (r α).val)

section
variable {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G] [ChartedSpace V G]
    [LieGroup 𝓘(ℝ, V) ∞ G]

local notation "L" => GroupLieAlgebra 𝓘(ℝ, V) G

noncomputable local instance : LieGroup 𝓘(ℝ, V) (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

abbrev torusSpace (A : LieSubalgebra ℝ L) : Submodule ℝ V :=
  A.toSubmodule

/-- The smooth torus and the differential of its inclusion. -/
structure TorusModel (T : Subgroup G) where
  algebra : LieSubalgebra ℝ L
  directions : (algebra : Set L) = ClosedDirections.directionsValue T
  atlas : ChartedSpace (torusSpace algebra) T
  lieGroup : letI := atlas
    LieGroup 𝓘(ℝ, (torusSpace algebra)) ∞ T
  embedding : letI := atlas
    _root_.GeoEleven.SmoothEmbedding 𝓘(ℝ, (torusSpace algebra))
      𝓘(ℝ, V) (T.subtype : T → G)
  differential : (torusSpace algebra) ≃ₗ[ℝ] algebra
  differential_apply : letI := atlas
    ∀ x, (differential x : L) = LieGroups.groupHomDifferentialValue
      (E := (torusSpace algebra)) (F := V) T.subtype x

variable {T : Subgroup G}

noncomputable def TorusModel.lattice (m : TorusModel (V := V) T) (hT : TorusDefs.IsMaximalTorusValue T) :
    Submodule ℤ (torusSpace m.algebra) :=
  letI := m.atlas
  letI : CommGroup T := { Subgroup.toGroup T with mul_comm := hT.1.2.2 }
  PeriodNormalization.periodLatticeValue (torusSpace m.algebra) T

/-- The datum of the modeled torus uses its actual period lattice. -/
structure PeriodDatum (m : TorusModel (V := V) T) (hT : TorusDefs.IsMaximalTorusValue T) where
  datum : IntegralRootDatum (m.lattice hT)
  extend : Realification (m.lattice hT) ≃ₗ[ℝ] (torusSpace m.algebra)
  extend_tmul : ∀ t x, extend (t ⊗ₜ[ℤ] x) = t • (x : (torusSpace m.algebra))
  realizes :
    letI := TangentLie.tangentLieRingValue (E := V) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := V) (G := G)
    letI : FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, V) G) := ‹FiniteDimensional ℝ V›
    Realizes datum m.algebra (extend.trans m.differential)

end

/-- Every maximal torus has a modeled period datum with the normalized root
and coroot identifications used by reconstruction. -/
def periodDatumType : Prop :=
  ∀ {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace V G] [IsManifold 𝓘(ℝ, V) ∞ G] [LieGroup 𝓘(ℝ, V) ∞ G]
    [CompactSpace G] [ConnectedSpace G],
    ∀ (T : Subgroup G) (hT : TorusDefs.IsMaximalTorusValue T),
      ∃ m : TorusModel (V := V) T, Nonempty (PeriodDatum m hT)

set_option maxHeartbeats 800000 in
/-- An isomorphism of the integral data of maximal tori extends to a real Lie
algebra isomorphism inducing the prescribed map on the entire torus. -/
def reconstructionType : Prop :=
  ∀ {V G V' G' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace V G] [IsManifold 𝓘(ℝ, V) ∞ G] [LieGroup 𝓘(ℝ, V) ∞ G]
    [CompactSpace G] [ConnectedSpace G]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
    [Group G'] [TopologicalSpace G'] [T2Space G'] [SecondCountableTopology G']
    [ChartedSpace V' G'] [IsManifold 𝓘(ℝ, V') ∞ G'] [LieGroup 𝓘(ℝ, V') ∞ G']
    [CompactSpace G'] [ConnectedSpace G'],
    letI := TangentLie.tangentLieRingValue (E := V) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := V) (G := G)
    letI := TangentLie.tangentLieRingValue (E := V') (G := G')
    letI := TangentLie.tangentLieAlgebraValue (E := V') (G := G')
    ∀ (T : Subgroup G) (T' : Subgroup G'),
      ∀ (hT : TorusDefs.IsMaximalTorusValue T) (hT' : TorusDefs.IsMaximalTorusValue T')
        (m : TorusModel (V := V) T) (m' : TorusModel (V := V') T') (a : PeriodDatum m hT) (a' : PeriodDatum m' hT')
        (σ : Iso a.datum a'.datum),
        ∃ g : GroupLieAlgebra 𝓘(ℝ, V) G ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, V') G',
          ∀ x : Realification (m.lattice hT),
            g (m.differential (a.extend x) : GroupLieAlgebra 𝓘(ℝ, V) G) =
              (m'.differential (a'.extend (realExtension σ.latticeEquiv x)) :
                GroupLieAlgebra 𝓘(ℝ, V') G')

end Specs.GeoEleven.D02.CompactAlgebraReconstruction
