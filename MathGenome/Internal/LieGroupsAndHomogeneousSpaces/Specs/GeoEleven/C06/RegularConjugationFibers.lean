import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.ClosedDirections
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.WeylDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.ConjugationDifferential
import Mathlib.Geometry.Manifold.LocalDiffeomorph

open scoped ContDiff Manifold

set_option linter.overlappingInstances false

namespace Specs.GeoEleven.RegularConjugationFibers

open Adjoint ClosedDirections ConjugationDifferential TorusDefs WeylDefs

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]

/-- The fixed subspace of the ambient adjoint action at an element. -/
noncomputable def fixedSpace (x : G) : Submodule ℝ E :=
  LinearMap.ker ((LinearMap.id : E →ₗ[ℝ] E) - (adjointLinearValue x).toLinearMap)

/-- Regular torus elements, with the torus Lie algebra realized in the ambient one. -/
def regularTorus (T : Subgroup G) : Set T :=
  {t | (fixedSpace (E := E) (t : G) : Set E) = directionsValue (E := E) T}

/-- The rank condition on ambient elements uses the dimension of the maximal torus. -/
def regularValues (T : Subgroup G) : Set G :=
  {x | Module.finrank ℝ (fixedSpace (E := E) x) =
      Module.finrank ℝ (Submodule.span ℝ (directionsValue (E := E) T))}

/-- The identity component of the singleton centralizer, viewed in the ambient group. -/
abbrev centralizerComponent [IsTopologicalGroup G] (x : G) : Subgroup G :=
  let C := Subgroup.centralizer ({x} : Set G)
  (Subgroup.connectedComponentOfOne C).map C.subtype

/-- The embedded singleton centralizer has the fixed subspace as its Lie algebra. -/
def directions_centralizerType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (x : G), directionsValue (E := E) (Subgroup.centralizer ({x} : Set G)) =
    (fixedSpace (E := E) x : Set E)

def preimage_regularValuesType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G]
    (T : Subgroup G) (hT : IsMaximalTorusValue T),
    conjugationMapValue T hT ⁻¹' regularValues (E := E) T =
      Set.univ ×ˢ regularTorus (E := E) T

/-- At a regular torus element the centralizer's identity component is the torus. -/
def centralizerComponent_eq_torusType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G]
    (T : Subgroup G) (_hT : IsMaximalTorusValue T) (t : T),
    t ∈ regularTorus (E := E) T →
    letI := topologicalGroup_of_lieGroup (G := G) 𝓘(ℝ, E) ∞
    centralizerComponent (t : G) = T

/-- The Weyl coset of n determines the full pair (nT, n⁻¹ t n). -/
def regularTorusFiberType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G]
    (T : Subgroup G) (hT : IsMaximalTorusValue T) (t : T),
    t ∈ regularTorus (E := E) T →
    ∃ e : WeylGroupValue T ≃ {p : (G ⧸ T) × T // conjugationMapValue T hT p = (t : G)},
      ∀ n : Subgroup.normalizer (T : Set G),
        (e (weylGroupMkValue T n)).val =
          (QuotientGroup.mk (n : G), weylTorusActionValue hT.1 (weylGroupMkValue T n⁻¹) t)

def regularFiber_cardType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G]
    (T : Subgroup G) (hT : IsMaximalTorusValue T) (x : G),
    x ∈ regularValues (E := E) T →
    Finite {p : (G ⧸ T) × T // conjugationMapValue T hT p = x} ∧
      Nat.card {p : (G ⧸ T) × T // conjugationMapValue T hT p = x} =
        Nat.card (WeylGroupValue T)

/-- The rank condition characterizes regular values in the smooth coset and
torus structures of the conjugation Jacobian. -/
def regularValues_localDiffeomorphType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G]
    (T : Subgroup G) (hT : IsMaximalTorusValue T),
    ∃ A B : Submodule ℝ E, ∃ (cT : ChartedSpace A T) (cQ : ChartedSpace B (G ⧸ T)),
      letI := cT
      letI := cQ
      ∃ (mT : IsManifold 𝓘(ℝ, A) ∞ T) (lT : LieGroup 𝓘(ℝ, A) ∞ T)
        (mQ : IsManifold 𝓘(ℝ, B) ∞ (G ⧸ T)),
        letI := mT
        letI := lT
        letI := mQ
        let q := conjugationMapValue T hT
        _root_.GeoEleven.SmoothEmbedding 𝓘(ℝ, A) 𝓘(ℝ, E) (T.subtype : T → G) ∧
        _root_.GeoEleven.SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, B) (QuotientGroup.mk : G → G ⧸ T) ∧
        ContMDiff (𝓘(ℝ, B).prod 𝓘(ℝ, A)) 𝓘(ℝ, E) ∞ q ∧
        ∀ x : G, x ∈ regularValues (E := E) T ↔
          ∀ p, q p = x → IsLocalDiffeomorphAt (𝓘(ℝ, B).prod 𝓘(ℝ, A)) 𝓘(ℝ, E) ∞ q p

end Specs.GeoEleven.RegularConjugationFibers
