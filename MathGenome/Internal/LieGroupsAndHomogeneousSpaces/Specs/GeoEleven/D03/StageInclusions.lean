import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.InductionAverage
import Mathlib.Topology.Bases

namespace Specs.GeoEleven.D03.StageInclusions

open _root_.AN06.Groups (UnitaryRepresentation)
open _root_.AN06.Groups.Haar (compactHaar)
open MeasureTheory BochnerTranslations InducedModel

noncomputable section

/-- Continuous slices of the finite test sums used for induction in stages. -/
def stageTest {X L V : Type*} [TopologicalSpace X] [Group L] [TopologicalSpace L]
    [CompactSpace L] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {J : Subgroup L} (τ : UnitaryRepresentation J V) {n : ℕ}
    (b : Fin n → C(X, ℂ)) (a : Fin n → continuousInducedSubspace J τ) :
    C(X, continuousInducedSubspace J τ) :=
  ⟨fun x => ∑ i, b i x • a i,
    continuous_finsetSum _ fun i _ => (b i).continuous.smul continuous_const⟩

set_option linter.checkUnivs false in
def stageTestType := type_of% (@stageTest)

/-- Evaluating a continuous slice gives the prescribed finite sum, jointly
continuous on the product. -/
def stageTest_apply : Prop :=
  ∀ {X L V : Type*} [TopologicalSpace X] [Group L] [TopologicalSpace L]
    [CompactSpace L] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {J : Subgroup L} (τ : UnitaryRepresentation J V) {n : ℕ}
    (b : Fin n → C(X, ℂ)) (a : Fin n → continuousInducedSubspace J τ),
    (∀ x u, (stageTest τ b a x : C(L, V)) u = ∑ i, b i x • (a i : C(L, V)) u) ∧
    Continuous (fun p : X × L => (stageTest τ b a p.1 : C(L, V)) p.2)

section Model

variable {L E : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [T2Space L] [CompactSpace L] [SecondCountableTopology L] [MeasurableSpace L] [BorelSpace L]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {J : Subgroup L}

/-- The Hilbert model with its fixed space, averaging projection, and dense
continuous covariant vectors. The specified left action acts by translation. -/
def HasInductionModel (hJ : IsClosed (J : Set L)) (τ : UnitaryRepresentation J E)
    (ρ : UnitaryRepresentation L (inducedSubspace J τ)) : Prop :=
  letI : CompactSpace J := isCompact_iff_compactSpace.mp hJ.isCompact
  ∃ hc : CompleteSpace (inducedSubspace J τ),
    letI := hc
    ∃ (U : UnitaryRepresentation J (HaarL2 L E))
      (left : UnitaryRepresentation L (HaarL2 L E)),
      (∀ j (a : HaarL2 L E), (U j a : L → E) =ᵐ[compactHaar L]
        fun x => τ j (a (x * (j : L)))) ∧
      (∀ l (a : HaarL2 L E), (left l a : L → E) =ᵐ[compactHaar L]
        fun x => a (l⁻¹ * x)) ∧
      (∀ l j a, left l (U j a) = U j (left l a)) ∧
      (∀ a : HaarL2 L E, a ∈ inducedSubspace J τ ↔ ∀ j, U j a = a) ∧
      IsClosed (inducedSubspace J τ : Set (HaarL2 L E)) ∧
      (∀ l (a : inducedSubspace J τ), (ρ l a : HaarL2 L E) = left l a) ∧
      (∀ a : HaarL2 L E, (inducedSubspace J τ).starProjection a =
        ∫ j, U j a ∂compactHaar J) ∧
      (∀ f : C(L, E), continuousToL2 L E f ∈ inducedSubspace J τ ↔
        f ∈ continuousInducedSubspace J τ) ∧
      (∀ f : C(L, E), ∃ b : C(L, E),
        (∀ x, b x = ∫ j : J, τ j (f (x * (j : L))) ∂compactHaar J) ∧
        continuousToL2 L E b = (inducedSubspace J τ).starProjection (continuousToL2 L E f)) ∧
      InductionAverage.continuousInducedToL2_properties τ hJ

end Model

section Stages

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {H K : Subgroup G}

/-- The inner induction and the two inductions to G use the same Hilbert model.
The inner left action supplies the coefficient action for the staged model. -/
def stageInductionModels (hHK : H ≤ K) (hH : IsClosed (H : Set G))
    (hK : IsClosed (K : Set G)) (σ : UnitaryRepresentation H V) : Prop :=
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  letI : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set G)
  let τ := transportToSubgroupOf hHK σ
  let W := inducedSubspace (H.subgroupOf K) τ
  ∃ hc : CompleteSpace W,
    letI := hc
    ∃ (ρ : UnitaryRepresentation K W)
      (direct : UnitaryRepresentation G (inducedSubspace H σ))
      (staged : UnitaryRepresentation G (inducedSubspace K ρ)),
      HasInductionModel (hH.preimage continuous_subtype_val) τ ρ ∧
      HasInductionModel hH σ direct ∧ HasInductionModel hK ρ staged

/-- Reindexing by the subgroup isomorphism preserves normalized Haar measure,
covariance, the fixed subspace and its projection, and the left translations. -/
def subgroupCopyNaturality (hHK : H ≤ K) (hH : IsClosed (H : Set G))
    (hK : IsClosed (K : Set G)) (σ : UnitaryRepresentation H V) : Prop :=
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  letI : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  letI : CompactSpace (H.subgroupOf K) :=
    isCompact_iff_compactSpace.mp (hH.preimage continuous_subtype_val).isCompact
  let e := Subgroup.subgroupOfContinuousMulEquivOfLe hHK
  let τ := transportToSubgroupOf hHK σ
  let W := inducedSubspace (H.subgroupOf K) τ
  MeasurePreserving e (compactHaar (H.subgroupOf K)) (compactHaar H) ∧
  (∀ j : H.subgroupOf K, τ j = σ (e j)) ∧
  (∀ f : C(K, V), f ∈ continuousInducedSubspace (H.subgroupOf K) τ ↔
    ∀ (h : H) (u : K), f (u * (e.symm h : K)) = σ h⁻¹ (f u)) ∧
  ∃ hc : CompleteSpace W,
    letI := hc
    ∃ (U : UnitaryRepresentation H (HaarL2 K V))
      (left : UnitaryRepresentation K (HaarL2 K V))
      (ρ : UnitaryRepresentation K W),
      (∀ h (a : HaarL2 K V), (U h a : K → V) =ᵐ[compactHaar K]
        fun u => σ h (a (u * (e.symm h : K)))) ∧
      W = (FixedProjection.fixedSubmodule U).toSubmodule ∧
      (∀ a : HaarL2 K V, W.starProjection a = ∫ h, U h a ∂compactHaar H) ∧
      (∀ k (a : HaarL2 K V), (left k a : K → V) =ᵐ[compactHaar K]
        fun u => a (k⁻¹ * u)) ∧
      (∀ k h a, left k (U h a) = U h (left k a)) ∧
      (∀ k (a : W), (ρ k a : HaarL2 K V) = left k a) ∧
      (∀ k (a : HaarL2 K V), left k (W.starProjection a) = W.starProjection (left k a))

set_option linter.checkUnivs false in
def stageInductionModelsType : Prop :=
  ∀ {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {H K : Subgroup G} (hHK : H ≤ K) (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
    (σ : UnitaryRepresentation H V), stageInductionModels hHK hH hK σ

set_option linter.checkUnivs false in
def subgroupCopyNaturalityType : Prop :=
  ∀ {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {H K : Subgroup G} (hHK : H ≤ K) (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
    (σ : UnitaryRepresentation H V), subgroupCopyNaturality hHK hH hK σ

end Stages

end

end Specs.GeoEleven.D03.StageInclusions
