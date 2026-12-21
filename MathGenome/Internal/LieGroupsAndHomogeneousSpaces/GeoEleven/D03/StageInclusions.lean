import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.StageInclusions
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.InductionAverage

namespace GeoEleven.D03

open AN06.Groups (UnitaryRepresentation)
open AN06.Groups.Haar (compactHaar)
open MeasureTheory BochnerTranslations

noncomputable section

/-- Finite continuous test sums, viewed as continuous families of covariant slices. -/
abbrev stageTest {X L V : Type*} [TopologicalSpace X] [Group L] [TopologicalSpace L]
    [CompactSpace L] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {J : Subgroup L} (τ : UnitaryRepresentation J V) {n : ℕ}
    (b : Fin n → C(X, ℂ)) (a : Fin n → continuousInducedSubspace J τ) :
    C(X, continuousInducedSubspace J τ) :=
  Specs.GeoEleven.D03.StageInclusions.stageTest τ b a

theorem stageTest_apply : Specs.GeoEleven.D03.StageInclusions.stageTest_apply := by
  intro X L V _ _ _ _ _ _ J τ n b a
  have h (x : X) (u : L) :
      (stageTest τ b a x : C(L, V)) u = ∑ i, b i x • (a i : C(L, V)) u := by
    change ((↑(∑ i, b i x • a i) : C(L, V)) u) = _
    simp only [Submodule.coe_sum, Submodule.coe_smul, ContinuousMap.sum_apply,
      ContinuousMap.smul_apply]
  refine ⟨h, ?_⟩
  simp only [h]
  exact continuous_finsetSum _ fun i _ =>
    ((b i).continuous.comp continuous_fst).smul ((a i : C(L, V)).continuous.comp continuous_snd)

section Model

variable {L E : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [T2Space L] [CompactSpace L] [SecondCountableTopology L] [MeasurableSpace L] [BorelSpace L]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {J : Subgroup L}

/-- The common induction model with the canonical restricted left regular action. -/
theorem inducedLeft_hasInductionModel (hJ : IsClosed (J : Set L))
    (τ : UnitaryRepresentation J E) : Specs.GeoEleven.D03.StageInclusions.HasInductionModel hJ τ (inducedLeft τ) := by
  let : CompactSpace J := isCompact_iff_compactSpace.mp hJ.isCompact
  exact ⟨inducedSubspace_completeSpace τ, twistedRightAction τ, leftRegular,
    twistedRightAction_ae τ, leftRegular_ae, leftRegular_twistedRightAction_commute τ,
    mem_inducedSubspace_iff_fixed τ, inducedSubspace_isClosed τ, inducedLeft_coe τ,
    inducedProjection_eq_integral τ, continuousToL2_mem_inducedSubspace τ,
    fun f => ⟨continuousInductionAverage τ f, continuousInductionAverage_apply τ f,
      continuousToL2_continuousInductionAverage τ f⟩,
    continuousInducedToL2_properties τ hJ⟩

end Model

section Stages

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {H K : Subgroup G}

theorem stageInductionModels (hHK : H ≤ K) (hH : IsClosed (H : Set G))
    (hK : IsClosed (K : Set G)) (σ : UnitaryRepresentation H V) :
    Specs.GeoEleven.D03.StageInclusions.stageInductionModels hHK hH hK σ := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let : SecondCountableTopology K :=
    TopologicalSpace.Subtype.secondCountableTopology (K : Set G)
  let τ := transportToSubgroupOf hHK σ
  let ρ := inducedLeft τ
  exact ⟨inducedSubspace_completeSpace τ, ρ, inducedLeft σ, inducedLeft ρ,
    inducedLeft_hasInductionModel (isClosedSubgroupOf hH) τ,
    inducedLeft_hasInductionModel hH σ, inducedLeft_hasInductionModel hK ρ⟩

theorem subgroupCopyNaturality (hHK : H ≤ K) (hH : IsClosed (H : Set G))
    (hK : IsClosed (K : Set G)) (σ : UnitaryRepresentation H V) :
    Specs.GeoEleven.D03.StageInclusions.subgroupCopyNaturality hHK hH hK σ := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let : SecondCountableTopology K :=
    TopologicalSpace.Subtype.secondCountableTopology (K : Set G)
  let : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  let : CompactSpace (H.subgroupOf K) := isCompact_iff_compactSpace.mp
    (isClosedSubgroupOf (K := K) hH).isCompact
  let e := Subgroup.subgroupOfContinuousMulEquivOfLe hHK
  let τ := transportToSubgroupOf hHK σ
  let W := inducedSubspace (H.subgroupOf K) τ
  let U := restrictUnitary (twistedRightAction τ) (e.symm : H →ₜ* H.subgroupOf K)
  have he : MeasurePreserving e (compactHaar (H.subgroupOf K)) (compactHaar H) :=
    measurePreservingSubgroupOf hHK
  have hτ (j : H.subgroupOf K) : τ j = σ (e j) := rfl
  have hU (h : H) (a : HaarL2 K V) : U h a = twistedRightAction τ (e.symm h) a := rfl
  have hfixed : W = (Specs.GeoEleven.D03.FixedProjection.fixedSubmodule U).toSubmodule := by
    ext a
    change (a ∈ inducedSubspace (H.subgroupOf K) τ) ↔ ∀ h, U h a = a
    rw [mem_inducedSubspace_iff_fixed]
    constructor
    · intro ha h
      exact ha (e.symm h)
    · intro ha j
      simpa only [hU, e.symm_apply_apply] using ha (e j)
  have hproj (a : HaarL2 K V) : W.starProjection a = ∫ h, U h a ∂compactHaar H := by
    calc
      _ = ∫ j : H.subgroupOf K, twistedRightAction τ j a ∂compactHaar (H.subgroupOf K) :=
        inducedProjection_eq_integral τ a
      _ = ∫ j : H.subgroupOf K, U (e j) a ∂compactHaar (H.subgroupOf K) :=
        integral_congr_ae (Filter.Eventually.of_forall fun j => by
          change twistedRightAction τ j a = U (e j) a
          rw [hU, e.symm_apply_apply])
      _ = _ := he.integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
        (fun h => U h a)
  have hcommute (k : K) (h : H) (a : HaarL2 K V) :
      leftRegular k (U h a) = U h (leftRegular k a) :=
    leftRegular_twistedRightAction_commute τ k (e.symm h) a
  refine ⟨he, hτ, ?_, inducedSubspace_completeSpace τ, U, leftRegular, inducedLeft τ,
    ?_, hfixed, hproj, leftRegular_ae, hcommute, inducedLeft_coe τ, ?_⟩
  · intro f
    change (∀ (j : H.subgroupOf K) (u : K), f (u * (j : K)) = τ j⁻¹ (f u)) ↔
      ∀ (h : H) (u : K), f (u * (e.symm h : K)) = σ h⁻¹ (f u)
    constructor
    · intro hf h u
      simpa only [hτ, map_inv, e.apply_symm_apply] using hf (e.symm h) u
    · intro hf j u
      simpa only [hτ, map_inv, e.symm_apply_apply] using hf (e j) u
  · intro h a
    change (twistedRightAction τ (e.symm h) a : K → V) =ᵐ[compactHaar K]
      fun u => σ h (a (u * (e.symm h : K)))
    simpa only [hτ, e.apply_symm_apply] using twistedRightAction_ae τ (e.symm h) a
  · intro k a
    change leftRegular k (W.starProjection a) = W.starProjection (leftRegular k a)
    rw [hproj, hproj]
    calc
      leftRegular k (∫ h, U h a ∂compactHaar H) =
          ∫ h, leftRegular k (U h a) ∂compactHaar H :=
        ((leftRegular k).toLinearIsometry.toContinuousLinearMap.integral_comp_comm
          (integrable_orbit U a)).symm
      _ = ∫ h, U h (leftRegular k a) ∂compactHaar H :=
        integral_congr_ae (Filter.Eventually.of_forall fun h => hcommute k h a)

end Stages

end

end GeoEleven.D03
