import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.CompactLaws
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApLimits

open Filter MeasureTheory Set
open scoped Topology

namespace ShiftLimits.Classical.CompactLaws

universe u v w

open Specs.OrdinaryV89.ApPartitions (Partitions modulus)
open Specs.ShiftLimits.Classical.CompactLaws

theorem compactIffSeqCompact : compactIffSeqCompactType.{u} :=
  OrdinaryV89.ApCompact.compactIffSeqCompact

theorem finiteNet : finiteNetType.{u} :=
  OrdinaryV89.ApCompact.finiteNet

theorem lebesgueNumber : lebesgueNumberType.{u} :=
  OrdinaryV89.ApCompact.lebesgueNumber

noncomputable def productDistance : productDistanceType.{u} :=
  @OrdinaryV89.ApCompact.productDistance

theorem productDistanceSummable : productDistanceSummableType.{u} :=
  OrdinaryV89.ApCompact.productDistanceSummable

theorem compactProduct : compactProductType.{u} :=
  OrdinaryV89.ApCompact.compactProduct

theorem uniformContinuous : uniformContinuousType.{u,v} :=
  OrdinaryV89.ApCompact.uniformContinuous

noncomputable def countableDistance : countableDistanceType.{u,v} :=
  fun {_} {_} _ number x y => countableDistanceValue number x y

private theorem summableWeights {I : Type v} (number : I ↪ ℕ) :
    Summable (fun i : I => (2 : ℝ)⁻¹ ^ (number i + 1)) := by
  have h : Summable (fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 1)) :=
    (summable_nat_add_iff 1).2
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  exact h.comp_injective number.injective

section CountableProduct

variable {I : Type v} {X : I → Type u} [∀ i, MetricSpace (X i)] (number : I ↪ ℕ)

private theorem summableDistance (x y : ∀ i, X i) :
    Summable (fun i => (2 : ℝ)⁻¹ ^ (number i + 1) * min 1 (dist (x i) (y i))) :=
  Summable.of_nonneg_of_le (fun _ => mul_nonneg (by positivity) (le_min zero_le_one dist_nonneg))
    (fun _ => mul_le_of_le_one_right (by positivity) (min_le_left _ _)) (summableWeights number)

private theorem distanceTriangle (x y z : ∀ i, X i) :
    countableDistanceValue number x z ≤
      countableDistanceValue number x y + countableDistanceValue number y z := by
  unfold countableDistanceValue
  rw [← (summableDistance number x y).tsum_add (summableDistance number y z)]
  refine (summableDistance number x z).tsum_le_tsum (fun i => ?_)
    ((summableDistance number x y).add (summableDistance number y z))
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases hxy : dist (x i) (y i) ≤ 1
  · by_cases hyz : dist (y i) (z i) ≤ 1
    · rw [min_eq_right hxy, min_eq_right hyz]
      exact (min_le_right _ _).trans (dist_triangle _ (y i) _)
    · rw [min_eq_left (le_of_not_ge hyz)]
      exact (min_le_left _ _).trans (le_add_of_nonneg_left (le_min zero_le_one dist_nonneg))
  · rw [min_eq_left (le_of_not_ge hxy)]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min zero_le_one dist_nonneg))

private theorem eqOfDistanceZero {x y : ∀ i, X i}
    (h : countableDistanceValue number x y = 0) : x = y := by
  funext i
  have hi := (summableDistance number x y).le_tsum i
    (fun j _ => mul_nonneg (by positivity) (le_min zero_le_one dist_nonneg))
  change (2 : ℝ)⁻¹ ^ (number i + 1) * min 1 (dist (x i) (y i)) ≤
    countableDistanceValue number x y at hi
  rw [h] at hi
  have hm := nonpos_of_mul_nonpos_right hi (by positivity)
  exact dist_eq_zero.mp (le_antisymm ((min_le_iff.mp hm).resolve_left (by norm_num)) dist_nonneg)

private theorem continuousDistance :
    Continuous (fun p : (∀ i, X i) × (∀ i, X i) => countableDistanceValue number p.1 p.2) := by
  unfold countableDistanceValue
  refine continuous_tsum (fun i => ?_) (summableWeights number) (fun i p => ?_)
  · exact continuous_const.mul
      (continuous_const.min (((continuous_apply i).comp continuous_fst).dist
        ((continuous_apply i).comp continuous_snd)))
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
      (le_min zero_le_one dist_nonneg))]
    exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)

end CountableProduct

theorem compactCountableProduct : compactCountableProductType.{u,v} := by
  intro I number X _ _
  let m : MetricSpace (∀ i, X i) :=
    { dist := countableDistanceValue number
      dist_self := fun x => by simp [countableDistanceValue]
      dist_comm := fun x y => by simp only [countableDistanceValue, dist_comm (x _) (y _)]
      dist_triangle := distanceTriangle number
      eq_of_dist_eq_zero := eqOfDistanceZero number }
  have hcont : @Continuous _ _ inferInstance m.toUniformSpace.toTopologicalSpace id :=
    (@continuous_iff_continuous_dist _ _ m.toPseudoMetricSpace _ id).2 (continuousDistance number)
  have ht2 : @T2Space _ m.toUniformSpace.toTopologicalSpace := by
    let _ := m
    let _ := m.toUniformSpace.toTopologicalSpace
    exact inferInstance
  have he : m.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace (∀ i, X i)) := by
    have hemb := @Continuous.isClosedEmbedding _ _ inferInstance
      m.toUniformSpace.toTopologicalSpace inferInstance ht2 id hcont Function.injective_id
    obtain ⟨⟨⟨hind⟩, _⟩, _⟩ := hemb
    exact (@induced_id _ m.toUniformSpace.toTopologicalSpace).symm.trans hind.symm
  exact ⟨m, fun _ _ => rfl, he, he.symm ▸ (inferInstance : CompactSpace (∀ i, X i))⟩

theorem countableProduct : countableProductType.{u,v} := by
  intro I _ X _ _
  obtain ⟨number⟩ := nonempty_embedding_nat I
  exact ⟨number, compactCountableProduct number X⟩

theorem existsPartitions : existsPartitionsType.{u} :=
  OrdinaryV89.ApPartitions.existsPartitions

theorem finiteBorelPartitions : finiteBorelPartitionsType.{u} := by
  intro K _ _ _ _
  cases isEmpty_or_nonempty K with
  | inl h =>
    let := h
    refine ⟨fun _ => 0, fun _ => isEmptyElim, fun _ i => i, ?_, ?_, ?_, ?_⟩
    · intro _ i
      exact Fin.elim0 i
    · intro _ i
      exact Fin.elim0 i
    · intro _ x
      exact isEmptyElim x
    · simpa only [iSup_of_empty', Real.sSup_empty] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  | inr h =>
    let := h
    obtain ⟨P⟩ := existsPartitions K
    exact ⟨P.size, P.code, P.parent, P.surjective, P.measurableCell, P.parent_code, P.vanishing⟩

theorem existsRepresentatives : existsRepresentativesType.{u} :=
  OrdinaryV89.ApPartitions.existsRepresentatives

theorem existsSampling : existsSamplingType.{u,v} :=
  OrdinaryV89.ApPartitions.existsSampling

theorem nestedSampleClosures : nestedSampleClosuresType.{u,v} := by
  intro K _ _ B _ P m r S b t ht n k hnk
  refine closure_mono ?_
  have step (l : ℕ) : P.cell (l + 1) (S.index (l + 1) (b, t)) ⊆
      P.cell l (S.index l (b, t)) := by
    let i := S.index (l + 1) (b, t)
    have hi := (S.index_mem (l + 1) b t ht i).mp rfl
    have hp := (S.index_mem l b t ht (P.parent l i)).mpr (S.interval_parent l b i hi)
    intro x hx
    change P.code (l + 1) x = i at hx
    change P.code l x = S.index l (b, t)
    rw [hp, ← P.parent_code l x, hx]
  induction k, hnk using Nat.le_induction with
  | base => exact Subset.rfl
  | succ l _ ih => exact (step l).trans ih

theorem samplePointwiseEstimate : samplePointwiseEstimateType.{u,v} := by
  intro K _ _ _ B _ P m r hr S f hf b t ht n
  let i := S.index n (b, t)
  have hdist : dist (S.sample (b, t)) (r n i) ≤ P.mesh n := calc
    _ ≤ Metric.diam (closure (P.cell n i)) :=
      Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace
        (S.closure_point b t ht n) (subset_closure (hr n i))
    _ = Metric.diam (P.cell n i) := Metric.diam_closure _
    _ ≤ P.mesh n := le_ciSup (Finite.bddAbove_range (fun j => Metric.diam (P.cell n j))) i
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hmod : BddAbove {a | ∃ x y, dist x y ≤ P.mesh n ∧ a = ‖f x - f y‖} := by
    refine ⟨C + C, ?_⟩
    rintro a ⟨x, y, _, rfl⟩
    exact (norm_sub_le _ _).trans (add_le_add (hC x (mem_univ x)) (hC y (mem_univ y)))
  exact le_csSup hmod ⟨_, _, hdist, rfl⟩

theorem sampleLawProbability : sampleLawProbabilityType.{u,v} :=
  OrdinaryV89.ApPartitions.sampleLawProbability

theorem sampleIndexMass : sampleIndexMassType.{u,v} :=
  OrdinaryV89.ApPartitions.sampleIndexMass

theorem sampleEndpointsNull : sampleEndpointsNullType.{u,v} :=
  OrdinaryV89.ApPartitions.sampleEndpointsNull

theorem sampleEstimate : sampleEstimateType.{u,v,w} :=
  OrdinaryV89.ApPartitions.sampleEstimate

theorem measureEstimate : measureEstimateType.{u,w} :=
  OrdinaryV89.ApPartitions.measureEstimate

theorem partitionSubsequence : partitionSubsequenceType.{u} :=
  OrdinaryV89.ApLimits.partitionSubsequence

theorem weakSubsequence : weakSubsequenceType.{u} :=
  OrdinaryV89.ApLimits.weakSubsequence

theorem continuousTestsIffTendsto : continuousTestsIffTendstoType.{u} :=
  @OrdinaryV89.ApLimits.continuousTests_iff_tendsto

theorem continuousTestsRCLike : continuousTestsRCLikeType.{u,v} :=
  @OrdinaryV89.ApLimits.ContinuousTests.integral_rclike

theorem continuousIntegralUnique : continuousIntegralUniqueType.{u} :=
  OrdinaryV89.ApLimits.continuousIntegralUnique

theorem portmanteau : portmanteauType.{u} :=
  OrdinaryV89.ApLimits.portmanteau

theorem dyadicPartitions : dyadicPartitionsType :=
  OrdinaryV89.ApLimits.dyadicPartitions

theorem halfCellFailure : halfCellFailureType :=
  OrdinaryV89.ApLimits.halfCellFailure

end ShiftLimits.Classical.CompactLaws
