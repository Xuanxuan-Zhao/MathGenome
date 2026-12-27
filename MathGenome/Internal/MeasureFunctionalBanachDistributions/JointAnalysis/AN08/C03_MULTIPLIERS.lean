import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C03_MULTIPLIERS
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C03_PROJECTIONS
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C15SubsetProjections
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.UnconditionalC0Obstruction

open Filter Topology ExpandedFA.P1 C15Basis
namespace JointAnalysis.AN08.Bases
open Spec (UniformProjections UniformMultipliers BoundedMultipliers)

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E] {e : ℕ → E} (h : IsRawSchauderBasis (𝕜 := 𝕜) e)

private theorem subsets (hu : IsUnconditionalBasis (𝕜 := 𝕜) e) :
    C15SubsetProjections.Spec.SubsetProjections e (rawCoordinates h) := by
  obtain ⟨_, hx⟩ := hu
  apply C15SubsetProjections.raw_subset_projections h
  apply (C15Unconditional.isUnconditionalSchauderBasis_iff_coordinates 𝕜 E e
    ((C15SubsetProjections.rawBasis_iff_uniqueOrderedExpansions e).mp h)
    (rawCoordinates h) (fun x => (C01Banach.hasSequentialSum_iff E _ x).mpr
      (rawCoordinates_tendsto h x))).mpr
  exact fun x => ⟨x, hx x⟩

private theorem finiteProjections (hu : IsUnconditionalBasis (𝕜 := 𝕜) e) :
    UniformProjections h := by
  obtain ⟨P, hp, _, _, _, ⟨B, hB, hb⟩, _⟩ := subsets h hu
  refine ⟨B, hB, fun s => ⟨P s, hb _, fun x => ?_⟩⟩
  have hs : HasSum ((s : Set ℕ).indicator (fun i => rawCoordinates h x i • e i)) (P s x) :=
    hp s x
  apply hs.unique
  convert hasSum_sum_of_ne_finset_zero (s := s)
    (f := (s : Set ℕ).indicator (fun i => rawCoordinates h x i • e i))
    (by intro i hi; simp [hi]) using 1
  exact Finset.sum_congr rfl fun i hi => by simp [hi]
  infer_instance

private theorem finiteWeights (hp : UniformProjections h) : UniformMultipliers h := by
  obtain ⟨B, hB, hb⟩ := hp
  refine ⟨4 * B, by positivity, fun s a ha => ?_⟩
  obtain ⟨b, _, hc, _⟩ := continuousBasis h
  let T : E →L[𝕜] E := ∑ i ∈ s, a i • (b.coord i).smulRight (e i)
  have ht (x : E) : T x = ∑ i ∈ s, a i • rawCoordinates h x i • e i := by
    simp [T, hc]
  refine ⟨T, T.opNorm_le_bound (by positivity) ?_, ht⟩
  intro x
  rw [ht, mul_assoc]
  apply UnconditionalC0Obstruction.norm_sum_le_of_subset_bounds s
    (fun i => rawCoordinates h x i • e i) a _ ha
  intro t _
  obtain ⟨P, hP, heq⟩ := hb t
  rw [← heq]
  exact (P.le_opNorm x).trans (mul_le_mul_of_nonneg_right hP (norm_nonneg _))

private theorem tailCoord (x : E) (N i : ℕ) (hi : i ∉ Finset.range N) :
    rawCoordinates h (x - rawPartialSum h N x) i = rawCoordinates h x i := by
  obtain ⟨b, he, hc, hp⟩ := continuousBasis h
  unfold rawCoordinates rawPartialSum
  rw [← hc, ← hc, map_sub, ← hp, SchauderBasis.proj_apply, map_sum]
  rw [Finset.sum_eq_zero, sub_zero]
  intro j hj
  have hij : i ≠ j := fun hij => hi (hij.symm ▸ hj)
  simp [b.ortho, hij]

private theorem extendWeight (a : ℕ → 𝕜) (K : ℝ) (hK : 0 ≤ K)
    (bound : ∀ (s : Finset ℕ) (x : E),
      ‖∑ i ∈ s, a i • rawCoordinates h x i • e i‖ ≤ K * ‖x‖) :
    ∃ T : E →L[𝕜] E, ‖T‖ ≤ K ∧
      ∀ x, HasSum (fun i => a i • rawCoordinates h x i • e i) (T x) := by
  let v (x : E) (i : ℕ) := a i • rawCoordinates h x i • e i
  have hs (x : E) : Summable (v x) := by
    apply summable_iff_vanishing_norm.mpr
    intro ε hε
    have ht : Tendsto (fun N => K * ‖x - rawPartialSum h N x‖) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := x)).sub (rawPartialSum_tendsto h x)).norm.const_mul K
    obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds hε)).exists
    refine ⟨Finset.range N, fun s hd => ?_⟩
    have heq : ∑ i ∈ s, v x i =
        ∑ i ∈ s, a i • rawCoordinates h (x - rawPartialSum h N x) i • e i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [tailCoord h x N i (Finset.disjoint_left.mp hd hi)]
    rw [heq]
    exact (bound s _).trans_lt hN
  let L : E →ₗ[𝕜] E :=
    { toFun := fun x => ∑' i, v x i
      map_add' := by
        intro x y
        apply (hs (x + y)).hasSum.unique
        convert (hs x).hasSum.add (hs y).hasSum using 1
        funext i
        simp [v, rawCoordinates_add, add_smul, smul_add]
      map_smul' := by
        intro c x
        apply (hs (c • x)).hasSum.unique
        convert (hs x).hasSum.const_smul c using 1
        funext i
        simp only [v, rawCoordinates_smul, mul_smul]
        exact smul_comm _ _ _ }
  have hb (x : E) : ‖L x‖ ≤ K * ‖x‖ :=
    le_of_tendsto (hs x).hasSum.norm (Eventually.of_forall fun s => bound s x)
  exact ⟨L.mkContinuous K hb, LinearMap.mkContinuous_norm_le _ hK hb,
    fun x => (hs x).hasSum⟩

private theorem allWeights (hm : UniformMultipliers h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℕ → 𝕜) (R : ℝ), (∀ i, ‖a i‖ ≤ R) →
      ∃ T : E →L[𝕜] E, ‖T‖ ≤ C * R ∧
        ∀ x, HasSum (fun i => a i • rawCoordinates h x i • e i) (T x) := by
  obtain ⟨C, hC, hb⟩ := hm
  refine ⟨C, hC, fun a R ha => ?_⟩
  have hR := (norm_nonneg _).trans (ha 0)
  apply extendWeight h a _ (mul_nonneg hC hR)
  intro s x
  rcases hR.eq_or_lt with hz | hp
  · subst R
    have he : ∀ i, a i = 0 := fun i => norm_le_zero_iff.mp (ha i)
    simp [he]
  let d (i : ℕ) := a i / (R : 𝕜)
  have hd (i : ℕ) (_ : i ∈ s) : ‖d i‖ ≤ 1 := by
    unfold d
    rw [norm_div, RCLike.norm_ofReal, abs_of_pos hp, div_le_one hp]
    exact ha i
  obtain ⟨T, ht, he⟩ := hb s d hd
  have eq : (∑ i ∈ s, a i • rawCoordinates h x i • e i) = (R : 𝕜) • T x := by
    rw [he, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul (R : 𝕜) (d i), show (R : 𝕜) * d i = a i from
      mul_div_cancel₀ _ (RCLike.ofReal_ne_zero.mpr hp.ne')]
  rw [eq, norm_smul, RCLike.norm_ofReal, abs_of_pos hp, mul_comm C, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((T.le_opNorm x).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))) hR

private theorem unconditional (hm : UniformMultipliers h) :
    IsUnconditionalBasis (𝕜 := 𝕜) e := by
  obtain ⟨_, _, hw⟩ := allWeights h hm
  obtain ⟨T, _, ht⟩ := hw (fun _ => 1) 1 (by simp)
  refine ⟨h, fun x => ?_⟩
  have hs : HasSum (fun i => rawCoordinates h x i • e i) (T x) := by
    simpa only [one_smul] using ht x
  have he : T x = x := tendsto_nhds_unique hs.tendsto_sum_nat (rawCoordinates_tendsto h x)
  rw [he] at hs
  exact hs

universe u v
theorem multipliers : Spec.multipliersType.{u,v} := by
  intro 𝕜 E _ _ _ _ e h
  refine ⟨⟨finiteProjections h, fun hp => unconditional h (finiteWeights h hp)⟩,
    ⟨finiteWeights h, fun hm => finiteProjections h (unconditional h hm)⟩, ?_⟩
  intro hu
  obtain ⟨C, hC, hw⟩ := allWeights h (finiteWeights h (finiteProjections h hu))
  obtain ⟨P, hs, _, hi, hr, ⟨B, _, hb⟩, _⟩ := subsets h hu
  refine ⟨max C B, hC.trans (le_max_left _ _), ?_, fun A =>
    ⟨P A, (hb A).trans (le_max_right _ _), hs A, hi A, hr A⟩⟩
  intro a R ha
  obtain ⟨T, ht, he⟩ := hw a R ha
  exact ⟨T, ht.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    ((norm_nonneg _).trans (ha 0))), he⟩

end JointAnalysis.AN08.Bases
