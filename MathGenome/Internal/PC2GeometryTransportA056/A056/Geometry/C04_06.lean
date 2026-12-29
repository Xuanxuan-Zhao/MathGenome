import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C04_06
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GValuationLaw
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GOrthogonalSlices
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

noncomputable section
open MeasureTheory Metric
open scoped Pointwise InnerProductSpace ENNReal
namespace A056.Geometry.C04_06
open GSteiner GOrthogonalSlices
open private radial_iff from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GOrthogonalSlices

theorem steinerLaws : C04_06Spec.steinerLaws :=
  ⟨@intrinsicVolume_steiner, @steiner_unique, @intrinsicVolume_coeff,
   @intrinsicVolume_zero, @intrinsicVolume_top, @continuous_intrinsicVolume,
   @intrinsicVolume_rigidMotion, @intrinsicVolume_smul, @intrinsicVolumeSet_empty,
   @intrinsicVolumeSet_coe, @GValuationLaw.intrinsicVolumeSet_valuation⟩

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

private theorem ballVolume {n : ℕ} (hn : Module.finrank ℝ V = n) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall (0 : V) r) = κ n * ENNReal.ofReal r ^ n := by
  subst n
  have h := (volume_coordinates (V := V)).measure_preimage
    (measurableSet_closedBall (x := 0) (ε := r)).nullMeasurableSet
  rw [LinearIsometryEquiv.preimage_closedBall, map_zero] at h
  rw [h, κ_eq_ω, ← lebesgueVolume_apply, lebesgueVolume_closedBall _ hr]

/-- Integrate each monomial by slicing a ball at the same radius. -/
private theorem diskMoment (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (κ m).toReal * (∫ y in closedBall (0 : V) r, Real.sqrt (r^2 - ‖y‖^2) ^ m) =
      (κ (m + Module.finrank ℝ V)).toReal * r^(m + Module.finrank ℝ V) := by
  let X := WithLp 2 (V × E m)
  have hd : Module.finrank ℝ X = m + Module.finrank ℝ V := by
    rw [(WithLp.linearEquiv 2 ℝ (V × E m)).finrank_eq, Module.finrank_prod,
      finrank_euclideanSpace_fin, add_comm]
  let f : V → ℝ := fun y => Real.sqrt (r^2 - ‖y‖^2) ^ m
  have hf : Measurable f := by unfold f; fun_prop
  have hn : 0 ≤ᵐ[volume.restrict (closedBall (0 : V) r)] f :=
    Filter.Eventually.of_forall fun y => pow_nonneg (Real.sqrt_nonneg _) _
  have hv := congrArg ENNReal.toReal (ballVolume hd hr)
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr] at hv
  rw [← hv, integral_eq_lintegral_of_nonneg_ae hn hf.aestronglyMeasurable,
    ← ENNReal.toReal_mul, ← lintegral_const_mul _ hf.ennreal_ofReal]
  apply congrArg ENNReal.toReal
  have hp := WithLp.volume_preserving_toLp V (E m)
  have hs : MeasurableSet (closedBall (0 : X) r) := measurableSet_closedBall
  rw [← hp.measure_preimage hs.nullMeasurableSet, ← lintegral_indicator measurableSet_closedBall]
  refine Eq.trans ?_ (Measure.prod_apply (μ := volume) (ν := volume) (hp.measurable hs)).symm
  apply lintegral_congr
  intro y
  have he : Prod.mk y ⁻¹' (WithLp.toLp 2 ⁻¹' closedBall (0 : X) r) =
      if ‖y‖ ≤ r then closedBall (0 : E m) (Real.sqrt (r^2 - ‖y‖^2)) else ∅ := by
    ext x
    rw [Set.mem_preimage, Set.mem_preimage, mem_closedBall, dist_zero_right,
      ← sq_le_sq₀ (norm_nonneg _) hr, WithLp.prod_norm_sq_eq_of_L2]
    change ‖y‖^2 + ‖x‖^2 ≤ r^2 ↔ _
    rw [radial_iff (norm_nonneg _) (norm_nonneg _) hr]
    by_cases h : ‖y‖ ≤ r <;> simp [h, mem_closedBall]
  rw [he]
  by_cases h : ‖y‖ ≤ r
  · rw [Set.indicator_of_mem (by simpa [mem_closedBall] using h), ite_eq_left h,
      ballVolume (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m)) (Real.sqrt_nonneg _)]
    exact congrArg (κ m * ·) (ENNReal.ofReal_pow (Real.sqrt_nonneg _) _)
  · rw [Set.indicator_of_notMem (by simpa [mem_closedBall] using h), ite_eq_right h, measure_empty]

private theorem parallel_eq (K : ConvexBody V) {r : ℝ} (hr : 0 ≤ r) :
    ((K + r • unitBody V : ConvexBody V) : Set V) = (K : Set V) + closedBall 0 r := by
  rw [ConvexBody.coe_add, ConvexBody.coe_smul]
  change (K : Set V) + r • closedBall 0 1 = _
  rw [smul_closedBall r _ zero_le_one, smul_zero, Real.norm_eq_abs, abs_of_nonneg hr, mul_one]

private theorem aboveAmbient (K : ConvexBody V) {j : ℕ} (h : Module.finrank ℝ V < j) :
    intrinsicVolume j K = 0 := by
  simp [intrinsicVolume, Nat.choose_eq_zero_of_lt h]

private theorem sectionReal (U : Submodule ℝ W) (b : W) (S : Set W) (hs : IsCompact S) :
    volume.real S = ∫ y : Uᗮ, volume.real {x : U | b + ((y : W) + (x : W)) ∈ S} := by
  have hi : Integrable (S.indicator (1 : W → ℝ)) volume :=
    (integrable_indicator_iff hs.measurableSet).2 (integrableOn_const hs.measure_lt_top.ne)
  rw [← integral_indicator_one hs.measurableSet, integral_sections U b _ hi]
  apply integral_congr_ae
  filter_upwards with y
  have hm : MeasurableSet {x : U | b + ((y : W) + (x : W)) ∈ S} :=
    hs.measurableSet.preimage (by fun_prop : Measurable (fun x : U => b + ((y : W) + (x : W))))
  rw [← integral_indicator_one hm]
  rfl

private theorem parallelIntegral (U : Submodule ℝ W) (b : W)
    (K : ConvexBody U) (L : ConvexBody W)
    (h : (L : Set W) = (fun x : U => (x : W) + b) '' (K : Set U))
    {r : ℝ} (hr : 0 ≤ r) :
    volume.real ((L + r • unitBody W : ConvexBody W) : Set W) =
    ∫ y in closedBall (0 : Uᗮ) r,
      volume.real ((K + Real.sqrt (r^2 - ‖y‖^2) • unitBody U : ConvexBody U) : Set U) := by
  rw [sectionReal U b _ (L + r • unitBody W).isCompact, parallel_eq L hr, h,
    ← integral_indicator measurableSet_closedBall]
  apply integral_congr_ae
  filter_upwards with y
  have he : {x : U | b + ((y : W) + (x : W)) ∈
      (fun z : U => (z : W) + b) '' (K : Set U) + closedBall 0 r} =
      {x : U | (y : W) + (x : W) ∈ (Subtype.val '' (K : Set U) : Set W) + closedBall 0 r} := by
    ext x
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, t, ht, ht'⟩
      change (z : W) + b + t = b + ((y : W) + x) at ht'
      rw [add_comm (z : W), add_assoc] at ht'
      exact ⟨_, ⟨z,hz,rfl⟩, t, ht, add_left_cancel ht'⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, t, ht, ht'⟩
      exact ⟨_, ⟨z,hz,rfl⟩, t, ht, by simpa only [add_comm (z : W) b, add_assoc] using congrArg (b + ·) ht'⟩
  rw [he, parallel_section U y hr]
  by_cases hy : ‖y‖ ≤ r
  · rw [ite_eq_left hy, Set.indicator_of_mem (by simpa [mem_closedBall] using hy),
      parallel_eq K (Real.sqrt_nonneg _)]
  · rw [ite_eq_right hy, Set.indicator_of_notMem (by simpa [mem_closedBall] using hy),
      measureReal_empty]

private theorem integratedSteiner (K : ConvexBody V) (W : Type)
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] {r : ℝ} (hr : 0 ≤ r)
    {n : ℕ} (hn : Module.finrank ℝ V + Module.finrank ℝ W = n) :
    (∫ y in closedBall (0 : W) r,
      volume.real ((K + Real.sqrt (r^2 - ‖y‖^2) • unitBody V : ConvexBody V) : Set V)) =
    ∑ j ∈ Finset.range (n+1), (κ (n-j)).toReal * intrinsicVolume j K * r^(n-j) := by
  let m := Module.finrank ℝ V
  let f := fun (j : ℕ) (y : W) =>
    (κ (m-j)).toReal * intrinsicVolume j K * Real.sqrt (r^2 - ‖y‖^2)^(m-j)
  trans ∫ y in closedBall (0 : W) r, ∑ j ∈ Finset.range (m+1), f j y
  · exact setIntegral_congr_fun measurableSet_closedBall fun y _ =>
      intrinsicVolume_steiner rfl K _ (Real.sqrt_nonneg _)
  have hi (j : ℕ) : Continuous (f j) := by unfold f; fun_prop
  rw [integral_finsetSum _ (fun j _ => (hi j).continuousOn.integrableOn_compact (isCompact_closedBall _ _))]
  have hmn : m ≤ n := by unfold m; omega
  refine Eq.trans ?_ (Finset.sum_subset
    (Finset.range_mono (Nat.succ_le_succ hmn)) (f := fun j =>
      (κ (n-j)).toReal * intrinsicVolume j K * r^(n-j)) ?_)
  · apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hd := diskMoment W (m-j) hr
    rw [show m-j + Module.finrank ℝ W = n-j by unfold m at *; omega] at hd
    unfold f
    rw [integral_const_mul, mul_comm _ (intrinsicVolume j K), mul_assoc, hd]
    ring
  · intro j _ hj
    rw [aboveAmbient K (show m < j by simp only [Finset.mem_range] at hj; omega), mul_zero, zero_mul]

private theorem subspace (U : Submodule ℝ W) (b : W) (K : ConvexBody U) (L : ConvexBody W)
    (h : (L : Set W) = (fun x : U => (x : W) + b) '' (K : Set U)) (j : ℕ) :
    intrinsicVolume j L = intrinsicVolume j K := by
  have hd := Submodule.finrank_add_finrank_orthogonal U
  by_cases hj : j ≤ Module.finrank ℝ W
  · exact (steiner_unique rfl L (fun i => intrinsicVolume i K) (fun r hr =>
      (parallelIntegral U b K L h hr).trans (integratedSteiner K Uᗮ hr hd)) j hj).symm
  · rw [aboveAmbient L (lt_of_not_ge hj), aboveAmbient K (by omega)]

theorem intrinsicVolume_embedding : C04_06Spec.intrinsicVolume_embedding := by
  intro V W _ _ _ _ _ _ _ _ _ _ e b K L h j
  let U := LinearMap.range e.toLinearMap
  let g : V ≃ₗᵢ[ℝ] U := e.equivRange
  let M : ConvexBody U := ⟨g '' (K : Set V), K.convex.linear_image g.toLinearEquiv.toLinearMap,
    K.isCompact.image g.continuous, K.nonempty.image g⟩
  have he : (L : Set W) = (fun x : U => (x : W) + b) '' (M : Set U) := by
    rw [h, show (M : Set U) = g '' (K : Set V) from rfl, Set.image_image]
    rfl
  rw [subspace U b M L he]
  by_cases hj : j ≤ Module.finrank ℝ V
  · exact intrinsicVolume_rigidMotion rfl hj g 0 K M (by simp only [add_zero]; rfl)
  · rw [aboveAmbient K (lt_of_not_ge hj), aboveAmbient M (by
      rw [← g.toLinearEquiv.finrank_eq]; exact lt_of_not_ge hj)]

theorem intrinsicVolume_above_dim : C04_06Spec.intrinsicVolume_above_dim := by
  intro V _ _ _ _ _ K j hj
  obtain ⟨b,hb⟩ := K.nonempty
  let U := vectorSpan ℝ (K : Set V)
  let f : U → V := fun x => (x : V) + b
  have hf : Isometry f := (isometry_add_right b).comp U.subtypeₗᵢ.isometry
  let M : ConvexBody U := ⟨f ⁻¹' (K : Set V),
    (K.convex.translate_preimage_left b).linear_preimage U.subtype,
    hf.isClosedEmbedding.isCompact_preimage K.isCompact,
    ⟨0, by change (0 : V) + b ∈ K; rwa [zero_add]⟩⟩
  have he : (K : Set V) = f '' (M : Set U) := by
    refine Set.Subset.antisymm ?_ (Set.image_preimage_subset _ _)
    intro x hx
    let z : U := ⟨x - b, vsub_mem_vectorSpan ℝ hx hb⟩
    have hz : f z = x := sub_add_cancel x b
    exact ⟨z, show f z ∈ K from hz.symm ▸ hx, hz⟩
  exact (subspace U b M K he j).trans (aboveAmbient M hj)

end A056.Geometry.C04_06
