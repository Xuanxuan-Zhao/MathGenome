import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.FiniteMeasure
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.AuxMetric
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Volume
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Localization.Partitions
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

namespace Geo0702.Causal

open SmoothManifolds hiding SmoothManifold sectionSupport
open SmoothManifolds.AtlasData SmoothManifolds.ModelData
  SmoothManifolds.FrameData SmoothManifolds.MetricVolumeData
open MeasureTheory Set P202.MetricData
open scoped ENNReal BigOperators

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

private theorem continuous_of_scalarSmooth {f : M → ℝ}
    (hf : PartitionData.ScalarSmooth S.smoothStructure.val f) : Continuous f :=
  continuous_iff_continuousAt.mpr fun p => ((scalarContDiffAt_iff ⊤ S.smoothStructure.val f p).mp (hf p)).1

private theorem exists_integrable_positive_weight [MeasurableSpace M] [BorelSpace M]
    (ν : Measure M) [IsFiniteMeasureOnCompacts ν] :
    ∃ w : M → ℝ, PartitionData.ScalarSmooth S.smoothStructure.val w ∧
      (∀ p, 0 < w p) ∧ (∫⁻ p, ENNReal.ofReal (w p) ∂ν) < ⊤ := by
  classical
  letI : T2Space M := S.topologicalManifold.hausdorff
  obtain ⟨K, hK, _, hcover⟩ :=
    SmoothManifolds.TopologicalManifold.exists_compact_exhaustion S.topologicalManifold
  have hi (p : M) : ∃ i, p ∈ interior (K i) := by
    have hp : p ∈ ⋃ (i : ℕ) (_ : 1 ≤ i), interior (K i) := by
      rw [hcover]
      exact mem_univ p
    obtain ⟨i, hp⟩ := mem_iUnion.mp hp
    exact ⟨i, (mem_iUnion.mp hp).choose_spec⟩
  obtain ⟨ψ, ⟨hs, hψ, hlf, hsum⟩, hsub⟩ :=
    exists_smooth_partition S (fun i => interior (K i)) (fun _ => isOpen_interior) hi
  have hc (i : ℕ) : Continuous (ψ i) := continuous_of_scalarSmooth (hs i)
  have hint (i : ℕ) : Integrable (ψ i) ν :=
    (hc i).integrable_of_hasCompactSupport
      ((hK i).of_isClosed_subset isClosed_closure ((hsub i).trans interior_subset))
  -- Each scaled term contributes at most its geometric budget to the total mass.
  let m (i : ℕ) : ℝ := ∫ p, ψ i p ∂ν
  have hm (i : ℕ) : 0 ≤ m i := integral_nonneg (hψ i)
  let b (i : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ i
  let a (i : ℕ) : ℝ := b i / (1 + m i)
  have ha (i : ℕ) : 0 < a i := by
    dsimp [a, b]
    have := hm i
    positivity
  let f (i : ℕ) (p : M) : ℝ := a i * ψ i p
  have hf (i : ℕ) (p : M) : 0 ≤ f i p := mul_nonneg (ha i).le (hψ i p)
  have hsupport (i : ℕ) : sectionSupport (f i) ⊆ sectionSupport (ψ i) :=
    closure_mono fun _ hp => right_ne_zero_of_mul hp
  have hlocal : LocallyFinite (fun i => sectionSupport (f i)) := hlf.subset hsupport
  have hfinite (p : M) : (Function.support (fun i => f i p)).Finite :=
    (hlocal.point_finite p).subset fun _ hp => subset_closure hp
  let w (p : M) : ℝ := ∑ᶠ i, f i p
  have hws : PartitionData.ScalarSmooth S.smoothStructure.val w :=
    scalarContDiff_finsum
      (fun i => scalarContDiff_mul (scalarContDiff_const _ _ (a i)) (hs i)) hlocal
  have hwp (p : M) : 0 < w p := by
    apply finsum_pos (fun i => hf i p) _ (hfinite p)
    by_contra! h
    have hz (i : ℕ) : ψ i p = 0 := by
      by_contra hn
      exact (not_lt_of_ge (h i)) (mul_pos (ha i) (lt_of_le_of_ne (hψ i p) (Ne.symm hn)))
    simpa only [hz, finsum_zero, zero_ne_one] using hsum p
  -- Local finiteness gives smoothness via the finite sum and permits the
  -- pointwise identification with the nonnegative series used for integration.
  have heq (p : M) : ENNReal.ofReal (w p) = ∑' i, ENNReal.ofReal (f i p) := by
    have hsup : Function.support (fun i => ENNReal.ofReal (f i p)) ⊆ (hfinite p).toFinset := by
      intro i hi
      exact (hfinite p).mem_toFinset.mpr (fun h => hi (by simp [h]))
    change ENNReal.ofReal (∑ᶠ i, f i p) = _
    rw [finsum_eq_sum_of_support_subset _ (fun _ hi => (hfinite p).mem_toFinset.mpr hi)]
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hf i p), tsum_eq_sum (s := (hfinite p).toFinset) (fun i hi =>
      Function.notMem_support.mp (fun h => hi (hsup h)))]
  have hbound (i : ℕ) : (∫⁻ p, ENNReal.ofReal (f i p) ∂ν) ≤ (2⁻¹ : ℝ≥0∞) ^ i := by
    have hfi : Integrable (f i) ν := (hint i).const_mul (a i)
    rw [← ofReal_integral_eq_lintegral_ofReal hfi (Filter.Eventually.of_forall (hf i))]
    change ENNReal.ofReal (∫ p, a i * ψ i p ∂ν) ≤ _
    have hbpow : (2⁻¹ : ℝ≥0∞) ^ i = ENNReal.ofReal (b i) := by
      simp [b, ENNReal.ofReal_pow, ENNReal.inv_pow]
    rw [integral_const_mul, hbpow]
    apply ENNReal.ofReal_le_ofReal
    change b i / (1 + m i) * m i ≤ b i
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith [hm i])]
    have hb : 0 ≤ b i := by positivity
    nlinarith only [hb]
  refine ⟨w, hws, hwp, ?_⟩
  simp only [heq]
  have hmeas (i : ℕ) : AEMeasurable (fun p => ENNReal.ofReal (f i p)) ν :=
    ((continuous_const.mul (hc i)).measurable.ennreal_ofReal).aemeasurable
  rw [lintegral_tsum hmeas]
  exact (ENNReal.tsum_le_tsum hbound).trans_lt (by rw [ENNReal.tsum_geometric_two]; simp)

private theorem smooth_weighted_density (g : RiemannianMetric S) {w : M → ℝ}
    (hw : PartitionData.ScalarSmooth S.smoothStructure.val w) :
    IsSmoothDensity (fun p => w p • P202.VolumeData.density g p) := by
  intro K c hc p
  have hws : BundleData.SmoothOnBase S w c.source := fun x _ =>
    (scalarContDiffAt_iff ⊤ S.smoothStructure.val w x).mp (hw x)
  have hwr := MetricVolumeResults.smoothOnBase_restrict c.source c.open_source w hws p
  have hgs := MetricVolumeResults.metricDensity_smooth (P202.VolumeData.libraryMetric g) K c hc p
  simp only [map_smul, smul_eq_mul]
  exact (hwr.prod hgs).postcomp (h := fun z : ℝ × ℝ => z.1 * z.2) (by fun_prop)

/-- Every smooth boundaryless manifold has a finite Borel measure with
smooth strictly positive local density. -/
theorem exists_finiteSmoothMeasure :
    Specs.Geo0702.Causal.FiniteMeasure.ExistsFiniteSmoothMeasure.{u} := by
  intro n M _ S
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  obtain ⟨g⟩ := exists_riemannianMetric S
  let ν := Volume.measure g
  letI : IsFiniteMeasureOnCompacts ν := ⟨fun _ h => (Volume.measure_regular g).2.1 _ h⟩
  obtain ⟨w, hws, hwp, hwfin⟩ := exists_integrable_positive_weight (S := S) ν
  let W (p : M) := ENNReal.ofReal (w p)
  let μ := ν.withDensity W
  have hW : Measurable W := (continuous_of_scalarSmooth hws).measurable.ennreal_ofReal
  have hreverse : ν ≪ μ :=
    withDensity_absolutelyContinuous' hW.aemeasurable
      (Filter.Eventually.of_forall fun p => (ENNReal.ofReal_pos.mpr (hwp p)).ne')
  refine ⟨μ, g, w, ?_, hws, hwp, rfl, smooth_weighted_density g hws, ?_, ?_, ?_, ?_⟩
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hwfin
  · intro p v hv
    exact mul_pos (hwp p)
      (MetricVolumeResults.metricDensity_positive (P202.VolumeData.libraryMetric g) p v hv)
  · intro K c hc f hf hsup
    rw [lintegral_withDensity_eq_lintegral_mul ν hW hf]
    exact (Volume.measure_chart g K c hc).1 _ (hW.mul hf)
      (fun p hp => hsup (right_ne_zero_of_mul hp))
  · intro U hU hne
    exact pos_iff_ne_zero.mpr fun h => (Volume.measure_open_pos g U hU hne).ne'
      (hreverse h)
  · intro c hc A hA hnull
    exact (withDensity_absolutelyContinuous ν W)
      ((Volume.measure_chart_null g c hc A hA).mpr hnull)

end Geo0702.Causal
