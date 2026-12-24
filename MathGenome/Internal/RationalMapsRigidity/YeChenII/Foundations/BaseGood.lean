import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.BaseGood
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Density
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.GoodCenters
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.LocalAttract
import Mathlib.Analysis.Real.Sqrt

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace YeChenII

open DiskSpec (disk planeArea)
open CoefficientSpec (planeSphereBeltramiPull)
open GermSpec (Model Holomorphic ComponentwiseNonconstant)

private def excessiveCenters (u : ℂ → ℝ) (t : ℝ) : Set ℂ :=
  {z | ∃ r : ℝ, 0 < r ∧ t < (∫ w in disk z r, u w ∂planeArea) / (Real.pi * r ^ 2)}

private theorem average_le (u : ℂ → ℝ) {t : ℝ} {z : ℂ}
    (hz : z ∉ excessiveCenters u t) {r : ℝ} (hr : 0 < r) :
    (∫ w in disk z r, u w ∂planeArea) ≤ t * Real.pi * r ^ 2 := by
  have h : (∫ w in disk z r, u w ∂planeArea) / (Real.pi * r ^ 2) ≤ t :=
    le_of_not_gt (fun h => hz ⟨r, hr, h⟩)
  simpa only [mul_assoc] using (div_le_iff₀ (mul_pos Real.pi_pos (sq_pos_of_pos hr))).mp h

private theorem univalent_nonconstant {D : Set ℂ} {P : ℂ → DiskSpec.S}
    (hD : IsOpen D) (hP : InjOn P D) : ComponentwiseNonconstant D P := by
  intro x hx hc
  have ho : IsOpen (connectedComponentIn D x) := hD.connectedComponentIn
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (mem_connectedComponentIn hx))
  let y := (↑(r / 2) : ℂ) + x
  have hy_dist : dist y x = r / 2 := by
    rw [dist_eq_norm, show y - x = (↑(r / 2) : ℂ) by simp [y], Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (half_pos hr)]
  have hy := hball (show y ∈ Metric.ball x r by
    rw [Metric.mem_ball, hy_dist]
    exact half_lt_self hr)
  have hyx : y = x := hP (connectedComponentIn_subset D x hy) hx (hc hy)
  rw [hyx, dist_self] at hy_dist
  exact (half_pos hr).ne' hy_dist.symm

private theorem exceptional_density {B : ℕ → Set ℂ}
    (hm : ∀ n, MeasurableSet (B n)) (hf : ∀ n, planeArea (B n) ≠ ∞)
    (hB : Tendsto (fun n => planeArea (B n)) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℕ → Set ℂ, (∀ n, MeasurableSet (C n)) ∧
      Tendsto (fun n => planeArea (C n)) atTop (𝓝 0) ∧
      ∀ n, ∀ z ∉ C n, HasSmallExceptionalDensity (B n) δ z := by
  let v (n : ℕ) : ℂ → ℝ := (B n).indicator (fun _ => 1)
  let C (n : ℕ) := toMeasurable planeArea (excessiveCenters (v n) δ)
  have hbound (n : ℕ) : planeArea (C n) ≤ 25 * planeArea (B n) / ENNReal.ofReal δ := by
    have hv : Integrable (v n) planeArea :=
      (integrableOn_const (hf n)).integrable_indicator (hm n)
    have hpos : ∀ᵐ z ∂planeArea, 0 ≤ v n z :=
      ae_of_all _ (fun z => indicator_nonneg (fun _ _ => zero_le_one) _)
    have h := Density.centered_maximal_weak11 hv hpos δ hδ
    change planeArea (excessiveCenters (v n) δ) ≤ _ at h
    rw [show planeArea (C n) = planeArea (excessiveCenters (v n) δ)
      from measure_toMeasurable _]
    rw [show (∫ z, v n z ∂planeArea) = planeArea.real (B n)
      from integral_indicator_one (hm n), measureReal_def, ENNReal.ofReal_toReal (hf n)] at h
    exact h
  refine ⟨C, fun n => measurableSet_toMeasurable _ _, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hbound
    have hmul : Tendsto (fun n => (25 : ℝ≥0∞) * planeArea (B n)) atTop (𝓝 0) := by
      simpa using (ENNReal.Tendsto.const_mul hB (Or.inr (by norm_num : (25 : ℝ≥0∞) ≠ ∞)))
    simpa [div_eq_mul_inv] using ENNReal.Tendsto.mul_const hmul
      (Or.inr (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hδ).ne'))
  · intro n z hz r hr
    have h := average_le (v n) (fun h => hz (subset_toMeasurable _ _ h)) hr
    rw [show (∫ w in disk z r, v n w ∂planeArea) = planeArea.real (B n ∩ disk z r) by
      change (∫ w in disk z r, (B n).indicator (fun _ => (1 : ℝ)) w ∂planeArea) = _
      rw [setIntegral_indicator (hm n), setIntegral_const, smul_eq_mul, mul_one, inter_comm]] at h
    exact h

theorem centers_good : BaseGoodSpec.centers_good_type := by
  classical
  intro d hd f μ D P ω hD hDb hP _ hω hμ hInt hlim
  let err (n : ℕ) (z : ℂ) := ‖planeSphereBeltramiPull (P n) μ z - ω z‖
  let E (n : ℕ) := ∫ z in D, err n z ∂planeArea
  let u (n : ℕ) := D.indicator (err n)
  have hE (n : ℕ) : 0 ≤ E n := integral_nonneg (fun _ => norm_nonneg _)
  have hu (n : ℕ) : Integrable (u n) planeArea :=
    (hInt n).integrable_indicator hD.measurableSet
  have hu0 (n : ℕ) : ∀ᵐ z ∂planeArea, 0 ≤ u n z :=
    ae_of_all _ (fun _ => indicator_nonneg (fun _ _ => norm_nonneg _) _)
  let ε (n : ℕ) := Real.sqrt (E n) + 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    dsimp [ε]
    positivity
  have hsqrt : Tendsto (fun n => Real.sqrt (E n)) atTop (𝓝 0) := by
    change Tendsto E atTop (𝓝 0) at hlim
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hlim
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa [ε] using hsqrt.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hmax (n : ℕ) : planeArea (excessiveCenters (u n) (ε n)) ≤
      25 * ENNReal.ofReal (Real.sqrt (E n)) := by
    have h := Density.centered_maximal_weak11 (hu n) (hu0 n) (ε n) (hε n)
    change planeArea (excessiveCenters (u n) (ε n)) ≤ _ at h
    rw [show (∫ z, u n z ∂planeArea) = E n from integral_indicator hD.measurableSet] at h
    refine h.trans ((ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (hε n)).ne' (by simp)).mpr ?_)
    rw [mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    apply mul_le_mul' le_rfl
    apply ENNReal.ofReal_le_ofReal
    calc
      E n = Real.sqrt (E n) * Real.sqrt (E n) := by
        rw [← pow_two, Real.sq_sqrt (hE n)]
      _ ≤ Real.sqrt (E n) * ε n := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        exact le_add_of_nonneg_right (by positivity)
  have hhol (n : ℕ) : Holomorphic (M := .plane) (N := .sphere) D (P n) := (hP n).1
  have hnc (n : ℕ) : ComponentwiseNonconstant D (P n) :=
    univalent_nonconstant hD (hP n).2
  let F (n : ℕ) := D ∩ P n ⁻¹' DynSpec.fatouSet f
  let Q (n : ℕ) := D ∩ P n ⁻¹' {x | DynSpec.IsPeriodic f x}
  have hFOpen : IsOpen (DynSpec.fatouSet f) :=
    isOpen_sUnion fun _ h => h.1
  have hFmeas (n : ℕ) : MeasurableSet (F n) := by
    have hc := (Germs.holomorphic_iff (M := .plane) (N := .sphere) D (P n)).mp (hhol n)
    have hcD : ContinuousOn (P n) D := fun x hx => (hc.2 x hx).1.continuousWithinAt
    exact (hcD.isOpen_inter_preimage hD hFOpen).measurableSet
  have hFsub (n : ℕ) : F n ⊆ D := inter_subset_left
  have hFbound (n : ℕ) : planeArea (F n) ≤ ENNReal.ofReal (E n) := by
    have hm : ∀ᵐ y ∂DiskSpec.sphericalArea, y ∈ DynSpec.fatouSet f → μ y = 0 :=
      (ae_restrict_iff' hFOpen.measurableSet).mp hμ.1.2.2
    have hp := (Null.pullback_area (hhol n) (hnc n) DiskSpec.sphereInfty).tendsto_ae.eventually hm
    have hf : ∀ᵐ z ∂planeArea.restrict D, (F n).indicator (fun _ => (1 : ℝ)) z ≤ err n z := by
      change ∀ᵐ z ∂planeArea.restrict D, D.piecewise (P n) (fun _ => DiskSpec.sphereInfty) z ∈
      DynSpec.fatouSet f → μ (D.piecewise (P n) (fun _ => DiskSpec.sphereInfty) z) = 0 at hp
      filter_upwards [ae_restrict_mem hD.measurableSet, hp] with z hz hz0
      by_cases h : z ∈ F n
      · rw [piecewise_eq_of_mem D (P n) _ hz] at hz0
        rw [indicator_of_mem h]
        change 1 ≤ ‖μ (P n z) * CoefficientSpec.planeSphereBeltramiFactor (P n) z - ω z‖
        rw [hz0 h.2, zero_mul, zero_sub, norm_neg, hω z hz]
      · simp [indicator_of_notMem h, err]
    have hFin : planeArea (F n) ≠ ∞ :=
      ((hDb.subset (hFsub n)).measure_lt_top (μ := (volume : Measure ℂ))).ne
    have hi : Integrable ((F n).indicator (fun _ => (1 : ℝ))) planeArea :=
      (integrableOn_const hFin).integrable_indicator (hFmeas n)
    have hreal := integral_mono_ae (hi.mono_measure Measure.restrict_le_self) (hInt n) hf
    rw [setIntegral_indicator (hFmeas n), inter_eq_right.mpr (hFsub n), setIntegral_const,
      smul_eq_mul, mul_one] at hreal
    simpa [measureReal_def, ENNReal.ofReal_toReal hFin] using ENNReal.ofReal_le_ofReal hreal
  have hQ (n : ℕ) : planeArea (Q n) = 0 := by
    have hper : {x | DynSpec.IsPeriodic f x}.Countable := by
      apply (preperiodic_countable f hd).mono
      intro x hx
      exact ⟨0, by simpa [RatdefsSpec.ratIterate] using hx⟩
    have hmap : MapsTo (P n) (Q n) {x | DynSpec.IsPeriodic f x} := fun _ hz => hz.2
    change (volume : Measure ℂ) (Q n) = 0
    exact (hmap.countable_of_injOn ((hP n).2.mono inter_subset_left) hper).measure_zero _
  let bad (n : ℕ) := excessiveCenters (u n) (ε n) ∪ F n ∪ Q n
  let B (n : ℕ) := D ∩ toMeasurable planeArea (bad n)
  have hBm (n : ℕ) : MeasurableSet (B n) :=
    hD.measurableSet.inter (measurableSet_toMeasurable _ _)
  have hBs (n : ℕ) : B n ⊆ D := inter_subset_left
  have hBbound (n : ℕ) : planeArea (B n) ≤
      25 * ENNReal.ofReal (Real.sqrt (E n)) + ENNReal.ofReal (E n) := by
    calc
      planeArea (B n) ≤ planeArea (toMeasurable planeArea (bad n)) :=
        measure_mono inter_subset_right
      _ = planeArea (bad n) := measure_toMeasurable _
      _ ≤ (planeArea (excessiveCenters (u n) (ε n)) + planeArea (F n)) + planeArea (Q n) :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      _ ≤ _ := by rw [hQ, add_zero]; exact add_le_add (hmax n) (hFbound n)
  have hBl : Tendsto (fun n => planeArea (B n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ => zero_le) hBbound
    have hs : Tendsto (fun n => (25 : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt (E n)))
        atTop (𝓝 0) := by
      simpa using (ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hsqrt)
        (Or.inr (by norm_num : (25 : ℝ≥0∞) ≠ ∞)))
    simpa using hs.add (ENNReal.tendsto_ofReal hlim)
  refine ⟨ε, B, hε, hεlim, fun n => ⟨hBm n, hBs n⟩, hBl, ?_, ?_⟩
  · intro n z hz
    have hbad : z ∉ bad n := fun h => hz.2 ⟨hz.1, subset_toMeasurable _ _ h⟩
    refine ⟨hz.1, fun h => hbad (Or.inl (Or.inr ⟨hz.1, h⟩)),
      fun h => hbad (Or.inr ⟨hz.1, h⟩), ?_⟩
    intro r hr
    have h := average_le (u n) (fun h => hbad (Or.inl (Or.inl h))) hr
    simpa only [u, setIntegral_indicator hD.measurableSet, inter_comm D] using h
  · intro δ hδ
    exact exceptional_density hBm
      (fun n => ((hDb.subset (hBs n)).measure_lt_top (μ := (volume : Measure ℂ))).ne) hBl hδ

end YeChenII
