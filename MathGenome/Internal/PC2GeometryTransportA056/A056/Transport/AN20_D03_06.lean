import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_D03_06
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_D03_05
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C04_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTDensityVersions

open MeasureTheory Metric
open scoped ENNReal
namespace A056.OT

private theorem restrictedLaw {X : Type*} [MeasurableSpace X]
    (m : ProbabilityMeasure X) {A : Set X} (hA : MeasurableSet A)
    (ha : 0 < m.toMeasure.real A) :
    ∃ μ : ProbabilityMeasure X, (∀ᵐ x ∂μ.toMeasure, x ∈ A) ∧
      relativeEntropy μ m = ↑(Real.log (1 / m.toMeasure.real A)) := by
  have hn := (ENNReal.toReal_pos_iff.mp ha).1.ne'
  let μ : ProbabilityMeasure X :=
    ⟨(m.toMeasure A)⁻¹ • m.toMeasure.restrict A, ⟨by
      rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
        ENNReal.inv_mul_cancel hn (measure_ne_top _ _)]⟩⟩
  refine ⟨μ, Measure.ae_smul_measure (ae_restrict_mem hA) _, ?_⟩
  let c := 1 / m.toMeasure.real A
  let u := A.indicator (fun _ => c)
  have hu : Measurable u := measurable_const.indicator hA
  have hu0 : ∀ x, 0 ≤ u x := Set.indicator_nonneg (fun _ _ => by unfold c; positivity)
  have hd : m.toMeasure.withDensity (fun x => ENNReal.ofReal (u x)) = μ.toMeasure := by
    have he : (fun x => ENNReal.ofReal (u x)) =
        A.indicator (fun _ => (m.toMeasure A)⁻¹) := by
      funext x
      by_cases hx : x ∈ A
      · simp only [u, Set.indicator_of_mem hx, c, one_div]
        rw [ENNReal.ofReal_inv_of_pos ha, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      · simp [u, hx]
    rw [he, withDensity_indicator hA, withDensity_const]
    rfl
  rw [relativeEntropy_density μ m hu.aemeasurable (Filter.Eventually.of_forall hu0) hd]
  have he : (fun x => u x * Real.log (u x)) =
      A.indicator (fun _ => c * Real.log c) := by
    funext x
    by_cases hx : x ∈ A <;> simp [u, hx]
  have hi : Integrable (fun x => u x * Real.log (u x)) m.toMeasure := by
    rw [he]
    exact (integrable_const _).indicator hA
  rw [integral_real hi, he, integral_indicator_const _ hA, smul_eq_mul, ← mul_assoc]
  change ↑(m.toMeasure.real A * (1 / m.toMeasure.real A) * Real.log c) = (Real.log c : EReal)
  rw [one_div, mul_inv_cancel₀ ha.ne', one_mul]

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private theorem lowerCost [Nonempty X] (μ ν : Pp X 2 (by norm_num))
    {A B : Set X} (ha : ∀ᵐ x ∂μ.law.toMeasure, x ∈ A)
    (hb : ∀ᵐ x ∂ν.law.toMeasure, x ∈ B) :
    (⨅ y : B, infDist y.val A) ≤ Wp μ ν := by
  obtain ⟨π,hπ,eπ⟩ := wp_attained μ ν
  obtain ⟨hl,hr⟩ := mem_couplings_iff.mp hπ
  rw [← hl] at ha
  rw [← hr] at hb
  let D := ⨅ y : B, infDist y.val A
  have hD : 0 ≤ D := by
    have : Nonempty B := by
      obtain ⟨x,hx⟩ := hb.exists
      exact ⟨⟨x,hx⟩⟩
    exact le_ciInf fun _ => infDist_nonneg
  rw [← eπ, ← Real.sqrt_eq_rpow]
  apply Real.le_sqrt_of_sq_le
  have hi := couplingMoment (p := 2) (by norm_num) μ.2 ν.2 hπ
  suffices h : (∫ _z, D ^ 2 ∂π.toMeasure) ≤ ∫ z, dist z.1 z.2 ^ (2 : ℝ) ∂π.toMeasure by
    simpa [D] using h
  apply MeasureTheory.integral_mono_ae (integrable_const _) hi
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable ha,
    ae_of_ae_map measurable_snd.aemeasurable hb] with z hz hz'
  have hd : D ≤ infDist z.2 A :=
    ciInf_le (f := fun y : B => infDist y.val A)
      ⟨0, Set.forall_mem_range.mpr fun _ => infDist_nonneg⟩ ⟨z.2,hz'⟩
  rw [Real.rpow_two, dist_comm]
  exact pow_le_pow_left₀ hD (hd.trans (infDist_le_dist_of_mem hz)) _

private theorem wpToReference {K : ℝ} (m : ProbabilityMeasure X) (hK : 0 < K)
    (hc : WeakCDInfinity K m) (μ : ProbabilityMeasure X) {H : ℝ}
    (he : relativeEntropy μ m = ↑H) :
    Wp (p := 2) (hp := by norm_num) ⟨μ, compactMoment μ⟩ ⟨m, compactMoment m⟩ ≤
      Real.sqrt (2 / K * H) := by
  obtain ⟨_,_,h⟩ := transportEntropy m hK hc μ
  rw [he, ← EReal.coe_mul, EReal.coe_le_coe_iff] at h
  exact Real.le_sqrt_of_sq_le h

theorem setDistanceBound : Spec.setDistanceBound := by
  intro X _ _ _ _ K m hK hc A B hA hB ha hb
  have : Nonempty X := m.nonempty
  obtain ⟨μ,hu,he⟩ := restrictedLaw m hA ha
  obtain ⟨ν,hv,hf⟩ := restrictedLaw m hB hb
  let a : Pp X 2 (by norm_num) := ⟨μ, compactMoment μ⟩
  let b : Pp X 2 (by norm_num) := ⟨ν, compactMoment ν⟩
  let o : Pp X 2 (by norm_num) := ⟨m, compactMoment m⟩
  refine (lowerCost a b hu hv).trans ((wp_triangle a o b).trans ?_)
  rw [wp_symm o b]
  exact add_le_add (wpToReference m hK hc μ he) (wpToReference m hK hc ν hf)

private theorem solveMass {b r a K : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hK : 0 < K)
    (h : r ≤ a + Real.sqrt (2 / K * Real.log (1 / b))) :
    b ≤ Real.exp (-K / 2 * (max (r - a) 0) ^ 2) := by
  rcases le_or_gt (r - a) 0 with hn | hp
  · simpa [max_eq_right hn] using hb1
  rw [max_eq_left hp.le, ← Real.log_le_iff_le_exp hb]
  have hl : 0 ≤ Real.log (1 / b) := Real.log_nonneg ((le_div_iff₀ hb).mpr (by simpa))
  have hs := pow_le_pow_left₀ hp.le (show r - a ≤ Real.sqrt (2 / K * Real.log (1 / b))
    by linarith only [h]) 2
  rw [Real.sq_sqrt (mul_nonneg (by positivity) hl), div_mul_eq_mul_div,
    le_div_iff₀ hK, one_div, Real.log_inv] at hs
  linarith only [hs]

theorem concentrationBound : Spec.concentrationBound := by
  intro X _ _ _ _ K m hK hc A hA ha r _hr
  let B := {x | infDist x A < r}ᶜ
  have hB : MeasurableSet B :=
    (isOpen_lt (continuous_infDist_pt A) continuous_const).measurableSet.compl
  by_cases hb : 0 < m.toMeasure.real B
  · have : Nonempty B := (nonempty_of_measureReal_ne_zero hb.ne').to_subtype
    have hd : r ≤ ⨅ y : B, infDist y.val A :=
      le_ciInf fun y => le_of_not_gt y.property
    exact solveMass hb measureReal_le_one hK
      (hd.trans (setDistanceBound m hK hc A B hA hB ha hb))
  · exact (le_of_not_gt hb).trans (Real.exp_pos _).le

end A056.OT
