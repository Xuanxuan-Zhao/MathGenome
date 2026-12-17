import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.HLaplace
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.HProgression
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.UnitCharacters
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.HeineCantor

open MeasureTheory Set Filter Complex ArithmeticFunction
open scoped Topology ArithmeticFunction

namespace ArithmeticShiftLaws.HLaplace

noncomputable def normalizedPsi {Q : ℕ} (b : ZMod Q) (t : ℝ) : ℝ :=
  Spec.normalizedPsi b t

noncomputable def centeredPsi {Q : ℕ} (b : ZMod Q) (t : ℝ) : ℝ :=
  Spec.centeredPsi b t

noncomputable def laplace {Q : ℕ} (b : ZMod Q) (z : ℂ) : ℂ := Spec.laplace b z

noncomputable def laplaceExtension {Q : ℕ} [NeZero Q] (b : ZMod Q) (z : ℂ) : ℂ :=
  Spec.laplaceExtension b z

theorem normalizedPsi_bounds : Spec.NormalizedPsiBounds := by
  intro Q b
  change Measurable (normalizedPsi b) ∧ _
  have hpsi : Measurable (HProgression.Spec.progressionPsi b) :=
    (HProgression.progressionPsi_monotone b).measurable
  refine ⟨Measurable.ite measurableSet_Ici
    (Real.continuous_exp.measurable.comp measurable_neg |>.mul
      (hpsi.comp Real.continuous_exp.measurable)) measurable_const, ?_⟩
  intro t
  by_cases ht : 0 ≤ t
  · have het : 1 ≤ Real.exp t := Real.one_le_exp ht
    obtain ⟨hn, hle⟩ := HProgression.progressionPsi_bounds b het
    simp only [Spec.normalizedPsi, ite_eq_left ht]
    refine ⟨mul_nonneg (Real.exp_pos _).le hn, ?_⟩
    calc
      _ ≤ Real.exp (-t) * ((Real.log 4 + 4) * Real.exp t) :=
        mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
      _ = _ := by rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  · simp [Spec.normalizedPsi, ht, add_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4))]

private theorem exponential_integrable {s : ℂ} (hs : 0 < s.re) (a : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ))) (Ici a) :=
  (integrableOn_Ici_iff_integrableOn_Ioi).mpr
    (integrableOn_exp_mul_complex_Ioi (by simpa using hs) a)

private theorem exponential_integral {s : ℂ} (hs : 0 < s.re) (a : ℝ) :
    (∫ t in Ici a, Complex.exp (-s * (t : ℂ))) = Complex.exp (-s * (a : ℂ)) / s := by
  rw [integral_Ici_eq_integral_Ioi,
    integral_exp_mul_complex_Ioi (by simpa using hs), neg_div_neg_eq]

/-- One Dirichlet coefficient contributes to the Laplace integrand from `log n` onward. -/
private noncomputable def tail {Q : ℕ} (b : ZMod Q) (s : ℂ) (n : ℕ) : ℝ → ℂ :=
  (Ici (Real.log (n : ℝ))).indicator
    (fun t : ℝ ↦ (vonMangoldt.residueClass b n : ℂ) * Complex.exp (-s * (t : ℂ)))

private theorem tail_integrable {Q : ℕ} (b : ZMod Q) {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    Integrable (tail b s n) :=
  (integrable_indicator_iff measurableSet_Ici).mpr
    ((exponential_integrable hs _).const_mul _)

private theorem tail_integral {Q : ℕ} (b : ZMod Q) {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    (∫ t, tail b s n t) =
      LSeries.term (fun k ↦ (vonMangoldt.residueClass b k : ℂ)) s n / s := by
  rw [tail, integral_indicator measurableSet_Ici, integral_const_mul, exponential_integral hs,
    ← mul_div_assoc]
  by_cases hn : n = 0
  · subst n
    simp [vonMangoldt.residueClass]
  · rw [LSeries.term_of_ne_zero hn]
    simp only [div_eq_mul_inv]
    rw [← Complex.cpow_neg, Complex.cpow_def_of_ne_zero
        (Nat.cast_ne_zero.mpr hn), ← Complex.ofReal_natCast, ← Complex.ofReal_log n.cast_nonneg,
      mul_comm (-s)]

/-- The absolute integral of a tail is the corresponding term at the real exponent,
scaled by the reciprocal of that exponent. -/
private theorem tail_integral_norm {Q : ℕ} (b : ZMod Q) {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    (∫ t, ‖tail b s n t‖) =
      ‖LSeries.term (fun k ↦ (vonMangoldt.residueClass b k : ℂ)) s n‖ / s.re := by
  have heq (t : ℝ) : ‖tail b s n t‖ = (tail b (s.re : ℂ) n t).re := by
    by_cases ht : t ∈ Ici (Real.log (n : ℝ))
    · simp [tail, ht, norm_exp, Complex.mul_re, Complex.mul_im,
        Real.norm_of_nonneg (vonMangoldt.residueClass_nonneg b n), Complex.exp_re]
    · simp [tail, ht]
  simp_rw [heq]
  rw [(by simpa only [RCLike.re_eq_complex_re] using
    integral_re (tail_integrable b (s := (s.re : ℂ)) (by simpa) n) :
      (∫ t, (tail b (s.re : ℂ) n t).re) = (∫ t, tail b (s.re : ℂ) n t).re),
    tail_integral b (s := (s.re : ℂ)) (by simpa)]
  by_cases hn : n = 0
  · subst n
    simp
  · rw [LSeries.norm_term_eq, ite_eq_right hn, LSeries.term_of_ne_zero hn,
      Complex.div_ofReal_re, ← Complex.ofReal_natCast,
      ← Complex.ofReal_cpow n.cast_nonneg, ← Complex.ofReal_div, Complex.ofReal_re,
      Complex.norm_real, Real.norm_of_nonneg (vonMangoldt.residueClass_nonneg b n)]

private theorem sum_tail {Q : ℕ} (b : ZMod Q) (z : ℂ) (t : ℝ) :
    (∑' n, tail b (1 + z) n t) =
      Complex.exp (-z * (t : ℂ)) * (normalizedPsi b t : ℂ) := by
  have hmem {n : ℕ} (hn : n ≠ 0) :
      t ∈ Ici (Real.log (n : ℝ)) ↔ n ∈ Finset.Ioc 0 ⌊Real.exp t⌋₊ := by
    rw [mem_Ici, Real.log_le_iff_le_exp (by exact_mod_cast Nat.pos_of_ne_zero hn),
      Finset.mem_Ioc, Nat.le_floor_iff (Real.exp_pos t).le]
    simp [Nat.pos_of_ne_zero hn]
  have hzero : tail b (1 + z) 0 t = 0 := by
    simp [tail, indicator_apply, vonMangoldt.residueClass]
  by_cases ht : 0 ≤ t
  · rw [tsum_eq_sum (s := Finset.Ioc 0 ⌊Real.exp t⌋₊)]
    · simp only [normalizedPsi, Spec.normalizedPsi, ite_eq_left ht, HProgression.Spec.progressionPsi,
        Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_sum,
        ← mul_assoc, ← Complex.exp_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [tail, indicator_of_mem ((hmem (Finset.mem_Ioc.mp hn).1.ne').mpr hn), mul_comm]
      congr 2
      ring
    · intro n hn
      rcases eq_or_ne n 0 with rfl | hn0
      · exact hzero
      · exact indicator_of_notMem (mt (hmem hn0).mp hn) _
  · simp only [normalizedPsi, Spec.normalizedPsi, ite_eq_right ht, Complex.ofReal_zero, mul_zero]
    rw [tsum_eq_sum (s := ∅), Finset.sum_empty]
    intro n _
    rcases eq_or_ne n 0 with rfl | hn
    · exact hzero
    · apply indicator_of_notMem
      intro h
      have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have ht' := (Real.log_le_iff_le_exp (zero_lt_one.trans_le hn')).mp h
      exact ht (Real.one_le_exp_iff.mp (hn'.trans ht'))

private theorem normalized_transform {Q : ℕ} (b : ZMod Q) {z : ℂ} (hz : 0 < z.re) :
    (∫ t in Ici (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (normalizedPsi b t : ℂ)) =
      LSeries (fun n ↦ (vonMangoldt.residueClass b n : ℂ)) (1 + z) / (1 + z) := by
  have hs : 1 < (1 + z).re := by simpa
  have hs' : 0 < (1 + z).re := zero_lt_one.trans hs
  have hsum : Summable (fun n ↦ ‖LSeries.term
      (fun k ↦ (vonMangoldt.residueClass b k : ℂ)) (1 + z) n‖) := by
    refine (summable_norm_iff.mpr (LSeriesSummable_vonMangoldt hs)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ LSeries.norm_term_le (1 + z) ?_
    simp only [Complex.norm_real,
      Real.norm_of_nonneg (vonMangoldt.residueClass_nonneg b n),
      Real.norm_of_nonneg vonMangoldt_nonneg]
    exact vonMangoldt.residueClass_le b n
  rw [← integral_indicator measurableSet_Ici]
  have heq (t : ℝ) :
      (Ici (0 : ℝ)).indicator (fun u : ℝ ↦
        Complex.exp (-z * (u : ℂ)) * (normalizedPsi b u : ℂ)) t =
      Complex.exp (-z * (t : ℂ)) * (normalizedPsi b t : ℂ) := by
    by_cases ht : 0 ≤ t
    · exact indicator_of_mem ht _
    · simp [ht, normalizedPsi, Spec.normalizedPsi]
  simp_rw [heq, ← sum_tail]
  rw [← integral_tsum_of_summable_integral_norm (tail_integrable b hs')]
  · simp_rw [tail_integral b hs', tsum_div_const, LSeries]
  · simpa only [tail_integral_norm b hs'] using hsum.div_const (1 + z).re

theorem laplace_series : Spec.LaplaceSeries := by
  intro Q b z hz
  let c : ℂ := (HProgression.Spec.progressionConstant Q : ℂ)
  let e : ℝ → ℂ := fun t ↦ Complex.exp (-z * (t : ℂ))
  have he : IntegrableOn e (Ici 0) := exponential_integrable hz 0
  obtain ⟨hm, hbound⟩ := normalizedPsi_bounds b
  have hA : IntegrableOn (fun t ↦ e t * (normalizedPsi b t : ℂ)) (Ici 0) := by
    apply (he.norm.mul_const (Real.log 4 + 4)).mono'
    · have hme : Measurable e := by fun_prop
      exact (hme.mul (Complex.continuous_ofReal.measurable.comp hm)).aestronglyMeasurable
    · exact Eventually.of_forall fun t ↦ by
        rw [normalizedPsi, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hbound t).1]
        exact mul_le_mul_of_nonneg_left (hbound t).2 (norm_nonneg _)
  have hc : IntegrableOn (fun t ↦ c * e t) (Ici 0) := he.const_mul c
  have hEq : EqOn (fun t : ℝ ↦ e t * (centeredPsi b t : ℂ))
      (fun t ↦ e t * (normalizedPsi b t : ℂ) - c * e t) (Ici 0) := by
    intro t ht
    simp only [centeredPsi, Spec.centeredPsi, ite_eq_left (show 0 ≤ t from ht),
      normalizedPsi, Complex.ofReal_sub, sub_mul, c, mul_comm (e t)]
  constructor
  · exact (hA.sub hc).congr_fun hEq.symm measurableSet_Ici
  · change (∫ t in Ici 0, e t * (centeredPsi b t : ℂ)) = _
    rw [setIntegral_congr_fun measurableSet_Ici hEq, integral_sub hA hc,
      normalized_transform b hz, integral_const_mul, exponential_integral hz 0]
    simp [c, div_eq_mul_inv]

private theorem constant_cast (Q : ℕ) :
    (HProgression.Spec.progressionConstant Q : ℂ) = (Q.totient : ℂ)⁻¹ := by
  simp [HProgression.Spec.progressionConstant, one_div]

theorem laplace_formula : Spec.LaplaceFormula := by
  intro Q _ b hb z hz
  have hs : 1 < (1 + z).re := by simpa
  have hchar (χ : DirichletCharacter ℂ Q) : χ b⁻¹ = star (χ b) := by
    obtain ⟨u, rfl⟩ := hb
    rw [ZMod.inv_coe_unit, UnitCharacters.apply_inv_eq_conj]
  rw [(laplace_series b hz).2, vonMangoldt.LSeries_residueClass_eq hb hs]
  simp_rw [hchar, constant_cast, mul_div_right_comm]

private theorem one_add_ne_zero {z : ℂ} (hz : 0 ≤ z.re) : 1 + z ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [add_re, one_re, zero_re] at hre
  linarith

theorem laplace_boundary : Spec.LaplaceBoundary := by
  intro Q _ b hb
  have heq : EqOn (laplace b) (laplaceExtension b) {z | 0 < z.re} := by
    intro z hz
    have hz' : 0 < z.re := hz
    have hs : 1 < (1 + z).re := by simpa
    have hn : z ≠ 0 := fun h ↦ by simp [h] at hz'
    change Spec.laplace b z = _
    rw [(laplace_series b hz').2, laplaceExtension, Spec.laplaceExtension,
      vonMangoldt.eqOn_LFunctionResidueClassAux hb hs]
    simp only [add_sub_cancel_left, constant_cast]
    field_simp [one_add_ne_zero hz'.le]
    ring
  have hcont : ContinuousOn (laplaceExtension b) {z | 0 ≤ z.re} := by
    have hshift : MapsTo (fun z : ℂ ↦ 1 + z) {z | 0 ≤ z.re} {s | 1 ≤ s.re} := by
      intro z hz
      change 1 ≤ (1 + z).re
      simpa using hz
    unfold laplaceExtension Spec.laplaceExtension
    exact (((vonMangoldt.continuousOn_LFunctionResidueClassAux b).comp
      (continuous_const.add continuous_id).continuousOn hshift).sub continuousOn_const).div
        (continuous_const.add continuous_id).continuousOn (fun _ ↦ one_add_ne_zero)
  have him (u : ℝ) : ((u : ℂ) * Complex.I).re = 0 := by simp [Complex.mul_re]
  refine ⟨heq, hcont,
    hcont.comp_continuous (by fun_prop) (fun u ↦ by simp [him]), ?_⟩
  intro K hK
  let f : ℝ × ℝ → ℂ := fun p ↦ laplaceExtension b ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
  have hprod : IsCompact (Icc (0 : ℝ) 1 ×ˢ K) := isCompact_Icc.prod hK
  have hf : ContinuousOn f (Icc (0 : ℝ) 1 ×ˢ K) := by
    refine hcont.comp (by fun_prop) ?_
    intro p hp
    change 0 ≤ ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I).re
    simpa [him] using hp.1.1
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hmono⟩ :=
    Metric.uniformContinuousOn_iff.mp (hprod.uniformContinuousOn_of_continuous hf) ε hε
  filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one hδ)] with σ hσ u hu
  have hp : (σ, u) ∈ Icc (0 : ℝ) 1 ×ˢ K :=
    ⟨⟨hσ.1.le, ((lt_min_iff.mp hσ.2).1).le⟩, hu⟩
  have hq : ((0 : ℝ), u) ∈ Icc (0 : ℝ) 1 ×ˢ K := ⟨⟨le_rfl, zero_le_one⟩, hu⟩
  have hd : dist ((0 : ℝ), u) (σ, u) < δ := by
    simpa [dist_prod_same_right, Real.dist_eq, abs_of_pos hσ.1] using (lt_min_iff.mp hσ.2).2
  have hz : (↑σ + ↑u * Complex.I : ℂ) ∈ {z | 0 < z.re} := by
    simpa [him] using hσ.1
  change dist (laplaceExtension b _) (laplace b _) < ε
  rw [heq hz]
  simpa [f] using hmono (0, u) hq (σ, u) hp hd

end ArithmeticShiftLaws.HLaplace
