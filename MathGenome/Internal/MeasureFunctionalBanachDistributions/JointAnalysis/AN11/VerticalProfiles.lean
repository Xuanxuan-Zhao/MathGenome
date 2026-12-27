import Mathlib.Analysis.MeanInequalitiesPow
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.VerticalProfiles
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
open P102.Specs.U3 (Euclidean)
namespace JointAnalysis.AN11.VerticalProfiles
open Specs.JointAnalysis.AN11.Diagonal Specs.JointAnalysis.AN11.PowerModel
open Specs.JointAnalysis.AN11.VerticalProfiles
variable {n : ℕ} {p q : ℝ≥0∞} {γ : ℝ} {a : Axis (n+1)}

private def splitPoint : Euclidean (n+1) ≃ᵐ ℝ × Euclidean n :=
  (MeasurableEquiv.toLp 2 _).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last n)).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 _)))

private lemma split_eq (x : Euclidean (n+1)) :
    splitPoint x = (vertical x, tangential x) := by
  refine Prod.ext rfl ?_
  ext i
  change x ((Fin.last n).succAbove i) = x i.castSucc
  rw [Fin.succAbove_last_apply]

private lemma split_vol : MeasurePreserving (@splitPoint n) volume volume :=
  ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin n))).comp
    ((volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last n)).comp
      (PiLp.volume_preserving_toLp (Fin (n+1))).symm)

private lemma density_map {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {f : X → Y} (hf : Measurable f) {g : Y → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity (g ∘ f)).map f = (μ.map f).withDensity g := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
    setLIntegral_map hs hg hf]
  rfl

private lemma dens (γ : ℝ) : Measurable (fun t => ENNReal.ofReal (linePower γ t)) :=
  (continuous_abs.measurable.pow measurable_const).ennreal_ofReal

private lemma split_map :
    (spatial (@weight n γ) p).map splitPoint =
      (spatial (linePower γ) p).prod volume := by
  unfold spatial
  split
  · exact split_vol.map_eq
  · unfold weighted
    rw [prod_withDensity_left (dens γ)]
    exact (density_map splitPoint.measurable ((dens γ).comp measurable_fst)).trans
      (by rw [split_vol.map_eq]; rfl)


private lemma scale_map {c : ℝ} (hc : 0 < c) :
    (weighted (linePower γ)).map (fun t => c * t) =
    ENNReal.ofReal (c ^ (-(1+γ))) • weighted (linePower γ) := by
  let d := fun t => ENNReal.ofReal (linePower γ t)
  have he : d = ((ENNReal.ofReal ((c⁻¹)^γ)) • d) ∘ (fun t => c * t) := by
    funext t
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, d, linePower]
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (abs_nonneg _),
      abs_mul, abs_of_pos hc, inv_mul_cancel_left₀ hc.ne']
  have hm : (volume : Measure ℝ).map (fun t => c * t) = ENNReal.ofReal (c⁻¹) • volume := by
    simpa [smul_eq_mul, abs_of_pos (inv_pos.mpr hc)] using
      (Measure.map_addHaar_smul (volume : Measure ℝ) hc.ne')
  change (volume.withDensity d).map _ = _ • volume.withDensity d
  conv_lhs => rw [he]
  rw [density_map (f := fun t => c*t) (g := ENNReal.ofReal ((c⁻¹)^γ) • d) (by fun_prop) (by exact measurable_const.mul (dens γ)), hm,
    withDensity_smul_measure, withDensity_smul _ (dens γ), smul_smul,
    ← ENNReal.ofReal_mul (by positivity), Real.inv_rpow hc.le, Real.rpow_neg hc.le,
    Real.rpow_add hc, Real.rpow_one, mul_inv]

private lemma scale_norm (f : ℝ → ℝ≥0∞) {c : ℝ} (hc : 0 < c) :
    eLpNorm (fun t => f (c*t)) p (spatial (linePower γ) p) =
      ENNReal.ofReal (c ^ (-(1+γ)/p.toReal)) * eLpNorm f p (spatial (linePower γ) p) := by
  have he : MeasurableEmbedding (fun t : ℝ => c * t) :=
    (Homeomorph.mulLeft₀ c hc.ne').measurableEmbedding
  change eLpNorm (f ∘ fun t => c*t) _ _ = _
  rw [← he.eLpNorm_map_measure (g := f)]
  unfold spatial
  split
  · rename_i hp
    have hm : (volume : Measure ℝ).map (fun t => c * t) = ENNReal.ofReal (c⁻¹) • volume := by
      simpa [smul_eq_mul, abs_of_pos (inv_pos.mpr hc)] using
        (Measure.map_addHaar_smul (volume : Measure ℝ) hc.ne')
    rw [hm, eLpNorm_smul_measure_of_ne_zero (by positivity)]
    simp [hp]
  · rw [scale_map hc, eLpNorm_smul_measure_of_ne_zero (by positivity), smul_eq_mul,
      ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.ofReal_rpow_of_pos (by positivity),
      ← Real.rpow_mul hc.le, ← mul_div_assoc, mul_one]

private lemma tensor {μ : Measure ℝ} {f : ℝ → ℝ≥0∞} {g : Euclidean n → ℝ≥0∞}
    (hp : p ≠ 0) (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g volume) :
    eLpNorm (fun z => f z.1 * g z.2) p (μ.prod volume) = eLpNorm f p μ * eLpNorm g p volume := by
  have hm : AEStronglyMeasurable (fun z => f z.1 * g z.2) (μ.prod volume) :=
    (hf.comp_fst.aemeasurable.mul hg.comp_snd.aemeasurable).aestronglyMeasurable
  by_cases ht : p = ∞
  · subst p
    rw [eLpNorm_exponent_top hm, eLpNorm_exponent_top hf, eLpNorm_exponent_top hg]
    simp only [eLpNormEssSup, enorm_eq_self]
    apply le_antisymm
    · refine essSup_le_of_ae_le _ ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ENNReal.ae_le_essSup (μ := μ) f),
        Measure.quasiMeasurePreserving_snd.ae (ENNReal.ae_le_essSup (μ := volume) g)] with z hz hz'
      exact mul_le_mul' hz hz'
    · rw [mul_comm, ← ENNReal.essSup_const_mul]
      refine essSup_le_of_ae_le _ ?_
      filter_upwards [Measure.ae_ae_of_ae_prod (ENNReal.ae_le_essSup (μ := μ.prod volume)
        (fun z : ℝ × Euclidean n => f z.1 * g z.2))] with x hx
      rw [mul_comm, ← ENNReal.essSup_const_mul]
      exact essSup_le_of_ae_le _ hx
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp ht hm,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp ht hf,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp ht hg]
  simp only [enorm_eq_self, ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg]
  rw [lintegral_prod_mul (hf.aemeasurable.pow_const _) (hg.aemeasurable.pow_const _),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]


private def dil (a : Axis (n+1)) (j : ℕ) := (2 : ℝ) ^ ((j : ℝ) * a (Fin.last n))

private lemma block (hp : p ≠ 0) (s : ℝ) (j : ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    {v : Euclidean n → ℂ} (hv : AEStronglyMeasurable v volume) :
    factor s j * eLpNorm (fun z => f (dil a j * z.1) * ‖v z.2‖ₑ) p
      ((spatial (linePower γ) p).prod volume) =
    eLpNorm f p (spatial (linePower γ) p) *
      (factor (s - sigma a γ p) j * eLpNorm v p volume) := by
  have hm : Measurable (fun t => f (dil a j * t)) := hf.comp (by fun_prop)
  rw [tensor hp hm.aestronglyMeasurable hv.enorm.aestronglyMeasurable, eLpNorm_enorm v hv,
    scale_norm f (show 0 < dil a j by unfold dil; positivity)]
  have he : factor s j * ENNReal.ofReal (dil a j ^ (-(1+γ)/p.toReal)) =
      factor (s - sigma a γ p) j := by
    unfold factor dil sigma
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    split
    · rename_i h
      simp [h]
    · congr 2
      ring
  rw [← he]
  ac_rfl

section
variable {X I : Type} [MeasurableSpace X] {μ : Measure X} [Countable I]

private lemma power_eq (hp : p ≠ 0) (ht : p ≠ ∞) {f : X → ℝ≥0∞}
    (hf : AEMeasurable f μ) :
    eLpNorm f p μ ^ p.toReal = ∫⁻ x, f x ^ p.toReal ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp ht hf.aestronglyMeasurable,
    ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ (ENNReal.toReal_pos hp ht).ne',
    ENNReal.rpow_one]
  simp

private lemma seq_power (hp : p ≠ 0) (ht : p ≠ ∞) (f : ℕ → ℝ≥0∞) :
    eLpNorm f p .count ^ p.toReal = ∑' j, f j ^ p.toReal := by
  rw [power_eq hp ht (measurable_of_countable f).aemeasurable, lintegral_count]

private lemma seq_meas (hq : q ≠ 0) {f : ℕ → X → ℝ≥0∞} (hf : ∀ j, AEMeasurable (f j) μ) :
    AEMeasurable (fun x => eLpNorm (fun j => f j x) q .count) μ := by
  by_cases ht : q = ∞
  · subst q
    simp only [eLpNorm_exponent_top (measurable_of_countable _).aestronglyMeasurable,
      eLpNormEssSup_count, enorm_eq_self]
    exact .iSup hf
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal hq ht
    (measurable_of_countable _).aestronglyMeasurable, enorm_eq_self, lintegral_count]
  exact (AEMeasurable.tsum fun j => (hf j).pow_const _).pow_const _

private lemma seq_le (hq : 1 ≤ q) (f : ℕ → ℝ≥0∞) : eLpNorm f q .count ≤ ∑' j, f j := by
  by_cases ht : q = ∞
  · subst q
    rw [eLpNorm_exponent_top (measurable_of_countable _).aestronglyMeasurable,
      eLpNormEssSup_count]
    simpa using (iSup_le (fun i => ENNReal.le_tsum (f := f) i))
  have h := (zero_lt_one.trans_le hq).ne'
  rw [← ENNReal.rpow_le_rpow_iff (ENNReal.toReal_pos h ht), seq_power h ht,
    ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => le_trans ?_ (ENNReal.rpow_le_rpow (ENNReal.sum_le_tsum s)
    ENNReal.toReal_nonneg)
  have hq' : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono ht hq
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos (ENNReal.toReal_pos h ht)]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (ENNReal.add_rpow_le_rpow_add _ _ hq')

private lemma mink (hp : 1 ≤ p) (ht : p ≠ ∞) {f : I → X → ℝ≥0∞}
    (hf : ∀ i, AEMeasurable (f i) μ) :
    eLpNorm (fun x => ∑' i, f i x) p μ ≤ ∑' i, eLpNorm (f i) p μ := by
  classical
  have h := (zero_lt_one.trans_le hp).ne'
  have hpos := ENNReal.toReal_pos h ht
  let F := fun s : Finset I => ∑ i ∈ s, f i
  have hm (s : Finset I) : AEMeasurable (F s) μ := by
    simp only [F, Finset.sum_fn]
    exact Finset.aemeasurable_fun_sum _ fun i _ => hf i
  have hd : Monotone (fun s x => F s x ^ p.toReal) := by
    intro s t hst x
    apply ENNReal.rpow_le_rpow _ hpos.le
    simp only [F, Finset.sum_apply]
    exact Finset.sum_le_sum_of_subset hst
  have he (x : X) : (∑' i, f i x) ^ p.toReal = ⨆ s, F s x ^ p.toReal := by
    rw [ENNReal.tsum_eq_iSup_sum]
    simp only [F, Finset.sum_apply]
    exact
      (ENNReal.orderIsoRpow _ hpos).map_iSup (fun s : Finset I => ∑ i ∈ s, f i x)
  rw [← ENNReal.rpow_le_rpow_iff hpos, power_eq h ht (AEMeasurable.tsum hf)]
  simp_rw [he]
  rw [lintegral_iSup_directed (fun s => (hm s).pow_const _) hd.directed_le]
  refine iSup_le fun s => ?_
  rw [← power_eq h ht (hm s), ENNReal.rpow_le_rpow_iff hpos]
  exact (eLpNorm_sum_le hp).trans (ENNReal.sum_le_tsum s)

private lemma disjoint_norm (hp : p ≠ 0) (ht : p ≠ ∞) {f : ℕ → X → ℝ≥0∞}
    (hf : ∀ i, AEMeasurable (f i) μ)
    (hd : ∀ x i j, f i x ≠ 0 → f j x ≠ 0 → i = j) :
    eLpNorm (fun x => ∑' i, f i x) p μ = eLpNorm (fun i => eLpNorm (f i) p μ) p .count := by
  have hpos := ENNReal.toReal_pos hp ht
  apply (ENNReal.orderIsoRpow _ hpos).injective
  change (eLpNorm _ p μ) ^ p.toReal = (eLpNorm _ p .count) ^ p.toReal
  rw [power_eq hp ht (AEMeasurable.tsum hf), seq_power hp ht]
  simp_rw [fun i => power_eq hp ht (hf i)]
  rw [← lintegral_tsum (fun i => (hf i).pow_const _)]
  refine lintegral_congr fun x => ?_
  by_cases hx : ∃ i, f i x ≠ 0
  · obtain ⟨i, hi⟩ := hx
    have hz (j) (hj : j ≠ i) : f j x = 0 := Classical.byContradiction fun h => hj (hd x j i h hi)
    rw [tsum_eq_single i hz, tsum_eq_single i (fun j hj => by
      rw [hz j hj, ENNReal.zero_rpow_of_pos hpos])]
  · push Not at hx
    simp [hx, ENNReal.zero_rpow_of_pos hpos]
end

private def ann : Set ℝ := {t | 1 ≤ |t| ∧ |t| < 2}
private lemma mann : MeasurableSet ann :=
  (measurableSet_le measurable_const continuous_abs.measurable).inter
    (measurableSet_lt continuous_abs.measurable measurable_const)

private lemma ann_lt (γ : ℝ) : weighted (linePower γ) ann < ∞ := by
  have hs : volume ann < ∞ := lt_of_le_of_lt (measure_mono
    (show ann ⊆ Set.Icc (-2) 2 from fun t ht => abs_le.mp ht.2.le)) isCompact_Icc.measure_lt_top
  rw [weighted, withDensity_apply _ mann]
  refine lt_of_le_of_lt (setLIntegral_mono' mann (g := fun _ => ENNReal.ofReal
    ((2 : ℝ) ^ |γ|)) ?_) ?_
  · intro t ht
    apply ENNReal.ofReal_le_ofReal
    exact (Real.rpow_le_rpow_of_exponent_le ht.1 (le_abs_self γ)).trans
      (Real.rpow_le_rpow (abs_nonneg _) ht.2.le (abs_nonneg _))
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hs

/- Split the scaled argument into shells 2^m ≤ |u| < 2^(m+1). Pulling each
   piece back to the same annulus keeps the measure estimate independent of m. -/
private def part (η : SchwartzMap ℝ ℂ) (m : ℤ) (t : ℝ) :=
  ann.indicator (fun u => ‖η ((2 : ℝ) ^ (m : ℝ) * u)‖ₑ)
    ((2 : ℝ) ^ (-(m : ℝ)) * t)

private lemma part_meas (η : SchwartzMap ℝ ℂ) (m : ℤ) : Measurable (part η m) :=
  (Measurable.indicator (by have := η.continuous.measurable; fun_prop) mann).comp (by fun_prop)

private lemma cover (η : SchwartzMap ℝ ℂ) {t : ℝ} (ht : t ≠ 0) :
    ‖η t‖ₑ ≤ ∑' m, part η m t := by
  obtain ⟨m, hm, hm'⟩ := exists_mem_Ico_zpow (abs_pos.mpr ht) (show (1 : ℝ) < 2 by norm_num)
  refine le_trans ?_ (ENNReal.le_tsum (f := fun m => part η m t) m)
  have ha : (2 : ℝ) ^ (-(m : ℝ)) * t ∈ ann := by
    unfold ann
    simp only [Set.mem_ofPred_eq, abs_div, abs_of_pos (show 0 < (2:ℝ)^m by positivity),
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_intCast, inv_mul_eq_div]
    rw [le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity), one_mul, mul_comm]
    rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one] at hm'
    exact ⟨hm, hm'⟩
  rw [part, Set.indicator_of_mem ha, ← mul_assoc, ← Real.rpow_add (by norm_num : (0:ℝ) < 2),
    add_neg_cancel, Real.rpow_zero, one_mul]

private lemma part_bound (hp : p ≠ 0) (ht : p ≠ ∞) (η : SchwartzMap ℝ ℂ) (k : ℕ) (m : ℤ) :
    eLpNorm (part η m) p (spatial (linePower γ) p) ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * ((1+γ)/p.toReal - k))) *
        (ENNReal.ofReal (SchwartzMap.seminorm ℝ k 0 η) *
          weighted (linePower γ) ann ^ (1 / p.toReal)) := by
  let r := (2 : ℝ) ^ (m : ℝ)
  have hr : 0 < r := by unfold r; positivity
  let C := SchwartzMap.seminorm ℝ k 0 η
  have hc : 0 ≤ C := apply_nonneg _ _
  let f := ann.indicator (fun u => ‖η (r*u)‖ₑ)
  have hf : Measurable f := Measurable.indicator (by have := η.continuous.measurable; fun_prop) mann
  have hb : eLpNorm f p (spatial (linePower γ) p) ≤
      ENNReal.ofReal (C / r^k) * weighted (linePower γ) ann ^ (1 / p.toReal) := by
    rw [spatial, ite_eq_right ht, ← enorm_eq_self (ENNReal.ofReal (C / r^k)),
      ← eLpNorm_indicator_const mann.nullMeasurableSet hp ht]
    refine eLpNorm_mono_enorm hf.aestronglyMeasurable fun u => ?_
    simp only [f, enorm_eq_self]
    by_cases hu : u ∈ ann
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, ← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      rw [le_div_iff₀ (by positivity), mul_comm]
      have hru : r ≤ ‖r*u‖ := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr]
        exact le_mul_of_one_le_right hr.le hu.1
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hru k) (norm_nonneg _)).trans ?_
      simpa [C] using SchwartzMap.le_seminorm ℝ k 0 η (r*u)
    · simp [hu]
  unfold part
  rw [scale_norm f (show 0 < (2:ℝ)^(-(m:ℝ)) by positivity)]
  refine (mul_le_mul_right hb _).trans_eq ?_
  rw [div_eq_inv_mul C, ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  unfold r
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  unfold C; ring_nf


private lemma geo {b : ℝ} (hb : b < 0) {C : ℝ≥0∞} (hc : C < ∞) :
    (∑' j : ℕ, ENNReal.ofReal ((2:ℝ) ^ (b * j)) * C) < ∞ := by
  simp_rw [Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_pow (show 0 ≤ (2:ℝ)^b by positivity)]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  apply ENNReal.mul_lt_top _ hc
  apply ENNReal.inv_lt_top.mpr
  exact (tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) hb)))

/- At positive scales take k > (1+γ)/p as the polynomial weight exponent.
   At negative scales the zeroth seminorm suffices since γ > -1. -/
private lemma parts_lt (hp : p ≠ 0) (ht : p ≠ ∞) (hγ : -1 < γ) (η : SchwartzMap ℝ ℂ) :
    (∑' m, eLpNorm (part η m) p (spatial (linePower γ) p)) < ∞ := by
  let b := (1+γ)/p.toReal
  have hb : 0 < b := div_pos (by linarith) (ENNReal.toReal_pos hp ht)
  let C := fun k => ENNReal.ofReal (SchwartzMap.seminorm ℝ k 0 η) *
          weighted (linePower γ) ann ^ (1 / p.toReal)
  have hc (k) : C k < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) (ann_lt γ).ne)
  rw [tsum_of_nat_of_neg_add_one ENNReal.summable ENNReal.summable]
  apply ENNReal.add_lt_top.mpr
  constructor
  · obtain ⟨k,hk⟩ := exists_nat_gt b
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun j => ?_) (geo (sub_neg.mpr hk) (hc k))
    exact (part_bound hp ht η k (γ := γ) j).trans_eq (by simp [C, b, mul_comm])
  · refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun j => ?_) (geo (neg_lt_zero.mpr hb) (hc 0))
    apply le_trans (part_bound hp ht η 0 (γ := γ) (-(↑j + 1)))
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    change -(↑j + 1) * (b - 0) ≤ -b * ↑j
    linarith

private lemma nz (γ : ℝ) (p : ℝ≥0∞) : ∀ᵐ t ∂spatial (linePower γ) p, t ≠ 0 := by
  unfold spatial
  split
  · exact Measure.ae_ne _ _
  · exact (Measure.ae_ne volume (0:ℝ)).filter_mono (withDensity_absolutelyContinuous _ _).ae_le

private lemma finite_eta (hp : 1 ≤ p) (hγ : -1 < γ) (η : SchwartzMap ℝ ℂ) :
    eLpNorm η p (spatial (linePower γ) p) < ∞ := by
  by_cases ht : p = ∞
  · subst p
    simpa [spatial] using (η.memLp ∞ volume).eLpNorm_lt_top
  have hm (i) := (part_meas η i).aemeasurable (μ := spatial (linePower γ) p)
  refine lt_of_le_of_lt (eLpNorm_mono_enorm_ae η.continuous.aestronglyMeasurable ?_)
    ((mink hp ht hm).trans_lt (parts_lt (zero_lt_one.trans_le hp).ne' ht hγ η))
  filter_upwards [nz γ p] with t ht'
  simpa using cover η ht'


private lemma split_norm {E : Type} [TopologicalSpace E] [ContinuousENorm E]
    (f : ℝ × Euclidean n → E) :
    eLpNorm (fun x => f (vertical x, tangential x)) p (spatial (weight γ) p) =
    eLpNorm f p ((spatial (linePower γ) p).prod volume) := by
  rw [← split_map, splitPoint.measurableEmbedding.eLpNorm_map_measure]
  simp only [Function.comp_def, split_eq]

theorem besov : besovType := by
  intro n a γ p q h η
  refine ⟨finite_eta h.2.2.2.1 h.2.2.1 η, ?_⟩
  intro s v hv
  have hp := (zero_lt_one.trans_le h.2.2.2.1).ne'
  unfold bSize inputSize
  rw [← eLpNorm_const_mul_ennreal (measurable_of_countable _).aestronglyMeasurable]
  congr 1
  funext j
  let f := fun z : ℝ × Euclidean n => η (dil a j * z.1) * v j z.2
  have hm : AEStronglyMeasurable f ((spatial (linePower γ) p).prod volume) :=
    (η.continuous.comp (show Continuous (fun z : ℝ × Euclidean n => dil a j * z.1)
      by fun_prop)).aestronglyMeasurable.mul (hv j).comp_snd
  change factor s j * eLpNorm (fun x => f (vertical x, tangential x)) p _ = _
  rw [split_norm f, ← eLpNorm_enorm f hm, ← eLpNorm_enorm η η.continuous.aestronglyMeasurable]
  simp only [f, enorm_mul]
  exact block hp s j η.continuous.measurable.enorm (hv j)

/- For a fixed shell, distinct j give disjoint vertical supports because
   each dilation increases the absolute value by a factor of at least two. -/
private lemma separate (ha : Valid a) (m : ℤ) (t : ℝ) {i j : ℕ} (hij : i < j)
    (hi : (2:ℝ)^(-(m:ℝ)) * (dil a i * t) ∈ ann)
    (hj : (2:ℝ)^(-(m:ℝ)) * (dil a j * t) ∈ ann) : False := by
  have h : 2 * dil a i ≤ dil a j := by
    unfold dil
    rw [mul_comm, ← Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hij' : (i:ℝ) + 1 ≤ j := by exact_mod_cast hij
    nlinarith [ha (Fin.last n)]
  have h' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (abs_nonneg t))
    (show 0 ≤ (2:ℝ)^(-(m:ℝ)) by positivity)
  have he (k) : |(2:ℝ)^(-(m:ℝ)) * (dil a k * t)| =
      (2:ℝ)^(-(m:ℝ)) * (dil a k * |t|) := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (2:ℝ)^(-(m:ℝ))),
      abs_of_pos (by unfold dil; positivity : 0 < dil a k)]
  have h1 := hi.1
  have h2 := hj.2
  rw [he] at h1 h2
  linarith

private def term (a : Axis (n+1)) (s : ℝ) (v : ℕ → Euclidean n → ℂ)
    (f : ℝ → ℝ≥0∞) (j : ℕ) (z : ℝ × Euclidean n) :=
  factor s j * (f (dil a j * z.1) * ‖v j z.2‖ₑ)

private lemma term_meas {v : ℕ → Euclidean n → ℂ}
    (hv : ∀ j, AEStronglyMeasurable (v j) volume) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) {μ : Measure ℝ} (s : ℝ) (j : ℕ) :
    AEMeasurable (term a s v f j) (μ.prod volume) := by
  have hm : Measurable (fun z : ℝ × Euclidean n => f (dil a j * z.1)) := hf.comp (by fun_prop)
  exact (hm.aemeasurable.mul (hv j).comp_snd.enorm).const_mul _

private lemma part_norm (ha : Valid a) (hp : p ≠ 0) (ht : p ≠ ∞)
    (η : SchwartzMap ℝ ℂ) (m : ℤ) (s : ℝ) {v : ℕ → Euclidean n → ℂ}
    (hv : ∀ j, AEStronglyMeasurable (v j) volume) :
    eLpNorm (fun z => ∑' j, term a s v (part η m) j z) p
      ((spatial (linePower γ) p).prod volume) =
      eLpNorm (part η m) p (spatial (linePower γ) p) * inputSize (s - sigma a γ p) p p v := by
  have hs (z : ℝ × Euclidean n) (j) (hj : term a s v (part η m) j z ≠ 0) :
      (2:ℝ)^(-(m:ℝ)) * (dil a j * z.1) ∈ ann := by
    by_contra h
    simp [term, part, h] at hj
  rw [disjoint_norm hp ht (term_meas (a := a) (μ := spatial (linePower γ) p) hv (part_meas η m) s) (by
    intro z i j hi hj
    rcases lt_trichotomy i j with h|h|h
    · exact (separate ha m z.1 h (hs z i hi) (hs z j hj)).elim
    · exact h
    · exact (separate ha m z.1 h (hs z j hj) (hs z i hi)).elim)]
  unfold inputSize
  rw [← eLpNorm_const_mul_ennreal (measurable_of_countable _).aestronglyMeasurable]
  congr 1
  funext j
  have hm : Measurable (fun z : ℝ × Euclidean n => part η m (dil a j * z.1)) :=
    (part_meas η m).comp (by fun_prop)
  unfold term
  rw [eLpNorm_const_mul_ennreal (f := fun z : ℝ × Euclidean n =>
    part η m (dil a j * z.1) * ‖v j z.2‖ₑ)
    (hm.aemeasurable.mul (hv j).comp_snd.enorm).aestronglyMeasurable]
  exact block hp s j (part_meas η m) (hv j)

theorem triebel : triebelType := by
  intro n a γ p q h η
  obtain ⟨⟨_,ha,hγ,hp,hq⟩,ht⟩ := h
  have hp0 := (zero_lt_one.trans_le hp).ne'
  have hq0 := (zero_lt_one.trans_le hq).ne'
  refine ⟨_, parts_lt hp0 ht.ne hγ η, ?_⟩
  intro s v hv
  let f := fun t => ‖η t‖ₑ
  let μ := spatial (linePower γ) p
  let G := fun z => eLpNorm (fun j => term a s v f j z) q .count
  have hm : AEMeasurable G (μ.prod volume) :=
    seq_meas hq0 (term_meas hv η.continuous.measurable.enorm s)
  have he : fSize (weight γ) s p q (profile a η v) = eLpNorm G p (μ.prod volume) := by
    unfold μ
    rw [← split_norm G]
    simp only [fSize, G, term, profile, dil, f, enorm_mul]
  rw [he]
  let H := fun m z => ∑' j, term a s v (part η m) j z
  have hH (m) : AEMeasurable (H m) (μ.prod volume) :=
    AEMeasurable.tsum (term_meas hv (part_meas η m) s)
  refine le_trans (eLpNorm_mono_enorm_ae hm.aestronglyMeasurable ?_)
    ((mink hp ht.ne hH).trans_eq ?_)
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (nz γ p)] with z hz
    simp only [enorm_eq_self, H]
    rw [ENNReal.tsum_comm]
    refine (seq_le hq _).trans (ENNReal.tsum_le_tsum fun j => ?_)
    simp only [term, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    exact mul_le_mul_right (mul_le_mul_left (cover η
      (mul_ne_zero (by unfold dil; positivity : dil a j ≠ 0) hz)) _) _
  · unfold H μ
    simp_rw [part_norm ha hp0 ht.ne η _ s hv]
    rw [ENNReal.tsum_mul_right]
end JointAnalysis.AN11.VerticalProfiles
