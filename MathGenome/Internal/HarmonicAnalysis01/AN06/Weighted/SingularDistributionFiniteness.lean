import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Weighted.SingularDistributionFiniteness
import MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.OpenProperty
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Pointwise

namespace AN06.Weighted

open AN06.Geometry Specs.AN06.Geometry Specs.AN06.SingularIntegrals

noncomputable section

variable {d : ℕ}

open private volume_dyadicAncestor from MathGenome.Internal.HarmonicAnalysis01.AN06.Geometry.DyadicStopping

private theorem tendsto_average_ancestor {g : Point d → ℝ} {s : ℝ}
    (hd : 0 < d) (hs : 1 < s) (hg : MemLp g (ENNReal.ofReal s) volume)
    (hloc : LocallyIntegrable g volume) (hgn : ∀ x, 0 ≤ g x)
    (G : DyadicGridData d) (hG : IsDyadicGridValue G) (q : G.Index) :
    Tendsto (fun n : ℕ => dyadicAverageValue g (G.cube (dyadicAncestorValue G q n)))
      atTop (𝓝 0) := by
  let v (n : ℕ) : ℝ≥0∞ := volume (dyadicBox (G.cube (dyadicAncestor G q n)))
  let c : ℝ≥0∞ := eLpNorm g (ENNReal.ofReal s) volume
  have hvpos (n : ℕ) : v n ≠ 0 := by
    dsimp [v]
    rw [volume_dyadicBox]
    exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr (G.cube (dyadicAncestor G q n)).2.property).ne'
  have hvtop (n : ℕ) : v n ≠ ⊤ := by
    dsimp [v]
    rw [volume_dyadicBox]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hvlim : Tendsto v atTop (𝓝 ⊤) := by
    have htwo : 1 < (2 : ℝ≥0∞) ^ d := one_lt_pow₀ (by norm_num) hd.ne'
    have hpow := ENNReal.tendsto_pow_atTop_nhds_top_iff.mpr htwo
    have hbase : v 0 = volume (dyadicBox (G.cube q)) := rfl
    have hv : v = fun n => ((2 : ℝ≥0∞) ^ d) ^ n * v 0 := by
      funext n
      rw [hbase]
      exact volume_dyadicAncestor G hG q n
    rw [hv]
    simpa only [ENNReal.top_mul (hvpos 0)] using
      ENNReal.Tendsto.mul_const (b := v 0) hpow (Or.inl ENNReal.top_ne_zero)
  have hsinv : 0 < 1 / s := by positivity
  have hlim : Tendsto (fun n => c / (v n) ^ (1 / s)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n => (v n) ^ (1 / s)) atTop (𝓝 ⊤) := by
      simpa only [Function.comp_def, ENNReal.top_rpow_of_pos hsinv] using
        ((ENNReal.continuous_rpow_const (y := 1 / s)).tendsto (⊤ : ℝ≥0∞)).comp hvlim
    simpa only [ENNReal.div_top] using
      ENNReal.Tendsto.const_div (a := c) hpow (Or.inr hg.eLpNorm_ne_top)
  have havg : Tendsto
      (fun n : ℕ => dyadicAbsAverage g (G.cube (dyadicAncestor G q n))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le) ?_
    intro n
    let Q := G.cube (dyadicAncestor G q n)
    let μ := (volume : Measure (Point d)).restrict (dyadicBox Q)
    have hnorm := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ)
      (p := 1) (q := ENNReal.ofReal s)
      (by simpa using ENNReal.ofReal_le_ofReal hs.le)
      (hg.aestronglyMeasurable.restrict (s := dyadicBox Q))
    have hle : eLpNorm g 1 μ ≤ c * (v n) ^ (1 - 1 / s) := by
      rw [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one,
        ENNReal.toReal_ofReal (zero_le_one.trans hs.le)] at hnorm
      exact hnorm.trans (mul_le_mul_of_nonneg_right (eLpNorm_mono_measure _ Measure.restrict_le_self) (by positivity))
    calc
      dyadicAbsAverage g Q = eLpNorm g 1 μ / v n := by
        rw [eLpNorm_one_eq_lintegral_enorm hg.aestronglyMeasurable.restrict]
        rfl
      _ ≤ (c * (v n) ^ (1 - 1 / s)) / v n := ENNReal.div_le_div_right hle _
      _ = c / (v n) ^ (1 / s) := by
        rw [div_eq_mul_inv, mul_assoc, ← ENNReal.rpow_neg_one,
          ← ENNReal.rpow_add _ _ (hvpos n) (hvtop n), show (1 - 1 / s) + -1 = -(1 / s) by ring,
          ENNReal.rpow_neg]
        exact (div_eq_mul_inv c _).symm
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp havg
  have hn (Q : CubeValue d) : 0 ≤ dyadicAverage g Q :=
    mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg hgn)
  simpa only [Function.comp_def, ENNReal.toReal_zero,
    dyadicAbsAverage_of_nonneg g hloc (Eventually.of_forall hgn),
    ENNReal.toReal_ofReal (hn _)] using ht

private theorem kernel_power_tail {T : Operator d} {K : Kernel d} {α : ℝ} {A : ℝ≥0}
    (hK : StandardKernel T K α A) {f : Point d → ℂ}
    (hf : Integrable f volume) (hc : HasCompactSupport f) (h2 : MemLp f 2 volume)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (R C : ℝ), 1 ≤ R ∧ 0 < C ∧
      ∀ᵐ x ∂volume, R ≤ ‖x‖ → ‖T (h2.toLp f) x‖ ^ δ ≤ C * ‖x‖ ^ (-(d : ℝ) * δ) := by
  obtain ⟨r, hr, hsupport⟩ := hc.isBounded.exists_pos_norm_lt
  have hoff := hK.offSupport f h2 (tsupport f) hc
    (Eventually.of_forall fun y hy => image_eq_zero_of_notMem_tsupport hy)
  let B : ℝ := (A : ℝ) * (2 : ℝ) ^ d
  let b : ℝ := B * ∫ y, ‖f y‖
  have hB : 0 ≤ B := by positivity
  have hb : 0 ≤ b := mul_nonneg hB (integral_nonneg fun _ => norm_nonneg _)
  refine ⟨2 * max 1 r, max 1 (b ^ δ), by linarith [le_max_left 1 r],
    zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hoff] with x hx hfar
  have hxn : 0 < ‖x‖ := by linarith [le_max_left 1 r]
  have hxs : x ∉ tsupport f := fun hm => by
    linarith [hsupport x hm, le_max_right 1 r]
  rw [hx hxs]
  have hmaj : Integrable (fun y => (B * ‖x‖ ^ (-(d : ℝ))) * ‖f y‖) volume :=
    hf.norm.const_mul _
  have hnorm : ‖∫ y, K x y * f y‖ ≤ b * ‖x‖ ^ (-(d : ℝ)) := by
    calc
      _ ≤ ∫ y, (B * ‖x‖ ^ (-(d : ℝ))) * ‖f y‖ := by
        apply norm_integral_le_of_norm_le hmaj
        refine Eventually.of_forall fun y => ?_
        by_cases hy : y ∈ tsupport f
        · have hxy : ‖x‖ / 2 ≤ ‖x - y‖ := by
            have htriangle : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
              simpa using (norm_add_le (x - y) y)
            linarith [hsupport y hy, le_max_right 1 r]
          rw [norm_mul]
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          have hxy' : x ≠ y := by
            intro heq
            subst y
            simp only [sub_self, norm_zero] at hxy
            linarith
          calc
            ‖K x y‖ ≤ (A : ℝ) / ‖x - y‖ ^ d := hK.size x y hxy'
            _ ≤ (A : ℝ) / (‖x‖ / 2) ^ d := by gcongr
            _ = B * ‖x‖ ^ (-(d : ℝ)) := by
              rw [Real.rpow_neg hxn.le, Real.rpow_natCast, div_pow]
              unfold B
              field_simp
        · simp [image_eq_zero_of_notMem_tsupport hy]
      _ = _ := by rw [integral_const_mul]; unfold b; ring
  calc
    _ ≤ (b * ‖x‖ ^ (-(d : ℝ))) ^ δ := Real.rpow_le_rpow (norm_nonneg _) hnorm hδ.le
    _ = b ^ δ * ‖x‖ ^ (-(d : ℝ) * δ) := by
      rw [Real.mul_rpow hb (Real.rpow_nonneg hxn.le _), ← Real.rpow_mul hxn.le]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hxn.le _)

private theorem ball_integral_bound {g : Point d → ℝ}
    (hd : 0 < d) {a R C : ℝ} (ha : a < d) (hR : 1 ≤ R) (hC : 0 < C)
    (hlocal : LocallyIntegrable g volume) (hg : ∀ x, 0 ≤ g x)
    (htail : ∀ᵐ x ∂volume, R ≤ ‖x‖ → g x ≤ C * ‖x‖ ^ (-a)) :
    ∃ B : ℝ, 0 < B ∧ ∀ r ≥ R, (∫ x in closedBall (0 : Point d) r, g x) ≤
      B * r ^ ((d : ℝ) - a) := by
  let F : Point d → ℝ := fun x => ‖x‖ ^ (-a)
  have hdim : 1 ≤ Module.finrank ℝ (Point d) := by
    simpa [finrank_euclideanSpace_fin] using (Nat.one_le_iff_ne_zero.mpr hd.ne')
  have hF : LocallyIntegrable F volume := by
    apply locallyIntegrable_of_norm_le_rpow (C := 1) hdim
    · simpa [finrank_euclideanSpace_fin] using ha
    · exact Eventually.of_forall fun x => by simp [F, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
    · exact (measurable_norm.pow_const _).aestronglyMeasurable
  have hscale (r : ℝ) (hr : 0 < r) :
      (∫ x in closedBall (0 : Point d) r, F x) =
        r ^ ((d : ℝ) - a) * ∫ x in closedBall (0 : Point d) 1, F x := by
    have h := Measure.setIntegral_comp_smul_of_pos volume F
      (closedBall (0 : Point d) 1) hr
    have heq : (fun x : Point d => F (r • x)) = fun x => r ^ (-a) * F x := by
      funext x
      simp only [F, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
        Real.mul_rpow hr.le (norm_nonneg x)]
    rw [heq, integral_const_mul, smul_unitClosedBall, Real.norm_eq_abs, abs_of_pos hr,
      finrank_euclideanSpace_fin, smul_eq_mul] at h
    rw [← mul_inv_cancel_left₀ (ne_of_gt (pow_pos hr d))
      (∫ x in closedBall (0 : Point d) r, F x), ← h, ← mul_assoc, ← Real.rpow_natCast,
      ← Real.rpow_add hr]
    congr 2
  let g₀ := (closedBall (0 : Point d) R).indicator g
  let m : ℝ := ∫ x, g₀ x
  let n : ℝ := ∫ x in closedBall (0 : Point d) 1, F x
  have hg₀ : Integrable g₀ volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (hlocal.integrableOn_isCompact (isCompact_closedBall _ _))
  have hm : 0 ≤ m := integral_nonneg (indicator_nonneg fun x _ => hg x)
  have hn : 0 ≤ n := integral_nonneg (fun x => Real.rpow_nonneg (norm_nonneg x) _)
  refine ⟨m + C * n + 1, by positivity, ?_⟩
  intro r hr
  have hr1 := hR.trans hr
  have hr0 := zero_lt_one.trans_le hr1
  have hrpow : 1 ≤ r ^ ((d : ℝ) - a) := Real.one_le_rpow hr1 (sub_nonneg.mpr ha.le)
  calc
    _ ≤ ∫ x in closedBall (0 : Point d) r, (g₀ x + C * F x) := by
      apply integral_mono_ae (hlocal.integrableOn_isCompact (isCompact_closedBall _ _))
        (hg₀.restrict.add ((hF.integrableOn_isCompact (isCompact_closedBall _ _)).const_mul C))
      apply ae_restrict_of_ae
      filter_upwards [htail] with x hx
      change g x ≤ g₀ x + C * F x
      by_cases h : x ∈ closedBall (0 : Point d) R
      · rw [show g₀ x = g x from indicator_of_mem h _]
        exact le_add_of_nonneg_right (mul_nonneg hC.le (Real.rpow_nonneg (norm_nonneg x) _))
      · rw [show g₀ x = 0 from indicator_of_notMem h _, zero_add]
        exact hx (le_of_not_ge (fun hx' => h (mem_closedBall_zero_iff.mpr hx')))
    _ = (∫ x in closedBall (0 : Point d) r, g₀ x) + C * (r ^ ((d : ℝ) - a) * n) := by
      rw [integral_add hg₀.restrict ((hF.integrableOn_isCompact (isCompact_closedBall _ _)).const_mul C),
        integral_const_mul, hscale r hr0]
    _ ≤ m + C * (r ^ ((d : ℝ) - a) * n) := by
      gcongr
      exact setIntegral_le_integral hg₀ (Eventually.of_forall (indicator_nonneg fun x _ => hg x))
    _ ≤ _ := by
      have := mul_le_mul_of_nonneg_left hrpow hm
      nlinarith [show 0 ≤ r ^ ((d : ℝ) - a) from Real.rpow_nonneg hr0.le _]

private theorem norm_sub_le_of_mem_dyadicBox (Q : CubeValue d) {x y : Point d}
    (hx : x ∈ dyadicBox Q) (hy : y ∈ dyadicBox Q) :
    ‖x - y‖ ≤ Real.sqrt d * (Q.2 : ℝ) := by
  have hs := Q.2.property
  rw [EuclideanSpace.norm_eq]
  rw [show Real.sqrt (∑ i, ‖(x - y) i‖ ^ 2) ≤ Real.sqrt d * (Q.2 : ℝ) ↔
      ∑ i, ‖(x - y) i‖ ^ 2 ≤ (Real.sqrt d * (Q.2 : ℝ)) ^ 2 from
        Real.sqrt_le_left (by positivity)]
  have hcoord (i : Fin d) : ‖(x - y) i‖ ≤ (Q.2 : ℝ) := by
    have hxi := (mem_dyadicBox Q x).mp hx i
    have hyi := (mem_dyadicBox Q y).mp hy i
    change |x i - y i| ≤ _
    exact abs_le.mpr ⟨by linarith [hxi.1, hyi.2], by linarith [hyi.1, hxi.2]⟩
  calc
    _ ≤ ∑ _ : Fin d, (Q.2 : ℝ) ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
    _ = _ := by simp [mul_pow, Real.sq_sqrt]

private theorem dyadic_maximal_decay {g : Point d → ℝ} (hd : 0 < d)
    {a R C B : ℝ} (ha : 0 < a) (hR : 1 ≤ R) (hC : 0 < C) (hB : 0 < B)
    (hlocal : LocallyIntegrable g volume) (hg : ∀ x, 0 ≤ g x)
    (htail : ∀ᵐ y ∂volume, R ≤ ‖y‖ → g y ≤ C * ‖y‖ ^ (-a))
    (hball : ∀ r ≥ R, (∫ y in closedBall (0 : Point d) r, g y) ≤ B * r ^ ((d : ℝ) - a))
    (G : DyadicGridData d) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : Point d, 2 * R ≤ ‖x‖ →
      dyadicMaximal G g x ≤ ENNReal.ofReal (M * ‖x‖ ^ (-a)) := by
  let k : ℝ := Real.sqrt d
  have hk : 0 < k := Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hd)
  let C₁ : ℝ := C * 2 ^ a
  let C₂ : ℝ := B * (3 * k) ^ ((d : ℝ) - a) * (2 * k) ^ a
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 < C₂ := by dsimp [C₂]; positivity
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun x hx => ?_⟩
  have hx₀ : 0 < ‖x‖ := by linarith
  change (⨆ q : G.Index, ⨆ (_ : x ∈ dyadicBox (G.cube q)), dyadicAbsAverage g (G.cube q)) ≤ _
  refine iSup_le fun q => iSup_le fun hqx => ?_
  let Q := G.cube q
  let s : ℝ := Q.2
  have hs : 0 < s := Q.2.property
  have hv : (volume (dyadicBox Q)).toReal = s ^ d := by
    rw [volume_dyadicBox, ENNReal.toReal_pow, ENNReal.toReal_ofReal hs.le]
  have hsub : dyadicBox Q ⊆ cubeSet Q := by
    intro y hy i
    have h := (mem_dyadicBox Q y).mp hy i
    simp only [cubeLower, cubeLowerValue, PiLp.toLp_apply] at h
    exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
  have hint : IntegrableOn g (dyadicBox Q) volume :=
    (hlocal.integrableOn_isCompact (isCompact_cubeSet Q)).mono_set hsub
  change dyadicAbsAverage g Q ≤ _
  rw [dyadicAbsAverage_of_nonneg g hlocal (Eventually.of_forall hg)]
  apply ENNReal.ofReal_le_ofReal
  change (volume (dyadicBox Q)).toReal⁻¹ * (∫ y in dyadicBox Q, g y) ≤ _
  rw [hv, ← div_eq_inv_mul]
  have hdist : ∀ y ∈ dyadicBox Q, ‖x - y‖ ≤ k * s := fun y hy =>
    norm_sub_le_of_mem_dyadicBox Q hqx hy
  by_cases hsmall : k * s ≤ ‖x‖ / 2
  · have hpoint : ∀ᵐ y ∂volume.restrict (dyadicBox Q), g y ≤ C₁ * ‖x‖ ^ (-a) := by
      filter_upwards [ae_restrict_mem (measurableSet_dyadicBox Q), ae_restrict_of_ae htail] with y hy ht
      have hxy : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa using norm_add_le (x - y) y
      have hyv : ‖x‖ / 2 ≤ ‖y‖ := by linarith [hdist y hy]
      calc
        g y ≤ C * ‖y‖ ^ (-a) := ht (by linarith)
        _ ≤ C * (‖x‖ / 2) ^ (-a) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hyv (by linarith)) hC.le
        _ = C₁ * ‖x‖ ^ (-a) := by
          rw [Real.div_rpow (norm_nonneg _) (by norm_num : 0 ≤ (2 : ℝ)),
            Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), div_inv_eq_mul]
          unfold C₁
          ring
    have : IsFiniteMeasure (volume.restrict (dyadicBox Q)) :=
      ⟨by rw [Measure.restrict_apply_univ, volume_dyadicBox]; exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top⟩
    have hle := integral_mono_ae hint (integrable_const (C₁ * ‖x‖ ^ (-a))) hpoint
    rw [integral_const, measureReal_def, Measure.restrict_apply_univ, hv, smul_eq_mul] at hle
    apply (div_le_iff₀ (pow_pos hs _)).mpr
    calc
      _ ≤ s ^ d * (C₁ * ‖x‖ ^ (-a)) := hle
      _ ≤ _ := by
        rw [mul_comm (s ^ d)]
        gcongr
        linarith
  · have hlarge : ‖x‖ / (2 * k) ≤ s := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hR' : R ≤ 3 * k * s := by linarith
    have hsubset : dyadicBox Q ⊆ closedBall (0 : Point d) (3 * k * s) := by
      intro y hy
      have hxy : ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by
        simpa [norm_sub_rev] using (norm_add_le (y - x) x)
      exact mem_closedBall_zero_iff.mpr (by linarith [hdist y hy])
    have hle : (∫ y in dyadicBox Q, g y) ≤ B * (3 * k * s) ^ ((d : ℝ) - a) :=
      (setIntegral_mono_set (hlocal.integrableOn_isCompact (isCompact_closedBall _ _))
        (Eventually.of_forall hg) hsubset.eventuallyLE).trans (hball _ hR')
    calc
      _ ≤ (B * (3 * k * s) ^ ((d : ℝ) - a)) / s ^ d :=
        div_le_div_of_nonneg_right hle (by positivity)
      _ = B * (3 * k) ^ ((d : ℝ) - a) * s ^ (-a) := by
        rw [Real.mul_rpow (by positivity : 0 ≤ 3 * k) hs.le, ← mul_assoc, mul_div_assoc,
          ← Real.rpow_natCast, ← Real.rpow_sub hs]
        congr 2
        ring
      _ ≤ B * (3 * k) ^ ((d : ℝ) - a) * (‖x‖ / (2 * k)) ^ (-a) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity) hlarge (by linarith)) (by positivity)
      _ = C₂ * ‖x‖ ^ (-a) := by
        rw [Real.div_rpow (norm_nonneg _) (by positivity : 0 ≤ 2 * k),
          Real.rpow_neg (by positivity : 0 ≤ 2 * k), div_inv_eq_mul]
        unfold C₂
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁.le)
        (Real.rpow_nonneg (norm_nonneg _) _)

theorem singularPowerEstimates : Specs.AN06.Weighted.SingularPowerEstimates := by
  intro d hd T K α A hK G hG f hf hc δ hδ hδ₁
  let h2 : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hc
  let g : Point d → ℝ := fun x => ‖T (h2.toLp f) x‖ ^ δ
  have hg : ∀ x, 0 ≤ g x := fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hq : 1 < 2 / δ := (lt_div_iff₀ hδ).mpr (by linarith)
  have hLp : MemLp g (ENNReal.ofReal (2 / δ)) volume := by
    have h := (Lp.memLp (T (h2.toLp f))).norm_rpow_div (ENNReal.ofReal δ)
    simpa only [ENNReal.toReal_ofReal hδ.le, ENNReal.ofReal_div_of_pos hδ,
      ENNReal.ofReal_ofNat] using h
  have hloc : LocallyIntegrable g volume :=
    hLp.locallyIntegrable (by simpa using ENNReal.ofReal_le_ofReal hq.le)
  refine ⟨hLp, hloc, tendsto_average_ancestor hd hq hLp hloc hg G hG, ?_⟩
  have hf₁ : Integrable f volume := memLp_one_iff_integrable.mp
    (hf.continuous.memLp_of_hasCompactSupport hc)
  obtain ⟨R, C, hR, hC, htail⟩ := kernel_power_tail hK hf₁ hc h2 hδ
  let a : ℝ := (d : ℝ) * δ
  have hd₀ : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have ha : 0 < a := mul_pos hd₀ hδ
  have had : a < d := by dsimp [a]; nlinarith
  have htail' : ∀ᵐ x ∂volume, R ≤ ‖x‖ → g x ≤ C * ‖x‖ ^ (-a) := by
    simpa only [g, a, neg_mul] using htail
  obtain ⟨B, hB, hball⟩ := ball_integral_bound hd had hR hC hloc hg htail'
  obtain ⟨M, hM, hmax⟩ := dyadic_maximal_decay hd ha hR hC hB hloc hg htail' hball G
  have hC' : C ≤ C + B + M := by linarith
  have hB' : B ≤ C + B + M := by linarith
  have hM' : M ≤ C + B + M := by linarith
  refine ⟨2 * R, C + B + M, by linarith, by positivity, ?_, ?_, ?_⟩
  · filter_upwards [htail] with x hx hfar
    exact (hx (by linarith)).trans (mul_le_mul_of_nonneg_right hC' (Real.rpow_nonneg (norm_nonneg _) _))
  · intro r hr
    have hb := hball r (by linarith)
    rw [show (d : ℝ) - a = (d : ℝ) * (1 - δ) by dsimp [a]; ring] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right hB' (Real.rpow_nonneg (by linarith) _))
  · intro x hx
    exact (hmax x hx).trans (ENNReal.ofReal_le_ofReal (by
      rw [show -a = -(d : ℝ) * δ by dsimp [a]; ring]
      exact mul_le_mul_of_nonneg_right hM' (Real.rpow_nonneg (norm_nonneg _) _)))

open private weight_cube_ne_top from MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.SubsetsDoublingDuality

/-- The doubling estimate on concentric cubes also bounds the growth of balls. -/
private theorem weighted_ball_growth {q : ℝ} {w : Point d → ℝ} (hw : IsAp q w) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ≥ (1 : ℝ), weightMeasure w (closedBall 0 r) ≤
      ENNReal.ofReal (C * r ^ ((d : ℝ) * q)) := by
  let Q : Cube d := (0, ⟨2, by norm_num⟩)
  let B := apCharacteristic q w * weightMeasure w (cubeSet Q)
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top hw.2.2.ne (weight_cube_ne_top hw.2.1 Q)
  refine ⟨max 1 B.toReal, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro r hr
  have hr₀ := zero_lt_one.trans_le hr
  have hsub : closedBall (0 : Point d) r ⊆ cubeSet (cubeDilate r hr₀ Q) := by
    intro x hx i
    have hx' := mem_closedBall_zero_iff.mp hx
    change |x i - (0 : Point d) i| ≤ r * 2 / 2
    simpa using (PiLp.norm_apply_le x i).trans hx'
  calc
    _ ≤ weightMeasure w (cubeSet (cubeDilate r hr₀ Q)) := measure_mono hsub
    _ ≤ apCharacteristic q w * (ENNReal.ofReal r) ^ ((d : ℝ) * q) *
        weightMeasure w (cubeSet Q) := hw.doubling Q hr
    _ = ENNReal.ofReal (B.toReal * r ^ ((d : ℝ) * q)) := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hB,
        ENNReal.ofReal_rpow_of_pos hr₀]
      unfold B
      ac_rfl
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (Real.rpow_nonneg hr₀.le _))

private theorem distribution_power_bound {M : Point d → ℝ≥0∞} {μ : Measure (Point d)}
    {R C a B b : ℝ} (hR : 1 ≤ R) (hC : 0 < C) (ha : 0 < a) (hB : 0 < B) (hb : 0 < b)
    (hmax : ∀ x : Point d, R ≤ ‖x‖ → M x ≤ ENNReal.ofReal (C * ‖x‖ ^ (-a)))
    (hball : ∀ r ≥ (1 : ℝ), μ (closedBall 0 r) ≤ ENNReal.ofReal (B * r ^ b)) :
    ∀ L > 0, ∃ H : ℝ, 0 < H ∧ ∀ t > 0, t ≤ L →
      μ {x | ENNReal.ofReal t < M x} ≤ ENNReal.ofReal (H * t ^ (-(b / a))) := by
  intro L hL
  let P : ℝ := R * L ^ a⁻¹ + C ^ a⁻¹
  have hP : 0 < P := by dsimp [P]; positivity
  refine ⟨B * P ^ b, by positivity, ?_⟩
  intro t ht htL
  let r : ℝ := R + (C / t) ^ a⁻¹
  have hr : 1 ≤ r := hR.trans (le_add_of_nonneg_right (by positivity))
  have hct : 0 < C / t := div_pos hC ht
  have hsub : {x | ENNReal.ofReal t < M x} ⊆ closedBall (0 : Point d) r := by
    intro x hx
    by_contra hx'
    have hxR : r < ‖x‖ := lt_of_not_ge fun h => hx' (mem_closedBall_zero_iff.mpr h)
    have hbase : (C / t) ^ a⁻¹ ≤ ‖x‖ := by
      apply le_trans _ hxR.le
      dsimp [r]
      linarith
    have hpower : ‖x‖ ^ (-a) ≤ (C / t)⁻¹ := by
      calc
        _ ≤ ((C / t) ^ a⁻¹) ^ (-a) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hct _) hbase (by linarith)
        _ = _ := by
          rw [Real.rpow_neg (Real.rpow_nonneg hct.le _), Real.rpow_inv_rpow hct.le ha.ne']
    have hM := hmax x (by dsimp [r] at hxR; linarith [Real.rpow_nonneg hct.le a⁻¹])
    have hbound : C * ‖x‖ ^ (-a) ≤ t := by
      calc
        _ ≤ C * (C / t)⁻¹ := mul_le_mul_of_nonneg_left hpower hC.le
        _ = t := by field_simp
    exact (not_lt_of_ge (hM.trans (ENNReal.ofReal_le_ofReal hbound))) hx
  have hrP : r ≤ P * t ^ (-a⁻¹) := by
    have hpow : t ^ a⁻¹ ≤ L ^ a⁻¹ := Real.rpow_le_rpow ht.le htL (by positivity)
    have htₐ : 0 < t ^ a⁻¹ := Real.rpow_pos_of_pos ht _
    unfold P r
    rw [Real.div_rpow hC.le ht.le, Real.rpow_neg ht.le, ← div_eq_mul_inv]
    apply (le_div_iff₀ htₐ).mpr
    have heq : C ^ a⁻¹ / t ^ a⁻¹ * t ^ a⁻¹ = C ^ a⁻¹ :=
      div_mul_cancel₀ _ htₐ.ne'
    rw [add_mul, heq]
    linarith only [mul_le_mul_of_nonneg_left hpow (zero_le_one.trans hR)]
  calc
    _ ≤ μ (closedBall 0 r) := measure_mono hsub
    _ ≤ ENNReal.ofReal (B * r ^ b) := hball r hr
    _ ≤ ENNReal.ofReal (B * (P * t ^ (-a⁻¹)) ^ b) := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hrP hb.le) hB.le)
    _ = _ := by
      rw [Real.mul_rpow hP.le (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le, mul_assoc]
      rw [show (-a⁻¹) * b = -(b / a) by rw [div_eq_mul_inv]; ring]

theorem singularWeightedDistributionFiniteness :
    Specs.AN06.Weighted.SingularWeightedDistributionFiniteness := by
  intro d hd T K α A hK G hG f hf hc δ hδ hδ₁ p w hp hw
  obtain ⟨q, hq, hqp, hwq⟩ := IsAp.open_property hp hw
  obtain ⟨B, hB, hball⟩ := weighted_ball_growth hwq
  obtain ⟨_, _, _, R, C, hR, hC, _, _, hmax⟩ :=
    singularPowerEstimates hd T K α A hK G hG f hf hc δ hδ hδ₁
  let h2 : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hc
  let g : Point d → ℝ := fun x => ‖T (h2.toLp f) x‖ ^ δ
  let D : ℝ → ℝ≥0∞ := fun t => weightMeasure w {x | ENNReal.ofReal t < dyadicMaximal G g x}
  have hd₀ : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hbound (L : ℝ) (hL : 0 < L) : ∃ H : ℝ, 0 < H ∧ ∀ t > 0, t ≤ L →
      D t ≤ ENNReal.ofReal (H * t ^ (-(q / δ))) := by
    have hmax' : ∀ x : Point d, R ≤ ‖x‖ →
        dyadicMaximal G g x ≤ ENNReal.ofReal (C * ‖x‖ ^ (-((d : ℝ) * δ))) := by
      simpa only [neg_mul] using hmax
    obtain ⟨H, hH, hh⟩ := distribution_power_bound hR hC (mul_pos hd₀ hδ) hB
      (mul_pos hd₀ (zero_lt_one.trans hq)) hmax' hball L hL
    refine ⟨H, hH, ?_⟩
    have hexp : (d : ℝ) * q / ((d : ℝ) * δ) = q / δ := by
      field_simp
    simpa only [hexp] using hh
  have hfin (t : ℝ) (ht : 0 < t) : D t < ⊤ := by
    obtain ⟨H, _, hh⟩ := hbound t ht
    exact (hh t ht le_rfl).trans_lt ENNReal.ofReal_lt_top
  refine ⟨hfin, ?_, ?_⟩
  · intro L hL
    obtain ⟨H, hH, hDL⟩ := hbound L hL
    let e : ℝ := (p - q) / δ - 1
    have he : -1 < e := by dsimp [e]; linarith [div_pos (sub_pos.mpr hqp) hδ]
    have hint : IntegrableOn (fun t : ℝ => H * t ^ e) (Ioo 0 L) volume :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff hL).mpr he).const_mul H
    have htop : (∫⁻ t in Ioo 0 L, ENNReal.ofReal (H * t ^ e)) < ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact mul_nonneg hH.le (Real.rpow_nonneg ht.1.le _))]
      exact ENNReal.ofReal_lt_top
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) htop
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht₀ : 0 < t := ht.1
    calc
      ENNReal.ofReal (t ^ (p / δ - 1)) * D t ≤
          ENNReal.ofReal (t ^ (p / δ - 1)) * ENNReal.ofReal (H * t ^ (-(q / δ))) :=
        mul_le_mul_of_nonneg_left (hDL t ht₀ ht.2.le) (by positivity)
      _ = ENNReal.ofReal (H * t ^ e) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht₀.le _)]
        congr 1
        rw [mul_left_comm, ← Real.rpow_add ht₀]
        congr 2
        dsimp [e]
        rw [sub_div]
        ring
  · obtain ⟨H, hH, hh⟩ := hbound 1 zero_lt_one
    exact ⟨q, 1, B, 1, H, hq, hqp, hwq, le_rfl, hB, zero_lt_one, hH, hball, hh⟩

end
end AN06.Weighted
