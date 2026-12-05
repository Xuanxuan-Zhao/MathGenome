import MathGenome.Internal.HarmonicAnalysis01.AN06.Interpolation.Rearrangement
import MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.Comparison
import MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.HardyLittlewood
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Maximal.WeakLorentz
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.WeakLpBanach
import Batteries.Tactic.OpenPrivate

/-! The weak Lorentz maximal estimate used in the weak endpoint argument. -/

open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology
open ExpandedFA.Interpolation (highPart lowPart highPart_moment_eq
  highPart_aestronglyMeasurable highPart_add_lowPart lowPart_eLpNorm_top_le)

namespace AN06.Maximal

open AN06.Interpolation (weakSize distribution)
open ExpandedFA.PartIV (weakLpQ weakLpN lintegral_enorm_le_weakLpN
  weakLpN_le_conj_mul_weakLpQ)
open ExpandedFA.SingularIntegrals (centeredMaximal_add_le centeredMaximal_infinity_pointwise)

noncomputable section

universe u v
variable {X : Type u} [MeasurableSpace X] {F : Type v} [NormedAddCommGroup F]

abbrev extendedWeakSize : Specs.AN06.Maximal.ExtendedWeakSizeType :=
  Specs.AN06.Maximal.extendedWeakSizeValue

theorem extendedWeakSize_enorm (μ : Measure X) (q : ℝ) (h : X → F) :
    extendedWeakSize μ q (fun x => ‖h x‖ₑ) = weakSize μ q h := by
  apply iSup_congr fun t => iSup_congr fun ht => ?_
  change ENNReal.ofReal t * μ {x | ENNReal.ofReal t < ‖h x‖ₑ} ^ (1 / q) =
    ENNReal.ofReal t * μ {x | t < ‖h x‖} ^ (1 / q)
  simp only [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le]

private theorem distribution_le_weakSize (μ : Measure X) {q : ℝ} (hq : 0 < q)
    (h : X → F) {a : ℝ} (ha : 0 < a) :
    distribution μ h a ≤ (weakSize μ q h / ENNReal.ofReal a) ^ q := by
  have hterm : ENNReal.ofReal a * distribution μ h a ^ (1 / q) ≤ weakSize μ q h :=
    le_iSup_of_le a (le_iSup_of_le ha le_rfl)
  have hr : distribution μ h a ^ (1 / q) ≤ weakSize μ q h / ENNReal.ofReal a := by
    apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr ha).ne')
      (Or.inl ENNReal.ofReal_ne_top)).2
    simpa only [mul_comm] using hterm
  simpa only [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one] using
    ENNReal.rpow_le_rpow hr hq.le

/-- The finite-measure Lorentz bound applies to every restriction, with the
original weak size as an upper bound for the restricted weak size. -/
private theorem setLIntegral_le_weakSize (μ : Measure X) {q : ℝ} (hq : 1 < q)
    (h : X → F) (hm : AEStronglyMeasurable h μ) (s : Set X) (hs : μ s < ∞) :
    (∫⁻ x in s, ‖h x‖ₑ ∂μ) ≤
      (μ s) ^ (1 - 1 / q) * (ENNReal.ofReal (q / (q - 1)) * weakSize μ q h) := by
  let : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hs.ne
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hmono : weakLpQ (μ.restrict s) q h ≤ weakSize μ q h := by
    apply iSup_mono
    intro t
    apply iSup_mono
    intro ht
    exact mul_le_mul' le_rfl
      (ENNReal.rpow_le_rpow (Measure.restrict_apply_le _ _) (by positivity : 0 ≤ 1 / q))
  rw [← Measure.restrict_apply_univ]
  exact (lintegral_enorm_le_weakLpN (μ.restrict s) q h).trans
    (mul_le_mul' le_rfl ((weakLpN_le_conj_mul_weakLpQ (μ.restrict s) q hq h hm.restrict).trans
      (mul_le_mul' le_rfl hmono)))

theorem locallyIntegrable_of_weakSize_lt_top :
    Specs.AN06.Maximal.locallyIntegrableOfWeakSizeLtTopType.{v} := by
  intro d F _ q hq h hm hw
  rw [locallyIntegrable_iff]
  intro s hs
  refine ⟨hm.restrict, hasFiniteIntegral_iff_enorm.mpr ?_⟩
  have hvol := hs.measure_lt_top (μ := volume)
  have hpow : 0 ≤ 1 - 1 / q := by
    have := (div_lt_one (zero_lt_one.trans hq)).mpr hq
    linarith
  exact (setLIntegral_le_weakSize volume hq h hm s hvol).trans_lt
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hpow hvol.ne)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw))

/-- Integrate the high part on its finite-measure support. -/
private theorem highPart_lintegral_le (μ : Measure X) {q : ℝ} (hq : 1 < q)
    (h : X → F) (hm : AEStronglyMeasurable h μ) (hw : weakSize μ q h < ∞)
    {a : ℝ} (ha : 0 < a) :
    (∫⁻ x, ‖highPart a h x‖ₑ ∂μ) ≤
      ENNReal.ofReal (q / (q - 1)) * ((weakSize μ q h / ENNReal.ofReal a) ^ q *
        ENNReal.ofReal a) := by
  let W := weakSize μ q h
  let b := ENNReal.ofReal a
  let s : Set X := {x | a < ‖h x‖}
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hb0 : b ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have hbfin : b ≠ ∞ := ENNReal.ofReal_ne_top
  have hvol : μ s ≤ (W / b) ^ q := distribution_le_weakSize μ hq0 h ha
  have hr : W / b < ∞ := ENNReal.div_lt_top hw.ne hb0
  have hs : μ s < ∞ := hvol.trans_lt (ENNReal.rpow_lt_top_of_nonneg hq0.le hr.ne)
  have hpow : 0 ≤ 1 - 1 / q := by
    have := (div_lt_one hq0).mpr hq
    linarith
  have hprod : (W / b) * b = W := ENNReal.div_mul_cancel hb0 hbfin
  have hexp : q * (1 - 1 / q) = q - 1 := by field_simp
  have hpower : (W / b) ^ (q - 1) * (W / b) = (W / b) ^ q := by
    calc
      _ = (W / b) ^ (q - 1) * (W / b) ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
      _ = (W / b) ^ (q - 1 + 1) :=
        (ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hq.le) zero_le_one).symm
      _ = _ := by rw [sub_add_cancel]
  have hmoment : (∫⁻ x, ‖highPart a h x‖ₑ ∂μ) = ∫⁻ x in s, ‖h x‖ₑ ∂μ := by
    simpa only [ENNReal.rpow_one] using highPart_moment_eq hm a (r := 1) zero_lt_one
  calc
    _ = ∫⁻ x in s, ‖h x‖ₑ ∂μ := hmoment
    _ ≤ (μ s) ^ (1 - 1 / q) * (ENNReal.ofReal (q / (q - 1)) * W) :=
      setLIntegral_le_weakSize μ hq h hm s hs
    _ ≤ ((W / b) ^ q) ^ (1 - 1 / q) * (ENNReal.ofReal (q / (q - 1)) * W) :=
      mul_le_mul' (ENNReal.rpow_le_rpow hvol hpow) le_rfl
    _ = (W / b) ^ (q - 1) * (ENNReal.ofReal (q / (q - 1)) * ((W / b) * b)) := by
      rw [← ENNReal.rpow_mul, hexp, hprod]
    _ = ENNReal.ofReal (q / (q - 1)) * (((W / b) ^ (q - 1) * (W / b)) * b) := by
      ac_rfl
    _ = _ := by rw [hpower]

theorem ae_lt_top_of_extendedWeakSize_lt_top (μ : Measure X) {q : ℝ} (hq : 0 < q)
    (g : X → ℝ≥0∞) (hg : extendedWeakSize μ q g < ∞) :
    ∀ᵐ x ∂μ, g x < ∞ := by
  rw [ae_iff]
  let m := (μ {x | ¬ g x < ∞}) ^ (1 / q)
  have htest (a : ℝ) (ha : 0 < a) : ENNReal.ofReal a * m ≤ extendedWeakSize μ q g := by
    refine le_trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (measure_mono ?_) ?_))
      (le_iSup_of_le a (le_iSup_of_le ha le_rfl))
    · intro x hx
      change ENNReal.ofReal a < g x
      rw [show g x = ∞ from top_unique (le_of_not_gt hx)]
      exact ENNReal.ofReal_lt_top
    · positivity
  have hmfin : m < ∞ := (by simpa using htest 1 zero_lt_one :
    m ≤ extendedWeakSize μ q g).trans_lt hg
  by_contra hmass
  have hm : m ≠ 0 := fun hzero =>
    hmass ((ENNReal.rpow_eq_zero_iff_of_pos (one_div_pos.mpr hq)).1 hzero)
  have hdiv : extendedWeakSize μ q g / m = ∞ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    apply (ENNReal.le_div_iff_mul_le (Or.inl hm) (Or.inl hmfin.ne)).2
    obtain rfl | hr := eq_or_ne r 0
    · simp
    · simpa using htest (r : ℝ) (by exact_mod_cast pos_iff_ne_zero.mpr hr)
  exact (ENNReal.div_ne_top hg.ne hm) hdiv

/-- The real representative has the same weak size once the extended maximal
function is known to be finite almost everywhere. -/
theorem weakSize_toReal_eq_extendedWeakSize (μ : Measure X) (q : ℝ) {g : X → ℝ≥0∞}
    (hg : ∀ᵐ x ∂μ, g x < ∞) :
    weakSize μ q (fun x => (g x).toReal) = extendedWeakSize μ q g := by
  rw [← extendedWeakSize_enorm]
  apply iSup_congr fun t => iSup_congr fun ht => ?_
  congr 1
  congr 1
  apply measure_congr
  filter_upwards [hg] with x hx
  simp only [Real.enorm_toReal hx.ne]

theorem centeredBallMaximal_weak_lorentz :
    Specs.AN06.Maximal.centeredBallMaximalWeakLorentzType.{v} := by
  intro d hd q hq
  let K := (5 : ℝ≥0∞) ^ d * ENNReal.ofReal (q / (q - 1))
  let C : ℝ≥0∞ := 2 * K ^ (1 / q)
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hroot : 0 ≤ 1 / q := by positivity
  have hK : K < ∞ := ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num)) ENNReal.ofReal_lt_top
  have hC : C < ∞ := ENNReal.mul_lt_top (by norm_num)
    (ENNReal.rpow_lt_top_of_nonneg hroot hK.ne)
  refine ⟨C.toNNReal, ?_⟩
  intro F _ h hm hw
  let W := weakSize volume q h
  have hbound : extendedWeakSize volume q (centeredBallMaximal h) ≤ C * W := by
    refine iSup_le fun t => iSup_le fun ht => ?_
    let a := t / 2
    let b := ENNReal.ofReal a
    have ha : 0 < a := half_pos ht
    have hb0 : b ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
    have hbfin : b ≠ ∞ := ENNReal.ofReal_ne_top
    have htail := highPart_lintegral_le volume hq h hm hw ha
    have high : Integrable (highPart a h) volume :=
      ⟨highPart_aestronglyMeasurable hm a, hasFiniteIntegral_iff_enorm.mpr
        (htail.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top
            (ENNReal.rpow_lt_top_of_nonneg hq0.le (ENNReal.div_ne_top hw.ne hb0))
            hbfin.lt_top)))⟩
    have hlo := lowPart_eLpNorm_top_le hm ha.le
    have low : MemLp (lowPart a h) ∞ volume := hlo.trans_lt ENNReal.ofReal_lt_top
    have hsub : {x | ENNReal.ofReal t < centeredBallMaximal h x} ⊆
        {x | b < centeredBallMaximal (highPart a h) x} := by
      intro x hx
      change ENNReal.ofReal t < centeredBallMaximal h x at hx
      change b < centeredBallMaximal (highPart a h) x
      by_contra! hxhigh
      have hsum := centeredMaximal_add_le (highPart a h) (lowPart a h)
        high.aestronglyMeasurable low.aestronglyMeasurable x
      rw [highPart_add_lowPart] at hsum
      have hxlow : centeredBallMaximal (lowPart a h) x ≤ b :=
        (centeredMaximal_infinity_pointwise d (lowPart a h) low x).trans hlo
      have hbb : b + b = ENNReal.ofReal t := by
        rw [← ENNReal.ofReal_add ha.le ha.le, show a + a = t by dsimp [a]; ring]
      exact hx.not_ge (hsum.trans ((add_le_add hxhigh hxlow).trans_eq hbb))
    have hweak := centeredBallMaximal_weak_one d hd (highPart a h) high a ha
    rw [ofReal_integral_norm_eq_lintegral_enorm high] at hweak
    have hdist : volume {x | ENNReal.ofReal t < centeredBallMaximal h x} ≤ K * (W / b) ^ q := by
      calc
        _ ≤ (5 : ℝ≥0∞) ^ d * (∫⁻ x, ‖highPart a h x‖ₑ) / b :=
          (measure_mono hsub).trans hweak
        _ ≤ (5 : ℝ≥0∞) ^ d * (ENNReal.ofReal (q / (q - 1)) * ((W / b) ^ q * b)) / b :=
          ENNReal.div_le_div_right (mul_le_mul' le_rfl htail) _
        _ = _ := by
          rw [show (5 : ℝ≥0∞) ^ d * (ENNReal.ofReal (q / (q - 1)) * ((W / b) ^ q * b)) =
            (K * (W / b) ^ q) * b by dsimp [K]; ac_rfl, ENNReal.mul_div_cancel_right hb0 hbfin]
    have ht' : ENNReal.ofReal t = 2 * b := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      dsimp [a]
      ring
    calc
      _ ≤ ENNReal.ofReal t * (K * (W / b) ^ q) ^ (1 / q) :=
        mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hdist hroot)
      _ = (2 * K ^ (1 / q)) * ((W / b) * b) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hroot, ← ENNReal.rpow_mul,
          mul_one_div_cancel hq0.ne', ENNReal.rpow_one, ht']
        ac_rfl
      _ = C * W := by rw [ENNReal.div_mul_cancel hb0 hbfin]
  refine ⟨?_, ae_lt_top_of_extendedWeakSize_lt_top volume hq0 _ ?_⟩
  · rw [ENNReal.coe_toNNReal hC.ne]
    exact hbound
  · exact hbound.trans_lt (ENNReal.mul_lt_top hC hw)

/-- A pointwise comparison of nonnegative functions transfers to their weak sizes. -/
theorem extendedWeakSize_le_mul_of_le_mul (μ : Measure X) {q : ℝ} (hq : 0 < q)
    {g f : X → ℝ≥0∞} {B : ℝ≥0∞} (hB : 0 < B) (hBfin : B < ∞)
    (hgf : ∀ x, g x ≤ B * f x) :
    extendedWeakSize μ q g ≤ B * extendedWeakSize μ q f := by
  refine iSup_le fun t => iSup_le fun ht => ?_
  let s := t / B.toReal
  have hBreal : 0 < B.toReal := ENNReal.toReal_pos hB.ne' hBfin.ne
  have hs : 0 < s := div_pos ht hBreal
  have ht' : ENNReal.ofReal t = B * ENNReal.ofReal s := by
    rw [ENNReal.ofReal_div_of_pos hBreal, ENNReal.ofReal_toReal hBfin.ne,
      mul_comm, ENNReal.div_mul_cancel hB.ne' hBfin.ne]
  have hsub : {x | ENNReal.ofReal t < g x} ⊆ {x | ENNReal.ofReal s < f x} := by
    intro x hx
    change ENNReal.ofReal s < f x
    apply (ENNReal.mul_lt_mul_iff_right hB.ne' hBfin.ne).1
    rw [← ht']
    exact hx.trans_le (hgf x)
  have hterm : ENNReal.ofReal s * μ {x | ENNReal.ofReal s < f x} ^ (1 / q) ≤
      extendedWeakSize μ q f := le_iSup_of_le s (le_iSup_of_le hs le_rfl)
  calc
    _ ≤ ENNReal.ofReal t * μ {x | ENNReal.ofReal s < f x} ^ (1 / q) :=
      mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (measure_mono hsub) (by positivity))
    _ = B * (ENNReal.ofReal s * μ {x | ENNReal.ofReal s < f x} ^ (1 / q)) := by
      rw [ht', mul_assoc]
    _ ≤ _ := mul_le_mul' le_rfl hterm

open AN06.Geometry (Cube cubeSet absAverage cubeMaximal)
open private volume_cube cube_volume_pos cube_volume_lt_top from MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.Comparison

/-- The strict superlevel sets of the uncentered cube maximal function are open.
A cube witnessing a strict inequality can be enlarged slightly, so the point
belongs to its interior while the average is still above the threshold. -/
theorem cubeMaximal_measurable {d : ℕ} (f : Fourier.Euclidean d → ℂ) :
    Measurable (cubeMaximal f) := by
  apply LowerSemicontinuous.measurable
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro t
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change t < cubeMaximal f x at hx
  simp only [cubeMaximal, lt_iSup_iff] at hx
  obtain ⟨Q, hxQ, hQ⟩ := hx
  let I := ∫⁻ y in cubeSet Q, ‖f y‖ₑ
  have hQ' : t * volume (cubeSet Q) < I :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl (cube_volume_pos Q).ne')
      (Or.inl (cube_volume_lt_top Q).ne)).1 hQ
  rw [volume_cube] at hQ'
  have hcont : Continuous (fun l : ℝ => t * ENNReal.ofReal l ^ d) :=
    (ENNReal.continuous_const_mul (ne_top_of_lt hQ)).comp
      ((ENNReal.continuous_pow d).comp ENNReal.continuous_ofReal)
  have hnear : ∀ᶠ l in 𝓝[>] (Q.2 : ℝ), t * ENNReal.ofReal l ^ d < I :=
    (hcont.continuousAt.eventually_lt continuousAt_const hQ').filter_mono nhdsWithin_le_nhds
  have hright : ∀ᶠ l in 𝓝[>] (Q.2 : ℝ), (Q.2 : ℝ) < l := self_mem_nhdsWithin
  obtain ⟨l, hl, hI⟩ := (hright.and hnear).exists
  let R : Cube d := (Q.1, ⟨l, Q.2.property.trans hl⟩)
  have hQR : cubeSet Q ⊆ cubeSet R := fun y hy i =>
    (hy i).trans (by change (Q.2 : ℝ) / 2 ≤ l / 2; linarith)
  have hR : t < absAverage f R := by
    apply (ENNReal.lt_div_iff_mul_lt (Or.inl (cube_volume_pos R).ne')
      (Or.inl (cube_volume_lt_top R).ne)).2
    rw [volume_cube]
    exact hI.trans_le (lintegral_mono_set hQR)
  let U := ⋂ i : Fin d, {y : Fourier.Euclidean d | |y i - Q.1 i| < l / 2}
  have hU : IsOpen U := isOpen_iInter_of_finite fun i =>
    isOpen_lt (((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).sub continuous_const).abs) continuous_const
  have hxU : x ∈ U := mem_iInter.mpr fun i =>
    (hxQ i).trans_lt (by linarith)
  refine mem_of_superset (hU.mem_nhds hxU) ?_
  intro y hy
  have hyR : y ∈ cubeSet R := fun i => (show |y i - Q.1 i| < l / 2 from mem_iInter.mp hy i).le
  exact hR.trans_le (le_iSup_of_le R (le_iSup_of_le hyR le_rfl))

theorem cubeMaximal_weak_lorentz : Specs.AN06.Maximal.cubeMaximalWeakLorentzType := by
  intro d hd q hq
  obtain ⟨C, hC⟩ := centeredBallMaximal_weak_lorentz.{0} d hd q hq
  obtain ⟨_, B, _, _, hB, hBfin, hcomp⟩ := centeredBall_cube_maximal_comparison hd
  refine ⟨B.toNNReal * C, fun h hm hw => ?_⟩
  have hbound := (extendedWeakSize_le_mul_of_le_mul volume (zero_lt_one.trans hq)
    hB hBfin (fun x => (hcomp h x).2)).trans (mul_le_mul' le_rfl (hC h hm hw).1)
  rw [← mul_assoc, ← ENNReal.coe_toNNReal hBfin.ne, ← ENNReal.coe_mul] at hbound
  exact ⟨hbound, cubeMaximal_measurable h, ae_lt_top_of_extendedWeakSize_lt_top volume
    (zero_lt_one.trans hq) _ (hbound.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hw))⟩

end

end AN06.Maximal
