import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C06_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C06_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.LowFrequencyControl
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory JointExpansions.AN19 JointExpansions.AN19.SobolevCore
open scoped ENNReal ContDiff
namespace JointExpansions.AN16.C06_02
open FilteredExtension FiberPolar
open private Law frameLaw from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.FilteredExtension
open private area_pos area_fin from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.FiberPolar
open private weightedMem from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.LowFrequencyControl
set_option maxHeartbeats 800000
variable {n d k m : ℕ} {B : Type} [MeasurableSpace B]

private def F (s : ℝ) (f : SchwartzTests n) (x : E n) :=
  ‖sobolevWeight s (fourier f) x‖ ^ 2

private def G (k : ℕ) (s : ℝ) (f : SchwartzTests n) (x : E n) :=
  (‖x‖ ^ k)⁻¹ * F (s+k/2) f x

private lemma fc (f : SchwartzTests n) : Continuous (fourier f) := by
  rw [← TemperedTransform.forward_apply]
  exact (fourierSchwartz n f).continuous

private lemma rc (s : ℝ) : Continuous (fun x : E n => rho x ^ s) :=
  (show Continuous (@rho n) by unfold rho; fun_prop).rpow_const (fun x => Or.inl (by unfold rho; positivity))

private lemma cont (s : ℝ) (f : SchwartzTests n) : Continuous (F s f) := by
  exact (((rc s).smul (fc f)).norm.pow 2)

private lemma fi (s : ℝ) (f : SchwartzTests n) : Integrable (F s f) := by
  exact (memLp_two_iff_integrable_sq_norm (weightedMem s f).aestronglyMeasurable).mp (weightedMem s f)

private lemma ratio (k : ℕ) (s : ℝ) (f : SchwartzTests n) (x : E n) :
    G k s f x = (rho x / ‖x‖)^k * F s f x := by
  have hr : 0 < rho x := by unfold rho; positivity
  have he : (rho x ^ ((k : ℝ)/2))^2 = rho x ^ k := by
    rw [← Real.rpow_mul_natCast hr.le, Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num),
      Real.rpow_natCast]
  unfold G F sobolevWeight
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), Real.rpow_add hr, mul_pow, mul_pow, he, div_pow]
  ring

private def J (k n : ℕ) : E n → ℝ :=
  (Metric.ball 0 1).indicator (fun x => (‖x‖ ^ k)⁻¹)

private lemma ji (hk : k < n) : Integrable (J k n) := by
  apply (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := (k : ℝ)) ?_ ?_ ?_
    (Measurable.aestronglyMeasurable (by fun_prop))
  · rw [finrank_euclideanSpace_fin]; omega
  · rw [finrank_euclideanSpace_fin]; exact_mod_cast hk
  · filter_upwards [] with x
    rw [Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, one_mul,
      Real.norm_of_nonneg (by positivity)]

private lemma major (k : ℕ) (s M : ℝ) (f : SchwartzTests n)
    (h : ∀ x, ‖x‖ ≤ 1 → F (s+k/2) f x ≤ M) (x : E n) :
    G k s f x ≤ M * J k n x + 2^k * F s f x := by
  have hf : 0 ≤ F s f x := sq_nonneg _
  by_cases hx : ‖x‖ < 1
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [J, Set.indicator_of_mem (by simpa [Metric.mem_ball] using hx), mul_comm M]
    exact mul_le_mul_of_nonneg_left (h x hx.le) (by positivity)
  · rw [J, Set.indicator_of_notMem (by simpa [Metric.mem_ball] using hx), mul_zero,
      zero_add, ratio]
    have hx' := le_of_not_gt hx
    apply mul_le_mul_of_nonneg_right _ hf
    apply pow_le_pow_left₀ (by unfold rho; positivity)
    apply (div_le_iff₀ (by linarith : 0 < ‖x‖)).2
    unfold rho
    exact (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)

private lemma bound {u : E n → ℝ} (hu : Continuous u) :
    ∃ M : ℝ, 0 < M ∧ ∀ x, ‖x‖ ≤ 1 → u x ≤ M := by
  obtain ⟨M,hM⟩ := ((isCompact_closedBall (0 : E n) 1).image hu).bddAbove
  refine ⟨|M|+1, by positivity, fun x hx => ?_⟩
  have hm : u x ≤ M := hM ⟨x, by simpa [Metric.mem_closedBall] using hx, rfl⟩
  linarith [le_abs_self M]

private lemma gi (hk : k < n) (s : ℝ) (f : SchwartzTests n) : Integrable (G k s f) := by
  obtain ⟨M,_,h⟩ := bound (cont (s+k/2) f)
  apply Integrable.mono' (((ji hk).const_mul M).add ((fi s f).const_mul (2^k)))
  · exact ((show Measurable (fun x : E n => (‖x‖^k)⁻¹) by fun_prop).mul
      (cont (s+k/2) f).measurable).aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_of_nonneg (by unfold G F; positivity)]
  exact major k s M f h x

private lemma obj (s : ℝ) (f : SchwartzTests n) :
    sobolevFourierNorm s (fourier f)^2 = ((2*Real.pi)^n)⁻¹ * ∫ x, F s f x := by
  unfold sobolevFourierNorm euclideanVolume
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), Nat.cast_ofNat,
    div_mul_cancel₀ _ (by norm_num), Real.rpow_neg (by positivity), Real.rpow_natCast]
  congr 1
  rw [← toReal_eLpNorm, ← ENNReal.toReal_pow, FiberHilbert.square (weightedMem s f).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (f := F s f) (Filter.Eventually.of_forall fun x => sq_nonneg _)
      (fi s f).1]
  simp only [F, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private lemma energy {ν : Measure B} {P : B → E n} {a : ℝ≥0∞}
    (hp : Measurable P) (h : Law ν P k a) (hm : m+k=n) (hk : k < n)
    (ha : a ≠ ⊤) (s : ℝ) (f : SchwartzTests n) :
    let μ := ν.withDensity fun b => offsetDensity m (s+k/2) ‖P b‖
    MemLp (fourier f ∘ P) 2 μ ∧
    lpNorm (fourier f ∘ P) 2 μ ^ 2 = a.toReal * (2*Real.pi)^k * ((2*Real.pi)^n)⁻¹ *
      ∫ x, G k s f x := by
  intro μ
  let q := s+(k : ℝ)/2
  have mf := (fc f).measurable
  have md : Measurable (fun x : E n => offsetDensity m q ‖x‖) := by unfold offsetDensity; fun_prop
  have ms : AEStronglyMeasurable (fourier f ∘ P) μ := (mf.comp hp).aestronglyMeasurable
  have gn : 0 ≤ᵐ[volume] G k s f := Filter.Eventually.of_forall fun x => by
    change 0 ≤ G k s f x
    unfold G F
    positivity
  have eq : eLpNorm (fourier f ∘ P) 2 μ ^ 2 =
      a * (ENNReal.ofReal (((2*Real.pi)^m)⁻¹) * ENNReal.ofReal (∫ x, G k s f x)) := by
    rw [FiberHilbert.square ms]
    unfold μ
    erw [lintegral_withDensity_eq_lintegral_mul _ (md.comp hp) ((mf.comp hp).enorm.pow_const 2)]
    simp only [Pi.mul_apply, Function.comp_apply]
    rw [h (fun x => offsetDensity m q ‖x‖ * ‖fourier f x‖ₑ ^ 2)
        (md.mul (mf.enorm.pow_const 2)), ofReal_integral_eq_lintegral_ofReal (gi hk s f) gn,
      ← lintegral_const_mul _ (show Measurable (G k s f) by have hh := cont (s+k/2) f |>.measurable; unfold G; fun_prop).ennreal_ofReal]
    congr 1
    apply lintegral_congr_ae
    filter_upwards [] with x
    have hr : 0 < rho x := by unfold rho; positivity
    change _ * (ENNReal.ofReal (((2*Real.pi)^m)⁻¹ * rho x ^ (2*q)) * _) =
      _ * ENNReal.ofReal ((‖x‖^k)⁻¹ * ‖(rho x ^ q : ℝ) • fourier f x‖^2)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← ofReal_norm,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      show rho x ^ (2*q) = (rho x ^ q)^2 by
        rw [← Real.rpow_mul_natCast hr.le, Nat.cast_ofNat, mul_comm]]
    congr 1
    ring
  constructor
  · rw [FiberHilbert.finiteSq ms, eq]
    exact ENNReal.mul_lt_top ha.lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  rw [← toReal_eLpNorm, ← ENNReal.toReal_pow, eq, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (integral_nonneg_of_ae gn),
    show (2*Real.pi)^n = (2*Real.pi)^m * (2*Real.pi)^k by rw [← pow_add, hm]]
  field_simp

private lemma one_ratio (x : E n) (hx : x ≠ 0) : 1 ≤ rho x / ‖x‖ := by
  rw [one_le_div (norm_pos_iff.mpr hx)]
  exact Real.le_sqrt_of_sq_le (by linarith)

private lemma large [NeZero n] (hk : 1 ≤ k) (hn : k < n) (s L : ℝ) (hL : 0 < L) :
    ∃ f : SchwartzTests n, 0 < (∫ x, F s f x) ∧
      L * (∫ x, F s f x) ≤ ∫ x, G k s f x := by
  let b : ContDiffBump (0 : E n) := ⟨L⁻¹/2,L⁻¹,by positivity,by linarith [inv_pos.mpr hL]⟩
  let a : E n → ℂ := fun x => b x
  have ha : ContDiff ℝ ∞ a := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hc : HasCompactSupport a := b.hasCompactSupport.comp_left Complex.ofReal_zero
  let A := hc.toSchwartzMap ha
  let f := inverseFourierSchwartz n A
  have he : fourier f = a := by
    rw [show ⇑f = inverseFourier A from TemperedTransform.inverse_apply A,
      (FourierScale.schwartz A).2.2.2.1]
    rfl
  refine ⟨f, integral_pos_of_integrable_nonneg_nonzero (cont s f) (fi s f)
    (fun x => sq_nonneg _) (x := 0) ?_, ?_⟩
  · have hb : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    simp [F,sobolevWeight,he,a,hb,rho]
  rw [← integral_const_mul]
  apply integral_mono_ae ((fi s f).const_mul L) (gi hn s f)
  filter_upwards [show ∀ᵐ x : E n ∂volume, x ≠ 0 by simp [ae_iff]] with x hx
  rw [ratio]
  by_cases hb : L⁻¹ ≤ ‖x‖
  · have hz : b x = 0 := b.zero_of_le_dist (by rw [dist_zero_right]; exact hb)
    simp [F,sobolevWeight,he,a,hz]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply le_trans _ (le_self_pow₀ (one_ratio x hx) (by omega : k ≠ 0))
  rw [le_div_iff₀ (norm_pos_iff.mpr hx)]
  calc
    _ ≤ L * L⁻¹ := mul_le_mul_of_nonneg_left (le_of_not_ge hb) hL.le
    _ = 1 := mul_inv_cancel₀ hL.ne'
    _ ≤ rho x := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖x‖])

private lemma nonneg (s : ℝ) (f : SchwartzTests n) : 0 ≤ sobolevFourierNorm s (fourier f) :=
  mul_nonneg (by positivity) lpNorm_nonneg

private lemma estimates [NeZero n] {s c : ℝ} (hk : 1 ≤ k) (hn : k < n) (hc : 0 < c)
    (μ : Measure B) (S : SchwartzTests n → B → ℂ)
    (he : ∀ f, MemLp (S f) 2 μ ∧ lpNorm (S f) 2 μ ^ 2 =
      c * ((2*Real.pi)^n)⁻¹ * ∫ x, G k s f x) :
    Estimate s k c μ S := by
  refine ⟨he, fun f => ?_, fun K hK => ?_, ?_⟩
  · apply le_of_sq_le_sq _ lpNorm_nonneg
    rw [mul_pow, Real.sq_sqrt hc.le, obj, (he f).2, ← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply integral_mono_ae (fi s f) (gi hn s f)
    filter_upwards [show ∀ᵐ x : E n ∂volume, x ≠ 0 by simp [ae_iff]] with x hx
    rw [ratio]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (one_ratio x hx))
  · obtain ⟨C,hC,h⟩ := lowFrequencyControl s K hK
    obtain ⟨D,hD,hD'⟩ := bound (u := fun x : E n => rho x ^ (s+(k : ℝ)/2))
      (rc _)
    let A := c * ((2*Real.pi)^n)⁻¹ * (D*C)^2 * (∫ x, J k n x) + c*2^k
    refine ⟨Real.sqrt (|A|+1), by positivity, fun g hg hf => ?_⟩
    let f := compactTest hK g hg hf
    change lpNorm (S f) 2 μ ≤ Real.sqrt (|A|+1) * sobolevFourierNorm s (fourier f)
    let H := sobolevFourierNorm s (fourier f)
    have hH : 0 ≤ H := nonneg s f
    let M := (D*C*H)^2
    have hb : ∀ x, ‖x‖ ≤ 1 → F (s+k/2) f x ≤ M := by
      intro x hx
      have hr : 0 < rho x := by unfold rho; positivity
      unfold F sobolevWeight M
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc D]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul (hD' x hx)
        (h g hg hf x hx) (norm_nonneg _) hD.le) _
    have hi := integral_mono (gi hn s f)
      (((ji hn).const_mul M).add ((fi s f).const_mul (2^k)))
      (fun x => major k s M f hb x)
    simp only [Pi.add_apply] at hi
    rw [integral_add ((ji hn).const_mul M) ((fi s f).const_mul (2^k)),
      integral_const_mul, integral_const_mul] at hi
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hH)
    rw [(he f).2, mul_pow (Real.sqrt _) H, Real.sq_sqrt (by positivity)]
    apply le_trans (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ c * ((2*Real.pi)^n)⁻¹))
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (show A ≤ |A|+1 by linarith [le_abs_self A]) (sq_nonneg H))
    have ho : H^2 = _ := obj s f
    unfold M A
    rw [mul_pow (D*C), ho]
    exact le_of_eq (by ring)
  · rintro ⟨C,hC⟩
    let L := C^2/c+1
    obtain ⟨f,hf,hl⟩ := large hk hn s L (by unfold L; positivity)
    have hi := pow_le_pow_left₀ lpNorm_nonneg (hC f) 2
    rw [(he f).2, mul_pow C, obj] at hi
    have hlt : C^2 < c*L := by
      unfold L
      rw [mul_add, mul_div_cancel₀ _ hc.ne']
      linarith
    apply (not_lt_of_ge hi)
    calc
      _ < c*L * (((2*Real.pi)^n)⁻¹ * ∫ x, F s f x) :=
        mul_lt_mul_of_pos_right hlt (by positivity)
      _ = c * ((2*Real.pi)^n)⁻¹ * (L * ∫ x, F s f x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

private lemma applyLaw [NeZero n] {ν : Measure B} {P : B → E n} {a : ℝ≥0∞}
    {s c : ℝ} {S : SchwartzTests n → B → ℂ}
    (hk : 1 ≤ k) (hn : k < n) (hm : m+k=n) (hp : Measurable P)
    (hl : Law ν P k a) (ha : a ≠ ⊤) (hc : 0 < c)
    (hc' : c = a.toReal * (2*Real.pi)^k)
    (hs : ∀ f p, S f p = fourier f (P p)) :
    Estimate s k c (ν.withDensity fun b => offsetDensity m (s+k/2) ‖P b‖) S := by
  apply estimates hk hn hc
  intro f
  rw [show S f = fourier f ∘ P from funext (hs f), hc']
  exact energy hp hl hm hn ha s f

theorem result : Expected.result := by
  refine ⟨?_, ?_, ?_⟩
  · intro d n hd hn W s
    let : NeZero n := ⟨by omega⟩
    let : NeZero (n-d) := ⟨by omega⟩
    let P := fun p : planeBundle d n => p.val.2
    have hp : Measurable P := measurable_subtype_coe.snd
    obtain ⟨e,T,he,ht⟩ := FiberHilbert.frames.1 hd hn W
    have hl := frameLaw hp e T (by intro w x; rw [he]) ht (FiberPolar.offsets hd hn W)
    rw [Nat.sub_sub_self hn.le] at hl
    refine applyLaw (m := n-d) hd hn (by omega) hp hl
      (ENNReal.div_ne_top (area_fin _) (area_pos _)) (FilteredExtension.planes hd hn W s).1
      ?_ (fun f p => C05_06.result.2.1 hd hn f p.val.1 ⟨p.val.2,p.property⟩)
    unfold C05_06.constant
    rw [mul_comm (ENNReal.toReal _), ← Complex.ofReal_re ((2*Real.pi)^d * _)]
    push_cast
    rfl
  · intro n hn s
    let : NeZero n := ⟨by omega⟩
    let : NeZero (n-1) := ⟨by omega⟩
    let P := fun p : lineBundle n => p.val.2
    have hp : Measurable P := measurable_subtype_coe.snd
    obtain ⟨e,T,he,ht⟩ := FiberHilbert.frames.2.1 n hn
    have hl := frameLaw hp e T (by intro w x; rw [he]) ht (FiberPolar.hyperplanes hn)
    rw [show n-(n-1)=1 by omega] at hl
    have h := applyLaw (m := n-1) (s := s) (S := line) le_rfl (by omega) (by omega) hp hl
      (area_fin _) (FilteredExtension.lines hn s).1 (by ring)
      (fun f p => D04_01.slice hn f p.val.1 ⟨p.val.2,p.property⟩)
    simpa only [Nat.cast_one, lineSobolevMeasure] using h
  · intro n hn s
    let : NeZero n := ⟨by omega⟩
    let : SFinite offsetVolume := by unfold offsetVolume; infer_instance
    let P := fun p : Direction n × ℝ => p.2 • p.1.val
    have hp : Measurable P := by unfold P; fun_prop
    have hl : Law ((surfaceMeasure n).prod offsetVolume) P (n-1) 2 := by
      intro q hq
      rw [lintegral_prod (fun b => q (P b)) (hq.comp hp).aemeasurable]
      exact ((FiberPolar.lines hn).1 q hq).2
    have h := applyLaw (m := 1) (s := s) (S := radon) (k := n-1) (by omega)
      (by omega) (by omega) hp hl (by norm_num) (FilteredExtension.radon hn s).1
      (by norm_num) (fun f p => C05_02.slice hn f p.1 p.2)
    have he (p : Direction n × ℝ) : ‖P p‖ = ‖p.2‖ := by simp [P,norm_smul]
    simpa only [he,radonSobolevMeasure] using h

end JointExpansions.AN16.C06_02
