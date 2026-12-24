import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.HomeomorphismDerivative
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.WeakLevel
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Lebesgue
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Winding
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.Analysis.Complex.ReImTopology
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter MeasureTheory Set Topology
open scoped unitInterval
open Complex

namespace YeChenExp

open Specs.YeChenExp.Winding (ComplexCurve turn)

private def unitLoop (t : I) : ℂ :=
  exp ((2 * Real.pi * (t : ℝ) : ℝ) * Complex.I)

private theorem continuous_unitLoop : Continuous unitLoop := by
  unfold unitLoop
  fun_prop

private theorem unitLoop_one : unitLoop 1 = 1 := by
  simp [unitLoop, exp_two_pi_mul_I]

private theorem unitLoop_zero : unitLoop 0 = 1 := by simp [unitLoop]

private theorem norm_unitLoop (t : I) : ‖unitLoop t‖ = 1 := by
  exact norm_exp_ofReal_mul_I _

private theorem winding_of_logLift (γ L : ComplexCurve) (hγ : γ 1 = γ 0)
    (hL : IsLogLift γ 0 L) (k : ℤ) (hk : L 1 - L 0 = (k : ℂ) * turn) :
    winding γ 0 = k := by
  have hn : turn ≠ 0 := by simp [turn, Real.pi_ne_zero, I_ne_zero]
  have hh := winding_log_jump γ 0 L hγ hL
  rw [hk] at hh
  exact_mod_cast (mul_right_cancel₀ hn hh).symm

private theorem winding_of_positive (γ : ComplexCurve) (g : ℝ → ℂ)
    (hg : ∀ t : I, γ t = g t) (hγ : γ 1 = γ 0) (hw : HasPositiveUnitWinding g) :
    winding γ 0 = 1 := by
  obtain ⟨hn, θ, hθ, hturn, hexp⟩ := hw
  have hn' (t : I) : γ t ≠ 0 := by rw [hg]; exact hn t t.2
  let L : ComplexCurve := ⟨fun t => (Real.log ‖γ t‖ : ℂ) + (θ t : ℂ) * Complex.I, by
    have hlog : Continuous (fun t : I => Real.log ‖γ t‖) :=
      Real.continuousOn_log.comp_continuous γ.continuous.norm
        (fun t => norm_ne_zero_iff.mpr (hn' t))
    have harg : Continuous (fun t : I => θ t) := hθ.comp_continuous continuous_subtype_val
      (fun t => t.2)
    exact (continuous_ofReal.comp hlog).add ((continuous_ofReal.comp harg).mul continuous_const)⟩
  refine winding_of_logLift γ L hγ ?_ 1 ?_
  · intro t
    change exp ((Real.log ‖γ t‖ : ℂ) + (θ t : ℂ) * Complex.I) = γ t - 0
    rw [exp_add, ← ofReal_exp, Real.exp_log (norm_pos_iff.mpr (hn' t)), sub_zero]
    have ht : γ t / (‖γ t‖ : ℂ) = exp ((θ t : ℂ) * Complex.I) := by
      rw [hg]
      exact hexp t t.2
    rw [← ht]
    field_simp [ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hn' t))]
  · change (↑(Real.log ‖γ 1‖) + ↑(θ 1) * Complex.I) -
      (↑(Real.log ‖γ 0‖) + ↑(θ 0) * Complex.I) = _
    rw [hγ]
    push_cast
    rw [show (↑(Real.log ‖γ 0‖) + ↑(θ 1) * Complex.I : ℂ) -
        (↑(Real.log ‖γ 0‖) + ↑(θ 0) * Complex.I) =
        ((θ 1 : ℂ) - (θ 0 : ℂ)) * Complex.I by ring]
    have hh : ((θ 1 : ℂ) - (θ 0 : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by exact_mod_cast hturn
    rw [hh]
    simp [turn]

private theorem winding_reflected (c : ℂ) (hc : c ≠ 0) :
    winding (⟨fun t => c * star (unitLoop t), by
      have := continuous_unitLoop
      fun_prop⟩ : ComplexCurve) 0 = -1 := by
  let γ : ComplexCurve := ⟨fun t => c * star (unitLoop t), by
    have := continuous_unitLoop
    fun_prop⟩
  let L : ComplexCurve := ⟨fun t => log c - ((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I, by
    fun_prop⟩
  refine winding_of_logLift γ L (by simp [γ, unitLoop_one, unitLoop_zero]) ?_ (-1) ?_
  · intro t
    change exp (log c - ((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I) = _
    rw [sub_eq_add_neg, exp_add, exp_log hc]
    change c * exp (-(((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I)) =
      c * (starRingEnd ℂ) (exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I)) - 0
    rw [sub_zero, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]
  · change log c - ((2 * Real.pi * (1 : I).val : ℝ) : ℂ) * Complex.I -
      (log c - ((2 * Real.pi * (0 : I).val : ℝ) : ℂ) * Complex.I) = _
    simp [turn]

private theorem realLinear_apply (A : ℂ →L[ℝ] ℂ) (w : ℂ) :
    A w = wirtinger (A 1) (A Complex.I) * w + wirtingerBar (A 1) (A Complex.I) * star w := by
  have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hw, map_add, map_smul, map_smul]
  simp only [wirtinger, wirtingerBar, Specs.YeChenExp.WeakData.wirtinger, Specs.YeChenExp.WeakData.wirtingerBar]
  apply Complex.ext <;>
    simp [Complex.mul_re,
      Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im] <;> ring

private theorem realLinear_det (A : ℂ →L[ℝ] ℂ) :
    A.det = ‖wirtinger (A 1) (A Complex.I)‖ ^ 2 - ‖wirtingerBar (A 1) (A Complex.I)‖ ^ 2 := by
  change LinearMap.det A.toLinearMap = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    ContinuousLinearMap.coe_coe, ← Complex.normSq_eq_norm_sq, wirtinger, wirtingerBar, Specs.YeChenExp.WeakData.wirtinger, Specs.YeChenExp.WeakData.wirtingerBar]
  simp [Complex.normSq_apply, Complex.mul_re,
    Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

/-- A negative determinant makes the conjugate-linear term dominate. On a small
circle the image loop is then homotopic off zero to a reflected circle. -/
theorem jac_nonneg_of_positive_winding :
    Specs.YeChenExp.HomeomorphismDerivative.jac_nonneg_of_positive_winding_type := by
  intro U f z hU hz hf hd hw
  let A := fderiv ℝ f z
  let p := wirtinger (A 1) (A Complex.I)
  let q := wirtingerBar (A 1) (A Complex.I)
  change 0 ≤ A.det
  by_contra! hneg
  have hpq : ‖p‖ < ‖q‖ := by
    have heq := realLinear_det A
    change A.det = ‖p‖ ^ 2 - ‖q‖ ^ 2 at heq
    nlinarith [norm_nonneg p, norm_nonneg q]
  let ε := (‖q‖ - ‖p‖) / 2
  have he : 0 < ε := by dsimp [ε]; linarith
  have herr := Asymptotics.isLittleO_iff.mp hd.hasFDerivAt.isLittleO he
  obtain ⟨δ, hδ, hδerr⟩ := Metric.eventually_nhds_iff.mp herr
  obtain ⟨R, hR, hRU, hw⟩ := hw
  let r := min (δ / 2) R
  have hr : 0 < r := lt_min (by positivity) hR
  have hrR : r ≤ R := min_le_right _ _
  have hrδ : r < δ := (min_le_left _ _).trans_lt (by linarith)
  let w (t : I) := (r : ℂ) * unitLoop t
  have hwcont : Continuous w := continuous_const.mul continuous_unitLoop
  have hwnorm (t : I) : ‖w t‖ = r := by simp [w, norm_unitLoop, abs_of_pos hr]
  have hzU (t : I) : z + w t ∈ U := hRU (by simpa [Metric.mem_closedBall, dist_eq_norm, hwnorm] using hrR)
  let γ : ComplexCurve := ⟨fun t => f (z + w t) - f z,
    (hf.comp_continuous (continuous_const.add hwcont) hzU).sub continuous_const⟩
  let η : ComplexCurve := ⟨fun t => (r : ℂ) * q * star (unitLoop t), by
    have := continuous_unitLoop
    fun_prop⟩
  have hγ : γ 1 = γ 0 := by simp [γ, w, unitLoop_one, unitLoop_zero]
  have hη : η 1 = η 0 := by simp [η, unitLoop_one, unitLoop_zero]
  have hdist (t : I) : ‖γ t - η t‖ < ‖η t‖ := by
    have hsmall := hδerr (y := z + w t) (by simpa [dist_eq_norm, hwnorm] using hrδ)
    rw [add_sub_cancel_left, hwnorm] at hsmall
    have hlin : A (w t) = p * w t + η t := by
      rw [realLinear_apply]
      simp [p, q, η, w, mul_comm, mul_left_comm, mul_assoc]
    have hs : γ t - η t = (f (z + w t) - f z - A (w t)) + p * w t := by
      change f (z + w t) - f z - η t = _
      rw [hlin]
      abel
    calc
      ‖γ t - η t‖ ≤ ε * r + ‖p‖ * r := by
        rw [hs]
        exact (norm_add_le _ _).trans (add_le_add hsmall (by rw [norm_mul, hwnorm]))
      _ < ‖η t‖ := by
        simp [η, norm_unitLoop, abs_of_pos hr]
        have heq : ‖q‖ = ‖p‖ + 2 * ε := by dsimp [ε]; ring
        rw [heq]
        nlinarith [mul_pos he hr]
  let H : C(I × I, ℂ) :=
    ⟨fun ts => η ts.1 + (ts.2.val : ℂ) * (γ ts.1 - η ts.1), by fun_prop⟩
  have Hnz (ts : I × I) : H ts ≠ 0 := by
    intro hn
    have heq : (ts.2.val : ℂ) * (γ ts.1 - η ts.1) = -η ts.1 := by
      exact eq_neg_of_add_eq_zero_right hn
    have hh := congrArg norm heq
    rw [norm_mul, norm_neg, norm_real, Real.norm_of_nonneg ts.2.2.1] at hh
    have hh' := mul_le_of_le_one_left (norm_nonneg (γ ts.1 - η ts.1)) ts.2.2.2
    linarith [hdist ts.1]
  have hi := winding_homotopy η γ 0 H Hnz
    (fun s => by simp [H, hγ, hη]) (fun t => by simp [H]) (fun t => by simp [H])
  have hpos : winding γ 0 = 1 := winding_of_positive γ _ (fun _ => rfl) hγ (hw r hr hrR)
  have hq : q ≠ 0 := norm_pos_iff.mp ((norm_nonneg p).trans_lt hpq)
  have hrev : winding η 0 = -1 := winding_reflected _ (mul_ne_zero (ofReal_ne_zero.mpr hr.ne') hq)
  omega


private theorem image_open_of_subset {U V : Set ℂ} {f : ℂ → ℂ}
    (hf : IsOpenEmbedding (fun z : U => f z)) (hV : IsOpen V) (hVU : V ⊆ U) :
    IsOpen (f '' V) := by
  have h := hf.isOpenMap _ (hV.preimage (continuous_subtype_val (p := (· ∈ U))))
  convert h using 1
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨w, hVU hw⟩, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, hw, rfl⟩

/-- A norm bound on the boundary of a compact rectangle holds throughout
the rectangle, since the homeomorphism is open on its interior. -/
private theorem norm_le_of_rectangle_boundary {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsOpenEmbedding (fun z : U => f z)) {a b c d : ℝ}
    {y v : ℂ} {M : ℝ}
    (hKU : Icc a b ×ℂ Icc c d ⊆ U) (hy : y ∈ Icc a b ×ℂ Icc c d)
    (hB : ∀ w ∈ Icc a b ×ℂ Icc c d,
      w.re = a ∨ w.re = b ∨ w.im = c ∨ w.im = d → ‖f w - v‖ ≤ M) :
    ‖f y - v‖ ≤ M := by
  let K := Icc a b ×ℂ Icc c d
  let V := Ioo a b ×ℂ Ioo c d
  have hV : IsOpen V := isOpen_Ioo.reProdIm isOpen_Ioo
  have hVK : V ⊆ K := fun _ hw =>
    ⟨⟨hw.1.1.le, hw.1.2.le⟩, ⟨hw.2.1.le, hw.2.2.le⟩⟩
  have hc : ContinuousOn f U := continuousOn_iff_continuous_domRestrict.mpr hf.continuous
  obtain ⟨w, hw, hmax⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_isMaxOn
    ⟨y, hy⟩ (((hc.mono hKU).sub continuousOn_const).norm)
  refine (hmax hy).trans (hB w hw ?_)
  by_contra! hn
  have hwV : w ∈ V := ⟨⟨lt_of_le_of_ne hw.1.1 (Ne.symm hn.1),
    lt_of_le_of_ne hw.1.2 hn.2.1⟩, ⟨lt_of_le_of_ne hw.2.1 (Ne.symm hn.2.2.1),
    lt_of_le_of_ne hw.2.2 hn.2.2.2⟩⟩
  have him : f '' V ⊆ Metric.closedBall v ‖f w - v‖ := by
    rintro _ ⟨u, hu, rfl⟩
    exact Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using hmax (hVK hu))
  have hh := interior_mono him
  rw [(image_open_of_subset hf hV (hVK.trans hKU)).interior_eq,
    interior_closedBall'] at hh
  exact (lt_irrefl _ : ¬ ‖f w - v‖ < ‖f w - v‖)
    (by simpa [Metric.mem_ball, dist_eq_norm] using hh (mem_image_of_mem f hwV))

private def coordinateWindow (x : ℂ) (r : ℝ) (imaginary : Bool) : Set ℝ :=
  let c := if imaginary then x.im else x.re
  Icc (c - r) (c + r)

private def rectangle (x : ℂ) (r : ℝ) : Set ℂ :=
  coordinateWindow x r false ×ℂ coordinateWindow x r true

private theorem mem_rectangle {x w : ℂ} {r : ℝ} :
    w ∈ rectangle x r ↔ |w.re - x.re| ≤ r ∧ |w.im - x.im| ≤ r := by
  simp only [rectangle, coordinateWindow, Bool.false_eq_true, ite_false, ite_true,
    mem_reProdIm, mem_Icc, abs_le]
  constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem rectangle_subset_ball {x : ℂ} {r R : ℝ} (h : 2 * r < R) :
    rectangle x r ⊆ Metric.ball x R := by
  intro w hw
  obtain ⟨h₁, h₂⟩ := mem_rectangle.mp hw
  apply Metric.mem_ball.mpr
  rw [dist_eq_norm]
  exact (norm_le_abs_re_add_abs_im (w - x)).trans_lt
    (by rw [sub_re, sub_im]; linarith)

private theorem norm_sub_le_of_rectangle {x y z : ℂ} {r : ℝ}
    (hy : y ∈ rectangle x r) (hz : z ∈ rectangle x r) :
    ‖y - z‖ ≤ 4 * r := by
  obtain ⟨hy₁, hy₂⟩ := mem_rectangle.mp hy
  obtain ⟨hz₁, hz₂⟩ := mem_rectangle.mp hz
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [sub_re, sub_im]
  have hre := abs_sub_le y.re x.re z.re
  have him := abs_sub_le y.im x.im z.im
  rw [abs_sub_comm x.re z.re] at hre
  rw [abs_sub_comm x.im z.im] at him
  linarith

open private coordinates coordinates_apply coordinates_preserving from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.WeakLevel

private abbrev line := WeakLevel.coordinateLine

private def GoodLine (F : ℂ → ℂ) (x : ℂ) (r e : ℝ) (vertical : Bool) (s : ℝ) : Prop :=
  ∀ a ∈ coordinateWindow x r vertical, ∀ b ∈ coordinateWindow x r vertical,
    ‖F (line vertical s b) - F (line vertical s a)‖ ≤ e

private theorem line_mem_rectangle {x : ℂ} {r s t : ℝ} {vertical : Bool}
    (hs : s ∈ coordinateWindow x r (!vertical)) (ht : t ∈ coordinateWindow x r vertical) :
    line vertical s t ∈ rectangle x r := by
  cases vertical
  · exact ⟨ht, hs⟩
  · exact ⟨hs, ht⟩

private theorem linear_line_sub (a b : ℂ) (vertical : Bool) (s u v : ℝ) :
    let A := reCLM.smulRight a + imCLM.smulRight b
    A (line vertical s v) - A (line vertical s u) =
      (v - u) • (if vertical then b else a) := by
  cases vertical <;> simp [line, WeakLevel.coordinateLine, Specs.YeChenExp.WeakLevel.coordinateLine,
    ContinuousLinearMap.smulRight_apply, sub_smul]

private theorem goodLine_of_integral {U : Set ℂ} {f dx dy : ℂ → ℂ}
    {x : ℂ} {r e : ℝ} {vertical : Bool} {s : ℝ} {a b : ℂ}
    (hKU : rectangle x r ⊆ U) (hs : s ∈ coordinateWindow x r (!vertical))
    (hACL : ∀ u v : ℝ, MapsTo (line vertical s) (uIcc u v) U →
      IntervalIntegrable ((if vertical then dy else dx) ∘ line vertical s) volume u v ∧
        f (line vertical s v) - f (line vertical s u) =
          ∫ t in u..v, (if vertical then dy else dx) (line vertical s t))
    (hint : IntegrableOn (fun t => ‖(if vertical then dy else dx) (line vertical s t) -
      (if vertical then b else a)‖) (coordinateWindow x r vertical))
    (he : (∫ t in coordinateWindow x r vertical,
      ‖(if vertical then dy else dx) (line vertical s t) - (if vertical then b else a)‖) ≤ e) :
    GoodLine (fun w => f w - (reCLM.smulRight a + imCLM.smulRight b) w) x r e vertical s := by
  intro u hu v hv
  let g := (if vertical then dy else dx) ∘ line vertical s
  let c := if vertical then b else a
  have hsub : uIcc u v ⊆ coordinateWindow x r vertical := by
    exact uIcc_subset_Icc hu hv
  have hsub' : uIoc u v ⊆ coordinateWindow x r vertical := uIoc_subset_uIcc.trans hsub
  obtain ⟨hi, heq⟩ := hACL u v (fun _ ht => hKU (line_mem_rectangle hs (hsub ht)))
  have hconst : IntervalIntegrable (fun _ : ℝ => c) volume u v := intervalIntegrable_const
  have hi' := intervalIntegral.integral_sub hi hconst
  rw [intervalIntegral.integral_const] at hi'
  change ‖(f (line vertical s v) - (reCLM.smulRight a + imCLM.smulRight b) (line vertical s v)) -
    (f (line vertical s u) - (reCLM.smulRight a + imCLM.smulRight b) (line vertical s u))‖ ≤ e
  rw [sub_sub_sub_comm, linear_line_sub]
  change ‖f (line vertical s v) - f (line vertical s u) - (v - u) • c‖ ≤ e
  rw [heq]
  change ‖(∫ t in u..v, g t) - (v - u) • c‖ ≤ e
  rw [← hi']
  refine (intervalIntegral.norm_integral_le_integral_norm_uIoc (f := fun t => g t - c)).trans
    ((setIntegral_mono_set hint (Eventually.of_forall fun _ => norm_nonneg _) ?_).trans he)
  exact Eventually.of_forall hsub'


private theorem coordinateWindow_prod_preimage (x : ℂ) (r : ℝ) (vertical : Bool) :
    coordinates vertical ⁻¹' rectangle x r =
      coordinateWindow x r (!vertical) ×ˢ coordinateWindow x r vertical := by
  ext t
  rw [mem_preimage, ← Prod.mk.eta (p := t), coordinates_apply]
  cases vertical
  · exact and_comm
  · rfl

/-- Average the derivative error across a strip to choose an ACL line
with small oscillation of the affine remainder. -/
private theorem exists_goodLine {U : Set ℂ} {f dx dy : ℂ → ℂ}
    (hf : ContinuousOn f U) (hg : HasWeakGradientOn U f dx dy)
    {x : ℂ} {r e l u : ℝ} {vertical : Bool} {a b : ℂ}
    (hKU : rectangle x r ⊆ U) (hlu : l < u)
    (hJ : Ioo l u ⊆ coordinateWindow x r (!vertical))
    (hsmall : (∫ w in rectangle x r,
      ‖(if vertical then dy else dx) w - (if vertical then b else a)‖ ∂planeArea)
        < (u - l) * e) :
    ∃ s ∈ Ioo l u,
      GoodLine (fun w => f w - (reCLM.smulRight a + imCLM.smulRight b) w) x r e vertical s := by
  let S := coordinateWindow x r (!vertical)
  let T := coordinateWindow x r vertical
  let g := if vertical then dy else dx
  let c := if vertical then b else a
  let E := fun w => ‖g w - c‖
  have hK : IsCompact (rectangle x r) := isCompact_Icc.reProdIm isCompact_Icc
  have hgI : IntegrableOn g (rectangle x r) planeArea := by
    cases vertical
    · exact hg.2.2.2.1.2.2.1.integrableOn_compact_subset hKU hK
    · exact hg.2.2.2.2.2.2.1.integrableOn_compact_subset hKU hK
  have hI : IntegrableOn E (rectangle x r) planeArea :=
    (hgI.sub (integrableOn_const hK.measure_lt_top.ne)).norm
  let F (p : ℝ × ℝ) := E (line vertical p.1 p.2)
  have hfib : F = E ∘ coordinates vertical := by
    ext p
    exact congrArg E ((coordinates_apply vertical p.1 p.2).symm)
  have hprod : IntegrableOn F (S ×ˢ T) ((volume : Measure ℝ).prod volume) := by
    rw [hfib, ← coordinateWindow_prod_preimage]
    exact ((coordinates_preserving vertical).integrableOn_comp_preimage
      (coordinates vertical).measurableEmbedding).mpr hI
  have htotal :
      (∫ s in S, ∫ t in T, F (s,t)) = ∫ w in rectangle x r, E w ∂planeArea := by
    rw [← setIntegral_prod F hprod, hfib, ← coordinateWindow_prod_preimage]
    exact (coordinates_preserving vertical).setIntegral_preimage_emb
      (coordinates vertical).measurableEmbedding _ _
  have hp : Integrable F ((volume.restrict S).prod (volume.restrict T)) := by
    rwa [Measure.prod_restrict]
  have hacl := WeakLevel.coordinate_acl hf hg vertical
  by_contra! hnone
  have hbad : ∀ᵐ s ∂volume.restrict (Ioo l u), e ≤ ∫ t in T, F (s,t) := by
    have hsections := ae_mono (Measure.restrict_mono hJ le_rfl) hp.prod_right_ae
    filter_upwards [hsections, ae_restrict_of_ae hacl, ae_restrict_mem measurableSet_Ioo]
      with s hsI hsA hsm
    apply le_of_not_ge
    intro hle
    exact hnone s hsm (goodLine_of_integral hKU (hJ hsm)
      (fun i j hij => ⟨(hsA i j hij).1, (hsA i j hij).2.1⟩) hsI hle)
  have hinner : IntegrableOn (fun s => ∫ t in T, F (s,t)) S := hp.integral_prod_left
  have h₁ : (u - l) * e ≤ ∫ s in Ioo l u, ∫ t in T, F (s,t) := by
    have hh := setIntegral_mono_ae_restrict
      (integrableOn_const (measure_Ioo_lt_top.ne) : IntegrableOn (fun _ : ℝ => e) (Ioo l u) volume)
      (hinner.mono_set hJ) hbad
    simpa [setIntegral_const, Real.volume_real_Ioo_of_le hlu.le] using hh
  have h₂ : (∫ s in Ioo l u, ∫ t in T, F (s,t)) ≤ ∫ s in S, ∫ t in T, F (s,t) :=
    setIntegral_mono_set hinner (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _)
      (Eventually.of_forall hJ)
  rw [htotal] at h₂
  exact (not_lt_of_ge (h₁.trans h₂)) hsmall


private theorem norm_sub_le_sum {a b c : ℂ} {M N : ℝ}
    (hab : ‖a - b‖ ≤ M) (hbc : ‖b - c‖ ≤ N) : ‖a - c‖ ≤ M + N := by
  calc
    ‖a - c‖ = ‖(a - b) + (b - c)‖ := by rw [sub_add_sub_cancel]
    _ ≤ M + N := (norm_add_le _ _).trans (add_le_add hab hbc)

private theorem horizontal_bound {F : ℂ → ℂ} {x : ℂ} {r e s a b : ℝ}
    (h : GoodLine F x r e false s)
    (ha : a ∈ coordinateWindow x r false) (hb : b ∈ coordinateWindow x r false) :
    ‖F ⟨b,s⟩ - F ⟨a,s⟩‖ ≤ e := h a ha b hb

private theorem vertical_bound {F : ℂ → ℂ} {x : ℂ} {r e s a b : ℝ}
    (h : GoodLine F x r e true s)
    (ha : a ∈ coordinateWindow x r true) (hb : b ∈ coordinateWindow x r true) :
    ‖F ⟨s,b⟩ - F ⟨s,a⟩‖ ≤ e := h a ha b hb

private theorem exists_nearby_corner {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsOpenEmbedding (fun z : U => f z))
    {A : ℂ →L[ℝ] ℂ} {x y : ℂ} {r d e : ℝ}
    (hKU : rectangle x r ⊆ U) (hyK : rectangle y d ⊆ rectangle x r) (hd : 0 < d)
    (hline : ∀ vertical l u, u - l = d →
      Ioo l u ⊆ coordinateWindow x r (!vertical) →
        ∃ s ∈ Ioo l u, GoodLine (fun w => f w - A w) x r e vertical s) :
    ∃ v ∈ rectangle x r,
      GoodLine (fun w => f w - A w) x r e false v.im ∧
      GoodLine (fun w => f w - A w) x r e true v.re ∧
      ‖(f y - A y) - (f v - A v)‖ ≤ (e + e) + 8 * ‖A‖ * d := by
  let F := fun w => f w - A w
  have hWindows (vertical : Bool) :
      coordinateWindow y d (!vertical) ⊆ coordinateWindow x r (!vertical) := by
    intro s hs
    let t := if vertical then y.im else y.re
    have ht : t ∈ coordinateWindow y d vertical := by
      change t ∈ Icc (t - d) (t + d)
      exact ⟨by linarith, by linarith⟩
    have h := hyK (line_mem_rectangle hs ht)
    cases vertical
    · exact h.2
    · exact h.1
  obtain ⟨a, ha, hla⟩ := hline true (y.re - d) y.re (by ring)
    (fun t ht => hWindows true (show t ∈ Icc (y.re - d) (y.re + d) from
      ⟨ht.1.le, by linarith [ht.2]⟩))
  obtain ⟨b, hb, hlb⟩ := hline true y.re (y.re + d) (by ring)
    (fun t ht => hWindows true (show t ∈ Icc (y.re - d) (y.re + d) from
      ⟨by linarith [ht.1], ht.2.le⟩))
  obtain ⟨c, hc, hlc⟩ := hline false (y.im - d) y.im (by ring)
    (fun t ht => hWindows false (show t ∈ Icc (y.im - d) (y.im + d) from
      ⟨ht.1.le, by linarith [ht.2]⟩))
  obtain ⟨k, hk, hlk⟩ := hline false y.im (y.im + d) (by ring)
    (fun t ht => hWindows false (show t ∈ Icc (y.im - d) (y.im + d) from
      ⟨by linarith [ht.1], ht.2.le⟩))
  let K := Icc a b ×ℂ Icc c k
  have hKsmall : K ⊆ rectangle y d := fun _ hw =>
    ⟨⟨ha.1.le.trans hw.1.1, hw.1.2.trans hb.2.le⟩,
      ⟨hc.1.le.trans hw.2.1, hw.2.2.trans hk.2.le⟩⟩
  have hKbig := hKsmall.trans hyK
  let v : ℂ := ⟨a,c⟩
  have hv : v ∈ K := ⟨⟨le_rfl, ha.2.le.trans hb.1.le⟩, ⟨le_rfl, hc.2.le.trans hk.1.le⟩⟩
  have hy : y ∈ K := ⟨⟨ha.2.le, hb.1.le⟩, ⟨hc.2.le, hk.1.le⟩⟩
  have hA (w : ℂ) (hw : w ∈ K) : ‖A w - A v‖ ≤ ‖A‖ * (4 * d) := by
    rw [← map_sub]
    exact (A.le_opNorm _).trans <| mul_le_mul_of_nonneg_left
      (norm_sub_le_of_rectangle (hKsmall hw) (hKsmall hv)) (norm_nonneg _)
  have hF (w : ℂ) (hw : w ∈ K)
      (hside : w.re = a ∨ w.re = b ∨ w.im = c ∨ w.im = k) :
      ‖F w - F v‖ ≤ e + e := by
    have h₁ (hx : GoodLine F x r e true w.re) : ‖F w - F v‖ ≤ e + e := by
      have hbase : (⟨w.re,c⟩ : ℂ) ∈ K := ⟨hw.1, hv.2⟩
      have he₁ := vertical_bound hx (hKbig hv).2 (hKbig hw).2
      have he₂ := horizontal_bound hlc (hKbig hv).1 (hKbig hbase).1
      exact norm_sub_le_sum (by simpa only [Complex.eta] using he₁) he₂
    have h₂ (hx : GoodLine F x r e false w.im) : ‖F w - F v‖ ≤ e + e := by
      have hbase : (⟨a,w.im⟩ : ℂ) ∈ K := ⟨hv.1, hw.2⟩
      have he₁ := horizontal_bound hx (hKbig hv).1 (hKbig hw).1
      have he₂ := vertical_bound hla (hKbig hv).2 (hKbig hbase).2
      exact norm_sub_le_sum (by simpa only [Complex.eta] using he₁) he₂
    rcases hside with ha' | hb' | hc' | hk'
    · exact h₁ (ha' ▸ hla)
    · exact h₁ (hb' ▸ hlb)
    · exact h₂ (hc' ▸ hlc)
    · exact h₂ (hk' ▸ hlk)
  have hfy : ‖f y - f v‖ ≤ (e + e) + ‖A‖ * (4 * d) := by
    refine norm_le_of_rectangle_boundary hf (hKbig.trans hKU) hy ?_
    intro w hw hside
    rw [show f w - f v = (F w - F v) + (A w - A v) by dsimp [F]; abel]
    exact (norm_add_le _ _).trans (add_le_add (hF w hw hside) (hA w hw))
  refine ⟨v, hKbig hv, hlc, hla, ?_⟩
  rw [sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans (by linarith only [hfy, hA y hy])


private theorem ae_local_lebesgue_point {U : Set ℂ} {g : ℂ → ℂ}
    (hU : IsOpen U) (hg : LocallyIntegrableOn g U planeArea) :
    ∀ᵐ x ∂planeArea.restrict U,
      Tendsto (fun r : ℝ => (∫ w in Metric.ball x r, ‖g w - g x‖ ∂planeArea) /
        (Real.pi * r ^ 2)) (𝓝[>] 0) (𝓝 0) := by
  let := hU.locallyCompactSpace
  let K := CompactExhaustion.choice U
  let C (n : ℕ) : Set ℂ := Subtype.val '' (K n)
  have hC (n : ℕ) : IsCompact (C n) := (K.isCompact n).image continuous_subtype_val
  have hCU (n : ℕ) : C n ⊆ U := by rintro _ ⟨y, _, rfl⟩; exact y.2
  have hI (n : ℕ) : Integrable ((C n).indicator g) planeArea :=
    (hg.integrableOn_compact_subset (hCU n) (hC n)).integrable_indicator (hC n).measurableSet
  have hh := ae_all_iff.mpr fun n => ae_lebesgue_point ((C n).indicator g) (hI n).locallyIntegrable
  filter_upwards [ae_restrict_of_ae hh, ae_restrict_mem hU.measurableSet] with x hx hxU
  obtain ⟨n, hn⟩ := K.exists_mem_nhds ⟨x,hxU⟩
  have hCn : C n ∈ 𝓝 x := hU.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hn
  obtain ⟨R, hR, hRC⟩ := Metric.mem_nhds_iff.mp hCn
  refine (hx n).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have hsub : Metric.ball x r ⊆ C n := (Metric.ball_subset_ball hr.2.le).trans hRC
  have hxC := hRC (Metric.mem_ball_self hR)
  congr 1
  apply setIntegral_congr_fun measurableSet_ball
  intro w hw
  simp only [indicator_of_mem (hsub hw), indicator_of_mem hxC]

/-- Around the base point and the point being tested, take rectangles with
side lengths proportional to the distance between the points. The boundary
lines control the affine remainder, and one horizontal and one vertical line
compare the two chosen corners. -/
private theorem diff_at_lebesgue_point {U : Set ℂ} {f dx dy : ℂ → ℂ}
    (hf : IsOpenEmbedding (fun z : U => f z))
    (hg : HasWeakGradientOn U f dx dy) {x : ℂ} (hx : x ∈ U)
    (hL : ∀ vertical : Bool,
      let g := if vertical then dy else dx
      Tendsto (fun R : ℝ => (∫ w in Metric.ball x R, ‖g w - g x‖ ∂planeArea) /
        (Real.pi * R ^ 2)) (𝓝[>] 0) (𝓝 0)) :
    HasFDerivAt f (reCLM.smulRight (dx x) + imCLM.smulRight (dy x)) x := by
  let A := reCLM.smulRight (dx x) + imCLM.smulRight (dy x)
  let F := fun w => f w - A w
  have hc : ContinuousOn f U := continuousOn_iff_continuous_domRestrict.mpr hf.continuous
  have hU := hg.2.2.2.1.1
  obtain ⟨R₀, hR₀, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let θ := min 1 (ε / (32 * (1 + ‖A‖)))
  have hθ : 0 < θ := lt_min zero_lt_one (by positivity)
  have hθ₁ : θ ≤ 1 := min_le_left _ _
  have hθA : 16 * ‖A‖ * θ ≤ ε / 2 := by
    have hθ₂ : θ ≤ ε / (32 * (1 + ‖A‖)) := min_le_right _ _
    have hD : 0 < 32 * (1 + ‖A‖) := by positivity
    have hh := (le_div_iff₀ hD).mp hθ₂
    nlinarith only [hh, hθ.le]
  let η := θ * ε / (300 * Real.pi)
  have hη : 0 < η := by dsimp [η]; positivity
  have hlim (vertical : Bool) := (hL vertical).eventually (gt_mem_nhds hη)
  obtain ⟨R₁, hR₁, h₁⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hlim false)
  obtain ⟨R₂, hR₂, h₂⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hlim true)
  let δ := min R₀ (min R₁ R₂) / 5
  have hδ : 0 < δ := div_pos (lt_min hR₀ (lt_min hR₁ hR₂)) (by norm_num)
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  by_cases hyx : y = x
  · simp [hyx]
  let r := ‖y - x‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
  have hrδ : r < δ := by simpa [r, Metric.mem_ball, dist_eq_norm] using hy
  have hr₀ : 5 * r < R₀ := by
    have hh := min_le_left R₀ (min R₁ R₂)
    dsimp [δ] at hrδ
    linarith
  have hr₁ : 5 * r < R₁ := by
    have hh := (min_le_right R₀ (min R₁ R₂)).trans (min_le_left R₁ R₂)
    dsimp [δ] at hrδ
    linarith
  have hr₂ : 5 * r < R₂ := by
    have hh := (min_le_right R₀ (min R₁ R₂)).trans (min_le_right R₁ R₂)
    dsimp [δ] at hrδ
    linarith
  let d := θ * r
  let e := ε * r / 12
  have hd : 0 < d := mul_pos hθ hr
  have hdle : d ≤ r := mul_le_of_le_one_left hr.le hθ₁
  have hrectBall : rectangle x (2 * r) ⊆ Metric.ball x (5 * r) :=
    rectangle_subset_ball (by linarith)
  have hclosed : Metric.closedBall x (5 * r) ⊆ U :=
    (Metric.closedBall_subset_ball hr₀).trans hball
  have hKU : rectangle x (2 * r) ⊆ U :=
    hrectBall.trans (Metric.ball_subset_closedBall.trans hclosed)
  have hsmall (vertical : Bool) :
      (∫ w in rectangle x (2 * r),
        ‖(if vertical then dy else dx) w - (if vertical then dy x else dx x)‖ ∂planeArea) <
        d * e := by
    let g := if vertical then dy else dx
    have hgi : LocallyIntegrableOn g U planeArea := by
      cases vertical
      · exact hg.2.2.2.1.2.2.1
      · exact hg.2.2.2.2.2.2.1
    have hcompact := isCompact_closedBall x (5 * r)
    have hgclosed := hgi.integrableOn_compact_subset hclosed hcompact
    have hconst : IntegrableOn (fun _ : ℂ => g x) (Metric.closedBall x (5 * r)) planeArea :=
      integrableOn_const hcompact.measure_lt_top.ne
    have herror : IntegrableOn (fun w => ‖g w - g x‖) (Metric.closedBall x (5 * r)) planeArea :=
      (hgclosed.sub hconst).norm
    have hi := herror.mono_set Metric.ball_subset_closedBall
    have hh : (∫ w in Metric.ball x (5 * r), ‖g w - g x‖ ∂planeArea) /
        (Real.pi * (5 * r) ^ 2) < η := by
      cases vertical
      · exact h₁ (show 5 * r ∈ Ioo 0 R₁ from ⟨by positivity, hr₁⟩)
      · exact h₂ (show 5 * r ∈ Ioo 0 R₂ from ⟨by positivity, hr₂⟩)
    have hb := (div_lt_iff₀ (by positivity : 0 < Real.pi * (5 * r) ^ 2)).mp hh
    have hcalc : η * (Real.pi * (5 * r) ^ 2) = d * e := by
      dsimp [η, d, e]
      field_simp [Real.pi_ne_zero]
      ring
    rw [hcalc] at hb
    have hgx : g x = (if vertical then dy x else dx x) := by cases vertical <;> rfl
    rw [← hgx]
    change (∫ w in rectangle x (2 * r), ‖g w - g x‖ ∂planeArea) < _
    exact (setIntegral_mono_set hi (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall hrectBall)).trans_lt hb
  have hline (vertical : Bool) (l u : ℝ) (hlu : u - l = d)
      (hJ : Ioo l u ⊆ coordinateWindow x (2 * r) (!vertical)) :
      ∃ s ∈ Ioo l u, GoodLine F x (2 * r) e vertical s := by
    have h := hsmall vertical
    rw [← hlu] at h
    exact exists_goodLine hc hg hKU (by linarith) hJ h
  have hxK : rectangle x d ⊆ rectangle x (2 * r) := by
    intro w hw
    obtain ⟨h₁,h₂⟩ := mem_rectangle.mp hw
    exact mem_rectangle.mpr ⟨by linarith, by linarith⟩
  have hyK : rectangle y d ⊆ rectangle x (2 * r) := by
    intro w hw
    obtain ⟨h₁,h₂⟩ := mem_rectangle.mp hw
    have hx₁ : |y.re - x.re| ≤ r := abs_re_le_norm (y - x)
    have hx₂ : |y.im - x.im| ≤ r := abs_im_le_norm (y - x)
    exact mem_rectangle.mpr ⟨by linarith [abs_sub_le w.re y.re x.re],
      by linarith [abs_sub_le w.im y.im x.im]⟩
  obtain ⟨v, hv, hvh, _, hFv⟩ := exists_nearby_corner hf hKU hxK hd hline
  obtain ⟨w, hw, _, hwv, hFw⟩ := exists_nearby_corner hf hKU hyK hd hline
  let z : ℂ := ⟨w.re,v.im⟩
  have h₁ := horizontal_bound hvh hv.1 hw.1
  have h₂ := vertical_bound hwv hv.2 hw.2
  have hz₁ : ‖F z - F v‖ ≤ e := by simpa [z] using h₁
  have hz₂ : ‖F w - F z‖ ≤ e := by simpa [z] using h₂
  have hxv : ‖F v - F x‖ ≤ e + e + 8 * ‖A‖ * d := by
    rw [norm_sub_rev]
    exact hFv
  have hdiff := norm_sub_le_sum hFw (norm_sub_le_sum hz₂ (norm_sub_le_sum hz₁ hxv))
  have hcoef : 16 * ‖A‖ * d ≤ ε * r / 2 := by
    dsimp [d]
    convert mul_le_mul_of_nonneg_right hθA hr.le using 1 <;> ring
  change ‖f y - f x - A (y - x)‖ ≤ ε * r
  rw [map_sub, ← sub_sub_sub_comm]
  change ‖F y - F x‖ ≤ ε * r
  dsimp [e] at hdiff
  linarith only [hdiff, hcoef]

theorem ae_homeomorphism_hasFDerivAt :
    Specs.YeChenExp.HomeomorphismDerivative.ae_homeomorphism_hasFDerivAt_type := by
  intro U f dx dy hf hg
  have hU := hg.2.2.2.1.1
  filter_upwards [ae_restrict_mem hU.measurableSet,
    ae_local_lebesgue_point hU hg.2.2.2.1.2.2.1,
    ae_local_lebesgue_point hU hg.2.2.2.2.2.2.1] with x hx hdx hdy
  apply diff_at_lebesgue_point hf hg hx
  intro vertical
  cases vertical
  · exact hdx
  · exact hdy

end YeChenExp
