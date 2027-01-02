import Mathlib.Analysis.Real.Pi.Bounds
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.StripIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open Complex MeasureTheory Filter Topology Set
namespace IndexGeometry.AN10.StripIntegral
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (A X : H →L[ℂ] H) (θ : ℝ)

/-- Strict positivity ensures that the selfadjoint logarithm exponentiates back to A.
The strip estimates below work for any selfadjoint logarithm. -/
lemma cpow_one (hA : IsStrictlyPositive A) : cpow A 1 = A := by
  rw [cpow, one_smul, CFC.exp_log A hA]

def orbit (z : ℂ) := cpow A (-z) * X * cpow A z

lemma cpow_add (z w : ℂ) : cpow A (z+w) = cpow A z * cpow A w := by
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  unfold cpow
  rw [add_smul, NormedSpace.exp_add_of_commute
    (((Commute.refl (CFC.log A)).smul_left z).smul_right w)]

lemma orbit_add (z w : ℂ) : orbit A X (z+w) = orbit A (orbit A X w) z := by
  unfold orbit
  rw [neg_add, cpow_add, add_comm z, cpow_add]
  simp only [mul_assoc]

lemma orbit_diff : Differentiable ℂ (orbit A X) := by
  have h : Differentiable ℂ (cpow A) := differentiable_exp_smul_const ℂ _
  exact ((h.comp differentiable_id.neg).mul (differentiable_const X)).mul h

lemma cpow_norm (t : ℝ) : ‖cpow A (I*t)‖ ≤ 1 := by
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  cases subsingleton_or_nontrivial (H →L[ℂ] H) with
  | inl h => simp [Subsingleton.elim (cpow A (I*t)) 0]
  | inr h =>
    apply le_of_eq
    apply CStarRing.norm_of_mem_unitary
    apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
    apply IsSelfAdjoint.smul_mem_skewAdjoint _ IsSelfAdjoint.log
    change star (I * (t : ℂ)) = _
    simp [mul_comm]

lemma orbit_norm (t : ℝ) : ‖orbit A X (I*t)‖ ≤ ‖X‖ := by
  unfold orbit
  have h : ‖cpow A (-(I*t))‖ ≤ 1 := by simpa using cpow_norm A (-t)
  calc
    _ ≤ ‖cpow A (-(I*t)) * X‖ * ‖cpow A (I*t)‖ := norm_mul_le _ _
    _ ≤ (1 * ‖X‖) * 1 := mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)))
      (cpow_norm A t) (norm_nonneg _) (by positivity)
    _ = _ := by simp

lemma decay_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ => Real.exp (-a * |t|)) := by
  rw [← integrableOn_univ, ← (show Iic (0 : ℝ) ∪ Ioi 0 = univ from Iic_union_Ioi)]
  apply IntegrableOn.union
  · apply (integrableOn_exp_mul_Iic ha 0).congr_fun _ measurableSet_Iic
    intro x hx
    simp [abs_of_nonpos (show x ≤ 0 from hx)]
  · apply (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).congr_fun _ measurableSet_Ioi
    intro x hx
    simp [abs_of_pos (show 0 < x from hx)]

lemma kernel_integrable (hθ : |θ| < Real.pi) : Integrable (kernel A X θ) := by
  have hc : Continuous (FormEquation.Spec.weight θ) := by
    unfold FormEquation.Spec.weight
    exact Continuous.div (by fun_prop) (by fun_prop) fun t =>
      mul_ne_zero two_ne_zero (Real.cosh_pos _).ne'
  have hk : Continuous (kernel A X θ) :=
    (continuous_ofReal.comp hc).smul ((orbit_diff A X).continuous.comp
      (show Continuous (fun t : ℝ => I * t) by fun_prop))
  apply ((decay_integrable (sub_pos.mpr hθ)).mul_const ‖X‖).mono' hk.aestronglyMeasurable
  filter_upwards with t
  change ‖(FormEquation.Spec.weight θ t : ℂ) • orbit A X (I*t)‖ ≤ _
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul _ (orbit_norm A X t) (norm_nonneg _) (Real.exp_pos _).le
  unfold FormEquation.Spec.weight
  rw [abs_of_pos (div_pos (Real.exp_pos _) (mul_pos (by norm_num) (Real.cosh_pos _))),
    Real.cosh_eq, mul_div_cancel₀ _ (two_ne_zero' ℝ)]
  calc
    _ ≤ Real.exp (|θ| * |t|) / Real.exp (Real.pi * |t|) := by
      refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
      · rw [Real.exp_le_exp, ← abs_mul, neg_mul]
        exact neg_le_abs _
      · rcases le_total 0 t with h|h
        · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (by positivity)
        · rw [abs_of_nonpos h, mul_neg]; exact le_add_of_nonneg_left (by positivity)
    _ = _ := by rw [← Real.exp_sub]; congr 1; ring

section Strip
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
local notation "π" => Real.pi
def denom (z : ℂ) := sin (z * π)
def num (f : ℂ → E) (z : ℂ) := f z - cos (z * π) • f 0
/-- Subtract cos(πz) times the central value before dividing by sin(πz).
The divided differences supply the removable value at zero. -/
def regular (f : ℂ → E) (z : ℂ) :=
  (dslope denom 0 z)⁻¹ • dslope (num f) 0 z

omit [CompleteSpace E] in
lemma regular_eq (f : ℂ → E) {z : ℂ} (hz : z ≠ 0) :
    regular f z = (sin (z * π))⁻¹ • (f z - cos (z * π) • f 0) := by
  unfold regular
  rw [dslope_of_ne _ hz, dslope_of_ne _ hz, slope_def_module, slope_def_module]
  simp [num, denom, smul_smul, hz]

lemma regular_diff {f : ℂ → E} (hf : Differentiable ℂ f) :
    DifferentiableOn ℂ (regular f) {z | z.re ∈ Icc (-(1/2)) (1/2)} := by
  have hs : Differentiable ℂ (dslope denom 0) := by
    rw [← differentiableOn_univ, differentiableOn_dslope univ_mem]
    unfold denom
    fun_prop
  have hn : Differentiable ℂ (dslope (num f) 0) := by
    rw [← differentiableOn_univ, differentiableOn_dslope univ_mem]
    unfold num
    fun_prop
  refine (hs.differentiableOn.inv ?_).smul hn.differentiableOn
  intro z hz
  by_cases h : z = 0
  · subst z
    have hd : HasDerivAt denom (cos (0 * π) * (1 * π)) 0 :=
      ((hasDerivAt_id' (0 : ℂ)).mul_const (π : ℂ)).csin
    rw [dslope_same, hd.deriv]
    simp [Real.pi_ne_zero]
  rw [dslope_of_ne _ h, slope_def_field]
  simp only [denom, zero_mul, sin_zero, sub_zero]
  apply div_ne_zero _ h
  intro he
  obtain ⟨k,hk⟩ := Complex.sin_eq_zero_iff.mp he
  have hzk := mul_right_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero) hk
  rw [hzk] at hz
  change (k : ℂ).re ∈ Icc _ _ at hz
  simp only [intCast_re, mem_Icc] at hz
  have h1 : (-1 : ℝ) < k := by linarith
  have h2 : (k : ℝ) < 1 := by linarith
  norm_cast at h1 h2
  have : k = 0 := by omega
  exact h (by simp [hzk, this])

lemma trig_bound {s R : ℝ} (hs : s = 1 ∨ s = -1) (hR : 1 ≤ R)
    {w : ℂ} (hw : w.im = s * R * π) :
    ‖cos w + (s : ℂ) * I * sin w‖ ≤ 1 ∧ Real.exp (R * π) / 4 ≤ ‖sin w‖ := by
  have ha : ‖cos w + (s : ℂ) * I * sin w‖ = Real.exp (-(R * π)) ∧
      ‖cos w - (s : ℂ) * I * sin w‖ = Real.exp (R * π) := by
    rcases hs with rfl|rfl
    · simp only [ofReal_one, one_mul, mul_comm I (sin w), cos_add_sin_I, cos_sub_sin_I,
        norm_exp, mul_re, I_re, I_im, neg_im, hw]; constructor <;> congr 1 <;> ring
    · simp only [ofReal_neg, ofReal_one, neg_mul, one_mul, mul_comm I (sin w), sub_neg_eq_add,
        ← sub_eq_add_neg, cos_add_sin_I, cos_sub_sin_I, norm_exp, mul_re, I_re, I_im, neg_re, hw]
      constructor <;> congr 1 <;> ring
  have hb : ‖cos w + (s : ℂ) * I * sin w‖ ≤ 1 := by
    rw [ha.1, Real.exp_le_one_iff]
    have := Real.pi_pos
    nlinarith
  refine ⟨hb, ?_⟩
  have hc := norm_sub_le (cos w + (s : ℂ) * I * sin w) (2 * ((s : ℂ) * I * sin w))
  rw [show cos w + (s : ℂ) * I * sin w - 2 * ((s : ℂ) * I * sin w) =
    cos w - (s : ℂ) * I * sin w by ring, ha.2] at hc
  have hs' : ‖(s : ℂ)‖ = 1 := by rcases hs with rfl|rfl <;> simp
  simp only [norm_mul, norm_I, hs', one_mul, norm_ofNat] at hc
  nlinarith [Real.add_one_le_exp (R * π), Real.pi_gt_three]

omit [CompleteSpace E] in
lemma horizontal_bound {f : ℂ → E} {a C : ℝ} (ha : 0 ≤ a)
    (hf : ∀ x y : ℝ, x ∈ Icc (-(1/2)) (1/2) →
      ‖f (x + y * I)‖ ≤ Real.exp (a * |y|) * C)
    {s R : ℝ} (hs : s = 1 ∨ s = -1) (hR : 1 ≤ R) {x : ℝ}
    (hx : x ∈ Icc (-(1/2)) (1/2)) :
    ‖regular f (x + ↑(s*R) * I) - ((s : ℂ)*I) • f 0‖ ≤
      Real.exp ((a-π)*R) * (4 * (C + ‖f 0‖)) := by
  let z : ℂ := x + ↑(s*R) * I
  have hi : z.im = s*R := by simp [z]
  have hz : z ≠ 0 := by
    intro e
    rw [e, zero_im] at hi
    rcases hs with rfl|rfl <;> linarith
  obtain ⟨hcos, hsin⟩ := trig_bound hs hR (w := z * π) (by simp [hi])
  have hn : 0 < ‖sin (z * π)‖ := lt_of_lt_of_le (by positivity) hsin
  have he := hf x (s*R) hx
  rw [show |s*R| = R by rcases hs with rfl|rfl <;> simp [abs_of_pos (show 0 < R by linarith)]] at he
  rw [regular_eq f hz, show (sin (z * π))⁻¹ • (f z - cos (z * π) • f 0) -
      ((s : ℂ)*I) • f 0 = (sin (z * π))⁻¹ •
      (f z - (cos (z * π) + (s : ℂ)*I*sin (z * π)) • f 0) by
        rw [add_smul, ← sub_sub, mul_comm ((s : ℂ)*I)]
        conv_rhs => rw [smul_sub, ← mul_smul,
          inv_mul_cancel_left₀ (norm_pos_iff.mp hn)],
      norm_smul, norm_inv, inv_mul_eq_div, sub_mul, Real.exp_sub]
  have h1 : 1 ≤ Real.exp (a*R) := Real.one_le_exp_iff.mpr (mul_nonneg ha (by linarith))
  calc
    _ ≤ (Real.exp (a*R) * C + Real.exp (a*R) * ‖f 0‖) / (Real.exp (R*π)/4) := by
      have h0 := norm_nonneg (f z)
      refine div_le_div₀ (add_nonneg (h0.trans he) (by positivity)) ?_ (by positivity) hsin
      apply (norm_sub_le _ _).trans
      rw [norm_smul]
      exact add_le_add he (mul_le_mul_of_nonneg_right (hcos.trans h1) (norm_nonneg _))
    _ = _ := by rw [mul_comm R π]; ring

def horizontal (f : ℂ → E) (y : ℝ) :=
  ∫ x : ℝ in -(1/2)..1/2, regular f (x + y * I)

lemma horizontal_limit {f : ℂ → E} {a C : ℝ} (hd : Differentiable ℂ f)
    (ha : 0 ≤ a) (hp : a < π)
    (hf : ∀ x y : ℝ, x ∈ Icc (-(1/2)) (1/2) →
      ‖f (x + y * I)‖ ≤ Real.exp (a * |y|) * C)
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    Tendsto (fun R => horizontal f (s*R)) atTop (𝓝 (((s : ℂ)*I) • f 0)) := by
  have ht : Tendsto (fun R : ℝ => Real.exp ((a-π)*R) * (4 * (C + ‖f 0‖))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (sub_neg.mpr hp)).mpr tendsto_id)).mul_const
        (4 * (C + ‖f 0‖))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hi : IntervalIntegrable (fun x : ℝ => regular f (x + ↑(s*R) * I))
      volume (-(1/2)) (1/2) := by
    apply ContinuousOn.intervalIntegrable
    apply (regular_diff hd).continuousOn.comp (by fun_prop : ContinuousOn
      (fun x : ℝ => (x : ℂ) + ↑(s*R) * I) _)
    intro x hx
    rw [uIcc_of_le (by norm_num : -(1/2 : ℝ) ≤ 1/2)] at hx
    simpa using hx
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -(1/2 : ℝ)) (b := 1/2) (f := fun x : ℝ =>
      regular f (x + ↑(s*R) * I) - ((s : ℂ)*I) • f 0)
    (C := Real.exp ((a-π)*R) * (4 * (C + ‖f 0‖))) (by
      intro x hx
      apply horizontal_bound ha hf hs hR
      rw [uIoc_of_le (by norm_num : -(1/2 : ℝ) ≤ 1/2)] at hx
      exact Ioc_subset_Icc_self hx)
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
    intervalIntegral.integral_const, show (1/2 : ℝ) - -(1/2) = 1 by norm_num,
    one_smul, abs_one, mul_one] at h
  exact h

def edge (f : ℂ → E) (t : ℝ) :=
  regular f (1/2 + t*I) - regular f (-(1/2) + t*I)

omit [CompleteSpace E] in
lemma edge_eq (f : ℂ → E) (t : ℝ) :
    edge f t = (↑(Real.cosh (π*t)) : ℂ)⁻¹ • (f (1/2 + t*I) + f (-(1/2) + t*I)) := by
  have h1 : (1/2 : ℂ) + t*I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num [div_ofNat_re] at this
  have h2 : -(1/2 : ℂ) + t*I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num [div_ofNat_re] at this
  unfold edge
  rw [regular_eq _ h1, regular_eq _ h2,
    show ((1/2 : ℂ) + t*I)*π = ↑(π*t)*I + π/2 by push_cast; ring,
    show (-(1/2 : ℂ) + t*I)*π = ↑(π*t)*I - π/2 by push_cast; ring,
    sin_add_pi_div_two, sin_sub_pi_div_two, cos_add_pi_div_two, cos_sub_pi_div_two,
    cos_mul_I, ofReal_cosh, inv_neg, neg_smul, neg_smul, sub_neg_eq_add, sub_neg_eq_add,
    ← smul_add]
  congr 1
  abel

lemma rectangle {f : ℂ → E} (hd : Differentiable ℂ f) (R : ℝ) :
    I • (∫ t in -R..R, edge f t) = horizontal f R - horizontal f (-R) := by
  have hi (x : ℝ) (hx : x ∈ Icc (-(1/2)) (1/2)) :
      IntervalIntegrable (fun t : ℝ => regular f (x + t*I)) volume (-R) R := by
    apply ContinuousOn.intervalIntegrable
    apply (regular_diff hd).continuousOn.comp (by fun_prop : ContinuousOn
      (fun t : ℝ => (x : ℂ) + t * I) _)
    intro t _
    simpa using hx
  have hr := hi (1/2) (by constructor <;> norm_num)
  have hl := hi (-(1/2)) (by constructor <;> norm_num)
  push_cast at hr hl
  have h := integral_boundary_rect_eq_zero_of_differentiableOn (regular f)
    (↑(-(1/2 : ℝ)) + ↑(-R)*I) (↑(1/2 : ℝ) + R*I) (by
      apply (regular_diff hd).mono
      intro z hz
      have hz' := hz.1
      simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero,
        zero_mul, sub_zero, add_zero, uIcc_of_le (by norm_num : -(1/2 : ℝ) ≤ 1/2)] at hz'
      exact hz')
  simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero,
    sub_zero, add_zero, add_im, mul_im, mul_one, zero_add] at h
  unfold horizontal edge
  push_cast at h ⊢
  rw [intervalIntegral.integral_sub hr hl, smul_sub]
  apply sub_eq_zero.mp
  convert h using 1
  abel

/-- The cosine correction cancels in the edge difference. Its horizontal limits
are opposite, giving twice the value at the centre. -/
lemma strip_formula {f : ℂ → E} {a C : ℝ} (hd : Differentiable ℂ f)
    (ha : 0 ≤ a) (hp : a < π)
    (hf : ∀ x y : ℝ, x ∈ Icc (-(1/2)) (1/2) →
      ‖f (x + y * I)‖ ≤ Real.exp (a * |y|) * C)
    (hi : Integrable (edge f)) :
    (∫ t, edge f t) = (2 : ℂ) • f 0 := by
  have hl := horizontal_limit hd ha hp hf (s := -1) (Or.inr rfl)
  have hr := horizontal_limit hd ha hp hf (s := 1) (Or.inl rfl)
  simp only [neg_one_mul, one_mul, ofReal_neg, ofReal_one, neg_smul] at hl hr
  have hv := (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot
    tendsto_id).const_smul I
  have he := tendsto_nhds_unique hv ((hr.sub hl).congr (fun R => (rectangle hd R).symm))
  apply smul_right_injective (M := E) I_ne_zero
  dsimp only
  rw [he, sub_neg_eq_add, ← add_smul, ← mul_smul]
  congr 1
  ring

end Strip

def twisted (z : ℂ) := exp (I * θ * z) • orbit A X z

lemma twisted_diff : Differentiable ℂ (twisted A X θ) := by
  unfold twisted
  exact (show Differentiable ℂ (fun z : ℂ => exp (I * θ * z)) by fun_prop).smul (orbit_diff A X)

lemma twisted_zero : twisted A X θ 0 = X := by
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  simp [twisted, orbit, cpow, NormedSpace.exp_zero]

lemma twisted_bound : ∃ C : ℝ, ∀ x y : ℝ, x ∈ Icc (-(1/2)) (1/2) →
    ‖twisted A X θ (x + y * I)‖ ≤ Real.exp (|θ| * |y|) * C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := -(1/2 : ℝ)) (b := 1/2)).exists_bound_of_continuousOn
    ((orbit_diff A X).continuous.comp continuous_ofReal).continuousOn
  refine ⟨C, fun x y hx => ?_⟩
  unfold twisted
  rw [norm_smul, norm_exp, add_comm (x : ℂ), mul_comm (y : ℂ), orbit_add]
  refine mul_le_mul ?_ ((orbit_norm A (orbit A X x) y).trans (hC x hx))
    (norm_nonneg _) (Real.exp_pos _).le
  rw [Real.exp_le_exp, ← abs_mul]
  simpa [mul_re, mul_im] using neg_le_abs (θ*y)

lemma orbit_linear (Y : H →L[ℂ] H) (c z : ℂ) :
    orbit A (X + c • Y) z = orbit A X z + c • orbit A Y z := by
  simp only [orbit, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]

lemma lhs_orbit : lhs A X θ =
    orbit A X (-(1/2)) + exp (I*θ) • orbit A X (1/2) := by
  simp only [lhs, orbit, neg_neg]

lemma edge_twisted : edge (twisted A X θ) =
    (2 * exp (-I*θ/2)) • kernel A (lhs A X θ) θ := by
  funext t
  rw [edge_eq, Pi.smul_apply]
  change _ = (2 * exp (-I*θ/2)) • ((FormEquation.Spec.weight θ t : ℂ) •
    orbit A (lhs A X θ) (I*t))
  rw [lhs_orbit, orbit_linear, ← orbit_add, ← orbit_add, mul_comm I (t : ℂ),
    add_comm ((t : ℂ)*I) (-(1/2)), add_comm ((t : ℂ)*I) (1/2)]
  unfold twisted FormEquation.Spec.weight
  rw [add_comm (exp _ • _), smul_add, smul_add, smul_add]
  simp only [← mul_smul, ofReal_div, ofReal_mul, ofReal_ofNat, ofReal_exp, ofReal_neg]
  congr 1
  · congr 1
    rw [show I * (θ : ℂ) * (-(1/2) + t*I) = -I*θ/2 + -↑θ*↑t by
      linear_combination (θ : ℂ)*t * I_sq, exp_add]
    ring
  · congr 1
    rw [show I * (θ : ℂ) * (1/2 + t*I) = -I*θ/2 + -↑θ*↑t + I*θ by
      linear_combination (θ : ℂ)*t * I_sq, exp_add, exp_add]
    ring

lemma solution_lhs (hθ : |θ| < Real.pi) : solution A (lhs A X θ) θ = X := by
  obtain ⟨C,hC⟩ := twisted_bound A X θ
  have h := strip_formula (twisted_diff A X θ) (abs_nonneg θ) hθ hC (by
    rw [edge_twisted]
    exact (kernel_integrable A (lhs A X θ) θ hθ).smul _)
  rw [edge_twisted, twisted_zero] at h
  simp only [Pi.smul_apply, integral_smul, mul_smul] at h
  exact smul_right_injective (M := H →L[ℂ] H) (two_ne_zero' ℂ) h

lemma kernel_orbit (w : ℂ) (t : ℝ) :
    kernel A (orbit A X w) θ t = orbit A (kernel A X θ t) w := by
  change (FormEquation.Spec.weight θ t : ℂ) • orbit A (orbit A X w) (I*t) =
    orbit A ((FormEquation.Spec.weight θ t : ℂ) • orbit A X (I*t)) w
  rw [← orbit_add, add_comm, orbit_add]
  simp only [orbit, mul_smul_comm, smul_mul_assoc]

lemma solution_orbit (hθ : |θ| < Real.pi) (w : ℂ) :
    solution A (orbit A X w) θ = orbit A (solution A X θ) w := by
  have hi := kernel_integrable A X θ hθ
  unfold solution
  simp_rw [kernel_orbit]
  unfold orbit
  rw [integral_mul_const_of_integrable (hi.const_mul _), integral_const_mul_of_integrable hi,
    mul_smul_comm, smul_mul_assoc]

lemma solution_linear (hθ : |θ| < Real.pi) (Y : H →L[ℂ] H) (c : ℂ) :
    solution A (X + c • Y) θ = solution A X θ + c • solution A Y θ := by
  have hk (t : ℝ) : kernel A (X + c • Y) θ t = kernel A X θ t + c • kernel A Y θ t := by
    change (FormEquation.Spec.weight θ t : ℂ) • orbit A (X + c • Y) (I*t) = _
    rw [orbit_linear, smul_add, smul_comm _ c]
    rfl
  unfold solution
  simp_rw [hk]
  have hi : Integrable (fun t => c • kernel A Y θ t) := (kernel_integrable A Y θ hθ).smul c
  rw [integral_add (kernel_integrable A X θ hθ) hi, integral_smul, smul_add, smul_comm _ c]

/-- Commutation with the orbit turns the left inverse into a right inverse. -/
lemma lhs_solution (hθ : |θ| < Real.pi) : lhs A (solution A X θ) θ = X := by
  conv_rhs => rw [← solution_lhs A X θ hθ]
  rw [lhs_orbit, lhs_orbit, solution_linear _ _ _ hθ, solution_orbit _ _ _ hθ,
    solution_orbit _ _ _ hθ]

theorem stripIntegral : Spec.stripIntegral.{u} := by
  intro K _ _ _ B T φ _ hφ
  refine ⟨kernel_integrable B T φ hφ, fun Y => ⟨?_, ?_⟩⟩
  · intro h
    rw [h, solution_lhs _ _ _ hφ]
  · intro h
    rw [h, lhs_solution _ _ _ hφ]

end IndexGeometry.AN10.StripIntegral
