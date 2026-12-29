import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.FarK
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C05_BESSEL_K_INTEGRAL
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C03_BESSEL_SECOND
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C01_GAMMA
import Mathlib.Analysis.Calculus.MeanValue

open MeasureTheory Set Filter Complex
open scoped Real Topology
noncomputable section
namespace JointExpansions.AN14.Far

abbrev coefficientA := AN14.farA

def base (w : ℂ) (s : ℝ) := 1 + (s : ℂ) * w

lemma cut {w : ℂ} (hw : w ∈ slitPlane) {s : ℝ} (hs : 0 ≤ s) :
    base w s ∈ slitPlane := by
  rcases hs.eq_or_lt with rfl | h
  · simp [base]
  rcases hw with hw|hw
  · left
    simp [base]
    positivity
  · right
    simp [base, h.ne', hw]

lemma lower {w : ℂ} {c s : ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    (hw : c * ‖w‖ ≤ ‖w‖ + w.re) (hs : 0 ≤ s) :
    c/2 ≤ ‖base w s‖ := by
  have h := re_le_norm (base w s)
  simp [base] at h
  have ht := norm_sub_le (base w s) 1
  rw [show base w s - 1 = (s : ℂ)*w by unfold base; ring, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hs, norm_one] at ht
  change 1 + s * w.re ≤ ‖base w s‖ at h
  nlinarith [mul_le_mul_of_nonneg_left hw hs, mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hc'), norm_nonneg (base w s)]

def D (c L m : ℝ) (k : ℕ) := (c/2)^(-m) + (L+1)^k

lemma power_bound {w : ℂ} {s c L m b : ℝ} {k : ℕ}
    (hc : 0 < c) (hc' : c ≤ 1) (hw : c * ‖w‖ ≤ ‖w‖ + w.re)
    (hl : ‖w‖ ≤ L) (hm : 0 ≤ m) (hb : -m ≤ b) (hk : b ≤ k) (hs : 0 ≤ s) :
    ‖base w s ^ (b : ℂ)‖ ≤ D c L m k * (s+2)^k := by
  have hL := (norm_nonneg w).trans hl
  rw [norm_cpow_real, D, add_mul]
  have lo := lower hc hc' hw hs
  rcases le_total ‖base w s‖ 1 with h|h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact ((Real.rpow_le_rpow_of_exponent_ge (by linarith) h hb).trans
      (Real.rpow_le_rpow_of_nonpos (by linarith) lo (by linarith))).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith)))
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [← mul_pow]
    apply (Real.rpow_le_rpow_of_exponent_le h hk).trans
    rw [Real.rpow_natCast]
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply (norm_add_le _ _).trans
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs]
    nlinarith

def W (b s : ℝ) : ℂ := ↑(Real.exp (-s)) * (s : ℂ)^(b : ℂ)
def F (b : ℝ) (w : ℂ) (s : ℝ) := W b s * base w s ^ (b : ℂ)
def G (b : ℝ) (w : ℂ) (s : ℝ) :=
  W b s * ((b : ℂ) * base w s ^ (↑(b-1 : ℝ) : ℂ) * s)

lemma weight_norm (b : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ‖W b s‖ = s^b * Real.exp (-s) := by
  rw [W, norm_mul, norm_cpow_real, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hs, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]

lemma weight_int {b : ℝ} (hb : -1 < b) (k : ℕ) :
    IntegrableOn (fun s => ‖W b s‖ * (s+2)^k) (Ioi 0) := by
  refine (Laplace.weight 1 b one_pos hb k).congr_fun ?_ measurableSet_Ioi
  intro s hs
  simp [weight_norm b (le_of_lt hs)]

lemma margin {w : ℂ} (hw : w ∈ slitPlane) : 0 < ‖w‖ + w.re := by
  rcases hw with h|h
  · exact add_pos_of_nonneg_of_pos (norm_nonneg _) h
  have e := normSq_eq_norm_sq w
  rw [normSq_apply] at e
  nlinarith [sq_pos_of_ne_zero h, norm_nonneg w]

lemma diff {b : ℝ} (hb : -1 < b) {w : ℂ} (hw : w ∈ slitPlane) :
    IntegrableOn (F b w) (Ioi 0) ∧
    DifferentiableAt ℂ (fun v => ∫ s in Ioi (0:ℝ), F b v s) w := by
  let c := min 1 ((‖w‖ + w.re) / (‖w‖+1))
  have hc : 0 < c := lt_min one_pos (div_pos (margin hw) (by positivity))
  have hc' : c ≤ 1 := min_le_left _ _
  have ht : c * ‖w‖ < ‖w‖ + w.re := by
    have := (le_div_iff₀ (by positivity : 0 < ‖w‖+1)).mp
      (show c ≤ (‖w‖ + w.re) / (‖w‖+1) from min_le_right _ _)
    linarith
  let L := ‖w‖+1
  have hL : ‖w‖ < L := by unfold L; linarith
  have hs : {v : ℂ | v ∈ slitPlane ∧ c * ‖v‖ < ‖v‖ + v.re ∧ ‖v‖ < L} ∈ 𝓝 w :=
    inter_mem (isOpen_slitPlane.mem_nhds hw)
      (inter_mem ((isOpen_lt (continuous_const.mul continuous_norm) (continuous_norm.add continuous_re)).mem_nhds ht)
        ((isOpen_lt continuous_norm continuous_const).mem_nhds hL))
  obtain ⟨k,hk⟩ := exists_nat_gt b
  let d := D c L 2 k
  have hi : IntegrableOn (F b w) (Ioi 0) := by
    refine ((weight_int hb k).mul_const d).mono' (by unfold F W base; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs'
    rw [F, norm_mul, mul_right_comm _ _ d, mul_assoc]
    exact mul_le_mul_of_nonneg_left (power_bound hc hc' ht.le hL.le (by norm_num : (0:ℝ) ≤ 2)
      (by linarith) hk.le (le_of_lt hs')) (norm_nonneg (W b s))
  refine ⟨hi, (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F b)
    (F' := G b) hs (.of_forall fun v => by unfold F W base; fun_prop) hi
    (by unfold G W base; fun_prop) ?_ ((weight_int hb (k+1)).mul_const (‖(b:ℂ)‖*d)) ?_).2.differentiableAt⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs'
    rintro v ⟨_,hv,hl⟩
    change 0 < s at hs'
    simp only [G, norm_mul, pow_succ, Complex.norm_real, Real.norm_of_nonneg hs'.le]
    calc
      _ ≤ ‖W b s‖ * (‖b‖ * (d * (s+2)^k) * (s+2)) := by
        have hp := power_bound (b := b-1) (k := k) hc hc' hv.le hl.le (by norm_num : (0:ℝ) ≤ 2) (by linarith) (by linarith) hs'.le
        exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hp (norm_nonneg b)) (by linarith) hs'.le (by exact mul_nonneg (norm_nonneg b) ((norm_nonneg _).trans hp))) (norm_nonneg (W b s))
      _ = _ := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs'
    intro v hv
    unfold F G base
    push_cast
    simpa using ((((hasDerivAt_id' v).const_mul (s:ℂ)).const_add 1).cpow_const
      (c := (b:ℂ)) (cut hv.1 (le_of_lt hs'))).const_mul (W b s)

def argW (z : ℂ) := (2*z)⁻¹
lemma argW_cut {z : ℂ} (hz : z ∈ slitPlane) : argW z ∈ slitPlane := by
  have hp : 0 < normSq (2*z) := normSq_pos.mpr (mul_ne_zero two_ne_zero (slitPlane_ne_zero hz))
  rcases hz with h|h
  · left
    rw [argW, inv_re]
    apply div_pos _ hp
    simpa using h
  · right
    rw [argW, inv_im]
    exact div_ne_zero (by simp [h]) hp.ne'

def rhs (μ : ℝ) (z : ℂ) :=
  ((π:ℂ)/(2*z))^(1/2:ℂ) * exp (-z) *
    ((∫ s in Ioi (0:ℝ), F (μ-1/2) (argW z) s) / Gamma (μ+1/2))

lemma positive_eq (μ x : ℝ) (hμ : 0 ≤ μ) (hx : 0 < x) :
    besselK μ x = rhs μ x := by
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have h := Laplace.scale μ 0 x hx
  rw [← Laplace.sol, ← (besselK_integrals.2.1 μ x (by simpa) (by simp; linarith)).2] at h
  have e : Laplace.B μ 0 x⁻¹ = F (μ-1/2) (argW x) := by
    ext1 s
    simp only [Laplace.B, F, W, base, argW, pow_zero, one_mul]
    push_cast
    rw [show (s:ℂ)* (x:ℂ)⁻¹ / 2 + 1 = 1 + s * (2*(x:ℂ))⁻¹ by field_simp; ring]
  rw [e] at h
  have sq : ((π:ℂ)/(2*(x:ℂ)))^(1/2:ℂ) = ↑(Real.sqrt (π/2)) / ↑(Real.sqrt x) := by
    rw [← ofReal_div, ← Real.sqrt_div (by positivity), Real.sqrt_eq_rpow,
      ofReal_cpow (by positivity)]
    push_cast
    rw [div_mul_eq_div_div]
  apply mul_left_cancel₀ (ofReal_ne_zero.mpr (show Real.sqrt x * Real.exp x ≠ 0 by positivity))
  rw [h, rhs, sq, exp_neg, ofReal_mul, ofReal_exp]
  have hh : (Real.sqrt x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hg : Gamma (μ+1/2 : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  field_simp

set_option maxHeartbeats 500000 in
lemma formula (ν : ℝ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselK ν z = rhs |ν| z := by
  have he : besselK ν z = besselK (↑|ν| : ℂ) z := by
    rcases le_total 0 ν with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h, ofReal_neg, second_even _ _ hz]
  rw [he]
  have hd : DifferentiableOn ℂ (rhs |ν|) slitPlane := by
    intro v hv
    have hn := slitPlane_ne_zero hv
    have ha : DifferentiableAt ℂ argW v := by unfold argW; fun_prop (disch := simp [hn])
    have hm : (π:ℂ)/(2*v) ∈ slitPlane := by
      rw [div_eq_mul_inv]
      rcases argW_cut hv with h|h
      · left
        simpa [argW, Real.pi_pos] using mul_pos Real.pi_pos h
      · right
        simp [← show argW v = (2*v)⁻¹ from rfl, Real.pi_ne_zero, h]
    have hq : DifferentiableAt ℂ (fun x : ℂ => (π:ℂ)/(2*x)) v := by
      fun_prop (disch := simp [hn])
    have hi := (diff (b := |ν|-1/2) (by linarith [abs_nonneg ν]) (argW_cut hv)).2.comp v ha
    exact (((hq.cpow_const (c := (1/2:ℂ)) hm).mul
      (differentiableAt_id.neg.cexp)).mul (hi.div_const _)).differentiableWithinAt
  have hk : DifferentiableOn ℂ (besselK (↑|ν| : ℂ)) slitPlane := by
    intro v hv
    exact ((second_joint (↑|ν|, v) hv).2.comp v (f := fun t : ℂ => ((↑|ν| : ℂ), t))
      (by fun_prop)).differentiableWithinAt
  refine (hk.analyticOnNhd isOpen_slitPlane).eqOn_of_preconnected_of_frequently_eq
    (hd.analyticOnNhd isOpen_slitPlane)
    (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected
    one_mem_slitPlane ?_ hz
  have ht : Tendsto ofReal (𝓝[>] (1:ℝ)) (𝓝[≠] (1:ℂ)) := by
    rw [← ofReal_one]
    exact continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      (fun x hx => ofReal_injective.ne (ne_of_gt hx))
  by_contra h
  obtain ⟨x,hx,hne⟩ := (eventually_mem_nhdsWithin.and (ht.eventually (not_frequently.mp h))).exists
  exact hne (positive_eq _ x (abs_nonneg _) (lt_trans zero_lt_one hx))

def bin (b : ℝ) : ℕ → ℂ
  | 0 => 1
  | n+1 => bin b n * (b-n) / (n+1:ℂ)

def T (b : ℝ) (v : ℂ) (k : ℕ) (t : ℂ) :=
  bin b k * (1+t)^((b:ℂ)-k) * (v-t)^k

def U (b : ℝ) (v : ℂ) (k : ℕ) (t : ℂ) :=
  (bin b k * ((b:ℂ)-k)) * (1+t)^((b:ℂ)-k-1) * (v-t)^k

lemma telescope (b : ℝ) (v : ℂ) (n : ℕ) {t : ℂ} (ht : 1+t ∈ slitPlane) :
    HasDerivAt (fun x => ∑ k ∈ Finset.range (n+1), T b v k x) (U b v n t) t := by
  have hp (k : ℕ) := ((hasDerivAt_id' t).const_add 1).cpow_const (c := (b:ℂ)-k) ht
  induction n with
  | zero =>
    simpa [T, U, bin] using hp 0
  | succ n ih =>
    simp only [Finset.sum_range_succ _ (n+1)]
    have h := ((hp (n+1)).const_mul (bin b (n+1))).fun_mul
      (((hasDerivAt_id' t).const_sub v).pow (n+1))
    convert ih.add h using 1
    · rfl
    simp only [Pi.pow_apply, U, bin, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel,
      show (b:ℂ) - (n+1:ℂ) = b-n-1 by ring]
    have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp
    ring

lemma taylor (b : ℝ) (n : ℕ) (v : ℂ) (B : ℝ)
    (h : ∀ t ∈ segment ℝ 0 v, 1+t ∈ slitPlane ∧ ‖(1+t)^((b:ℂ)-n-1)‖ ≤ B) :
    ‖(1+v)^(b:ℂ) - ∑ k ∈ Finset.range (n+1), bin b k * v^k‖ ≤
      ‖bin b n * ((b:ℂ)-n)‖ * B * ‖v‖^(n+1) := by
  have hu (t : ℂ) (ht : t ∈ segment ℝ 0 v) :
      ‖U b v n t‖ ≤ ‖bin b n * ((b:ℂ)-n)‖ * B * ‖v‖^n := by
    have hv : ‖v-t‖ ≤ ‖v‖ := by
      rw [segment_eq_image] at ht
      obtain ⟨r,hr,rfl⟩ := ht
      dsimp only
      rw [smul_zero, zero_add, show v - r • v = (1-r) • v by rw [sub_smul, one_smul]]
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hr.2)]
      exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hr.1)
    rw [U, norm_mul, norm_mul, norm_pow]
    have hh := (h t ht).2
    have hB := (norm_nonneg _).trans hh
    gcongr
  have he : (∑ k ∈ Finset.range (n+1), T b v k v) = (1+v)^(b:ℂ) := by
    rw [Finset.sum_range_succ']
    simp [T, bin]
  have ht := (convex_segment (0:ℂ) v).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (telescope b v n (h t ht).1).hasDerivWithinAt) hu
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [he, sub_zero] at ht
  simpa [T, pow_succ, mul_assoc] using ht

lemma moment (b : ℝ) (hb : -1 < b) (w : ℂ) (k : ℕ) :
    IntegrableOn (fun s : ℝ => W b s * (bin b k * ((s:ℂ)*w)^k)) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), W b s * (bin b k * ((s:ℂ)*w)^k)) =
      Gamma ((b:ℂ)+1+k) * (bin b k * w^k) := by
  have hp : 0 < ((b:ℂ)+1+k).re := by simp; linarith [(Nat.cast_nonneg (α := ℝ) k)]
  have he (s : ℝ) (hs : s ∈ Ioi (0:ℝ)) :
      W b s * (bin b k * ((s:ℂ)*w)^k) =
      (↑(Real.exp (-s)) * (s:ℂ)^((b:ℂ)+1+k-1)) * (bin b k * w^k) := by
    rw [show (b:ℂ)+1+k-1 = b+(k:ℂ) by ring, cpow_add _ _ (ofReal_ne_zero.mpr (ne_of_gt hs)),
      cpow_natCast, W, mul_pow]
    ring
  constructor
  · refine ((GammaIntegral_convergent hp).mul_const (bin b k * w^k)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using (he s hs).symm
  rw [Gamma_eq_integral hp, GammaIntegral, ← integral_mul_const]
  exact setIntegral_congr_fun measurableSet_Ioi he


lemma nextA (ν : ℝ) (k : ℕ) :
    (farA ν (k+1) : ℂ) = farA ν k *
      (4*(ν:ℂ)^2-(2*k+1)^2) / (8*(k+1:ℂ)) := by
  unfold farA
  rw [Finset.prod_range_succ, Nat.factorial_succ, pow_succ]
  push_cast
  simp only [div_eq_mul_inv, mul_inv]
  ring

lemma coefficient (ν : ℝ) (k : ℕ) :
    Gamma (↑(|ν|-1/2 : ℝ)+1+k) * bin (|ν|-1/2) k =
      (farA ν k : ℂ) * 2^k * Gamma (↑|ν|+1/2) := by
  induction k with
  | zero =>
    simp [bin, farA]
    congr 1
    ring
  | succ k ih =>
    have hp : 0 < ((↑(|ν|-1/2 : ℝ):ℂ)+1+k).re := by
      simp
      linarith [abs_nonneg ν, Nat.cast_nonneg (α := ℝ) k]
    have he : ((↑(|ν|-1/2 : ℝ) : ℂ)+1+k) * (↑(|ν|-1/2 : ℝ)-k) =
        (4*(ν:ℂ)^2-(2*k+1)^2)/4 := by
      have ha : (↑|ν| : ℂ)^2 = (ν:ℂ)^2 := by exact_mod_cast sq_abs ν
      push_cast
      linear_combination ha
    rw [Nat.cast_succ, ← add_assoc, Gamma_add_one _ (ne_of_apply_ne re (by simpa using hp.ne')),
      bin, nextA, pow_succ]
    calc
      _ = (Gamma (↑(|ν|-1/2 : ℝ)+1+k) * bin (|ν|-1/2) k) *
          (((↑(|ν|-1/2 : ℝ) : ℂ)+1+k) * (↑(|ν|-1/2 : ℝ)-k)) / (k+1:ℂ) := by ring
      _ = _ := by rw [ih, he]; simp only [div_eq_mul_inv, mul_inv]; ring

def poly (b : ℝ) (w : ℂ) (N : ℕ) (s : ℝ) :=
  W b s * ∑ k ∈ Finset.range N, bin b k * ((s:ℂ)*w)^k

lemma poly_int (ν : ℝ) (z : ℂ) (N : ℕ) :
    IntegrableOn (poly (|ν|-1/2) (argW z) N) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), poly (|ν|-1/2) (argW z) N s) =
      (∑ k ∈ Finset.range N, (farA ν k : ℂ)/z^k) * Gamma (↑|ν|+1/2) := by
  have hm := moment (|ν|-1/2) (by linarith [abs_nonneg ν]) (argW z)
  unfold poly
  simp_rw [Finset.mul_sum]
  constructor
  · exact integrable_finsetSum _ (fun k _ => (hm k).1)
  rw [integral_finsetSum _ (fun k _ => (hm k).1), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [(hm k).2, ← mul_assoc, coefficient, argW, inv_pow, mul_pow]
  have h2 : (2:ℂ)^k ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [mul_inv, ← mul_assoc]
  field_simp

lemma ray_estimate {w : ℂ} {c b s : ℝ} {k : ℕ} (n : ℕ)
    (hc : 0 < c) (hc' : c ≤ 1) (hw : c * ‖w‖ ≤ ‖w‖ + w.re)
    (hsw : w ∈ slitPlane) (hl : ‖w‖ ≤ 1)
    (hb : -1/2 ≤ b) (hk : b ≤ k) (hs : 0 < s) :
    ‖F b w s - poly b w (n+1) s‖ ≤
      (‖W b s‖ * (s+2)^(k+(n+1))) *
      (‖bin b n * ((b:ℂ)-n)‖ * D c 1 (n+2) k * ‖w‖^(n+1)) := by
  let d := D c 1 (n+2) k
  have h (t : ℂ) (ht : t ∈ segment ℝ 0 ((s:ℂ)*w)) :
      1+t ∈ slitPlane ∧ ‖(1+t)^((b:ℂ)-n-1)‖ ≤ d * (s+2)^k := by
    rw [segment_eq_image] at ht
    obtain ⟨r,hr,rfl⟩ := ht
    simp only [smul_zero, zero_add, real_smul, ← mul_assoc, ← ofReal_mul]
    have hrs := mul_nonneg hr.1 hs.le
    refine ⟨cut hsw hrs, ?_⟩
    have hh := power_bound (b := b-n-1) (m := n+2) (k := k)
      hc hc' hw hl (by positivity) (by linarith) (by linarith [(Nat.cast_nonneg (α := ℝ) n)]) hrs
    push_cast at hh
    refine hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ k) ?_)
    · linarith [mul_le_of_le_one_left hs.le hr.2]
    · unfold D
      positivity
  rw [F, poly, ← mul_sub, norm_mul]
  apply (mul_le_mul_of_nonneg_left (taylor b n _ _ h) (norm_nonneg (W b s))).trans
  rw [norm_mul (s:ℂ), Complex.norm_real, Real.norm_of_nonneg hs.le, mul_pow, pow_add (s+2) k]
  have hd : 0 ≤ d := by unfold d D; positivity
  calc
    _ ≤ ‖W b s‖ * (‖bin b n * ((b:ℂ)-n)‖ * (d * (s+2)^k) *
        ((s+2)^(n+1) * ‖w‖^(n+1))) := by gcongr; linarith
    _ = _ := by unfold d; ring


def env (k m : ℕ) (s : ℝ) :=
  ‖W (-1/2) s‖ * (s+2)^m + ‖W k s‖ * (s+2)^m

lemma env_int (k m : ℕ) : IntegrableOn (env k m) (Ioi 0) :=
  (weight_int (by norm_num : (-1:ℝ) < -1/2) m).add
    (weight_int (by linarith [Nat.cast_nonneg (α := ℝ) k] : (-1:ℝ) < k) m)

lemma env_bound {b s : ℝ} {k : ℕ} (m : ℕ) (hb : -1/2 ≤ b) (hk : b ≤ k) (hs : 0 < s) :
    ‖W b s‖ * (s+2)^m ≤ env k m s := by
  rw [env, ← add_mul, weight_norm _ hs.le, weight_norm _ hs.le, weight_norm _ hs.le, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rcases le_total s 1 with h|h
  · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_ge hs h hb) (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity) (Real.rpow_le_rpow_of_exponent_le h hk)

def rem (ν : ℝ) (z : ℂ) (N : ℕ) :=
  (∫ s in Ioi (0:ℝ), (F (|ν|-1/2) (argW z) s - poly (|ν|-1/2) (argW z) N s)) /
    Gamma (↑|ν|+1/2)

lemma rem_eq (ν : ℝ) {z : ℂ} (hz : z ∈ slitPlane) (N : ℕ) :
    besselK ν z = ((π:ℂ)/(2*z))^(1/2:ℂ) * exp (-z) *
      ((∑ k ∈ Finset.range N, (farA ν k : ℂ) / z^k) + rem ν z N) := by
  have hi := (diff (b := |ν|-1/2) (by linarith [abs_nonneg ν]) (argW_cut hz)).1
  have hg : Gamma (↑|ν|+1/2) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith [abs_nonneg ν])
  rw [formula ν hz, rhs, rem, integral_sub hi (poly_int ν z N).1, (poly_int ν z N).2,
    sub_div, mul_div_cancel_right₀ _ hg, add_sub_cancel]

def factor (n : ℕ) (ν : ℝ) : ℂ :=
  (bin (|ν|-1/2) n * ((↑(|ν|-1/2 : ℝ):ℂ)-n)) / Gamma (↑|ν|+1/2)

lemma cont_factor (n : ℕ) : Continuous (factor n) := by
  have hb (k : ℕ) : Continuous (fun x : ℝ => bin x k) := by
    induction k with
    | zero => simp [bin, continuous_const]
    | succ k ih =>
      simp only [bin]
      exact (ih.mul (continuous_ofReal.sub continuous_const)).div_const _
  have hg : Continuous (fun ν : ℝ => Gamma (↑|ν|+1/2)) := by
    refine continuous_iff_continuousAt.mpr fun ν => ?_
    exact ((Gamma_halfPlane (↑|ν|+1/2) (by simp; linarith [abs_nonneg ν])).2.1.continuousAt.comp
      (f := fun x : ℝ => (↑|x|:ℂ)+1/2) (by fun_prop))
  exact (((hb n).comp (show Continuous (fun x : ℝ => |x|-1/2) by fun_prop)).mul
    (by fun_prop)).div hg (fun ν => Gamma_ne_zero_of_re_pos (by simp; linarith [abs_nonneg ν]))


lemma rem_bound (ν : ℝ) {z : ℂ} (hz : z ∈ slitPlane) {c : ℝ} {k : ℕ} (n : ℕ)
    (hc : 0 < c) (hc' : c ≤ 1) (hw : c * ‖argW z‖ ≤ ‖argW z‖ + (argW z).re)
    (hl : ‖argW z‖ ≤ 1) (hk : |ν|-1/2 ≤ k) :
    ‖rem ν z (n+1)‖ ≤ (∫ s in Ioi (0:ℝ), env k (k+(n+1)) s) *
      (‖factor n ν‖ * D c 1 (n+2) k * ‖argW z‖^(n+1)) := by
  let b := |ν|-1/2
  let M := ‖bin b n * ((b:ℂ)-n)‖ * D c 1 (n+2) k * ‖argW z‖^(n+1)
  have hM : 0 ≤ M := by unfold M D; positivity
  rw [rem, norm_div]
  refine (div_le_div_of_nonneg_right (norm_integral_le_of_norm_le
    ((env_int k (k+(n+1))).mul_const M) ?_) (norm_nonneg _)).trans (le_of_eq ?_)
  swap
  · rw [integral_mul_const, factor, norm_div]
    unfold M b
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hb : -1/2 ≤ |ν|-1/2 := by linarith [abs_nonneg ν]
    exact (ray_estimate n hc hc' hw (argW_cut hz) hl hb hk hs).trans
      (mul_le_mul_of_nonneg_right (env_bound _ hb hk hs) hM)

lemma sector {δ : ℝ} (hδ : 0 < δ) (hd : δ < π) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ z : ℂ, 1 ≤ ‖z‖ → |z.arg| ≤ π - δ →
      z ∈ slitPlane ∧ ‖argW z‖ ≤ 1 ∧ c * ‖argW z‖ ≤ ‖argW z‖ + (argW z).re := by
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ π - δ by linarith)
    (le_refl π) (by linarith)
  rw [Real.cos_pi] at h
  refine ⟨min 1 (1+Real.cos (π-δ)), lt_min one_pos (by linarith), min_le_left _ _, ?_⟩
  intro z hz ha
  have hn : z.arg ≠ π := by linarith [le_abs_self z.arg]
  have hs := mem_slitPlane_iff_arg.mpr (show z.arg ≠ π ∧ z ≠ 0 from
    ⟨hn, norm_pos_iff.mp (by linarith)⟩)
  refine ⟨hs, ?_, ?_⟩
  · rw [argW, norm_inv, norm_mul, Complex.norm_two]
    exact inv_le_one_of_one_le₀ (by linarith)
  have he : (argW z).arg = -z.arg := by
    rw [argW, arg_inv, ← ofReal_ofNat, arg_real_mul _ (by norm_num), ite_eq_right hn]
  have hh := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ha
  rw [Real.cos_abs] at hh
  rw [← norm_mul_cos_arg (argW z), he, Real.cos_neg]
  exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans
    (add_le_add_right hh 1)) (norm_nonneg _)).trans_eq (by ring)

end JointExpansions.AN14.Far

namespace JointExpansions.AN14
open Far

theorem besselK_far : Specs.besselK_far := by
  intro a b δ hδ hd N hN
  obtain ⟨c,hc,hc',hsec⟩ := sector hδ hd
  cases N with
  | zero => omega
  | succ n =>
    obtain ⟨k,hk⟩ := exists_nat_gt (|a|+|b|)
    obtain ⟨B,hB⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
      (cont_factor n).continuousOn
    let E := ∫ s in Ioi (0:ℝ), env k (k+(n+1)) s
    let d := D c 1 (n+2) k
    have hdp : 0 < d := by unfold d D; positivity
    refine ⟨|E| * (|B| * d) + 1, 1, by positivity, one_pos, ?_⟩
    intro ν hν z hz ha
    obtain ⟨hs,hl,hw⟩ := hsec z hz ha
    refine ⟨rem ν z (n+1), ?_, rem_eq ν hs _⟩
    have hv : |ν| - 1/2 ≤ k := by
      have : |ν| ≤ |a|+|b| := abs_le.mpr
        ⟨by linarith [hν.1, neg_le_abs a, abs_nonneg b],
          by linarith [hν.2, le_abs_self b, abs_nonneg a]⟩
      linarith
    have hw' : ‖argW z‖ ≤ ‖z‖⁻¹ := by
      rw [argW, norm_inv, norm_mul, Complex.norm_two]
      rw [← one_div, ← one_div (‖z‖)]
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    apply (rem_bound ν hs n hc hc' hw hl hv).trans
    calc
      E * (‖factor n ν‖ * d * ‖argW z‖^(n+1)) ≤
          |E| * (|B| * d * (‖z‖⁻¹)^(n+1)) := by
            have hb := (hB ν hν).trans (le_abs_self B)
            have he := le_abs_self E
            gcongr
      _ ≤ _ := by
        rw [inv_pow, ← mul_assoc, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end JointExpansions.AN14

