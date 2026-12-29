import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.AirySector
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C05_AIRY
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C05_AIRY_ASYMPTOTICS
import Batteries.Tactic.OpenPrivate

noncomputable section
open Complex Filter Topology
open scoped Real
namespace JointExpansions.AN15.Airy
open private rotated_deriv from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C05_AIRY

private abbrev P := exp (I * π / 6)
private abbrev M₀ := exp (-I * π / 6)
private abbrev X (r : ℝ) : ℂ := 2 * (r : ℂ) ^ (3/2 : ℂ) / 3
private abbrev Q (r : ℝ) : ℂ := (r : ℂ) ^ (1/4 : ℂ)
private abbrev T (r : ℝ) : ℂ := X r + π / 4
private abbrev S : ℂ := Real.sqrt π

private lemma op : omega = I * P := by
  unfold omega P
  conv => rhs; lhs; rw [← exp_pi_div_two_mul_I]
  rw [← exp_add]
  congr 1
  ring

private lemma om : omega ^ 2 = -I * M₀ := by
  rw [← conj_omega, op]
  unfold P M₀
  simp only [map_mul, conj_I, ← exp_conj, map_div₀, map_ofNat, conj_ofReal]

private lemma rotations (z : ℂ) :
    Ai z = -I * (P * Ai (omega * z)) + I * (M₀ * Ai (omega^2 * z)) ∧
    deriv Ai z = -I * (P * (deriv Ai (omega * z) * omega)) +
      I * (M₀ * (deriv Ai (omega^2 * z) * omega^2)) ∧
    deriv Bi z = M₀ * (deriv Ai (omega^2 * z) * omega^2) +
      P * (deriv Ai (omega * z) * omega) := by
  have h (w : ℂ) : Ai w = -I * (P * Ai (omega * w)) + I * (M₀ * Ai (omega^2 * w)) := by
    have e := Ai_rotation w
    rw [om, op] at e ⊢
    linear_combination e
  refine ⟨h z, ?_, ((rotated_deriv M₀ (omega^2) z).add (rotated_deriv P omega z)).deriv⟩
  have d := ((rotated_deriv P omega z).const_mul (-I)).add
    ((rotated_deriv M₀ (omega^2) z).const_mul I)
  conv => lhs; arg 1; rw [funext h]
  exact d.deriv

private def Sector (C R : ℝ) : Prop :=
  ∀ z : ℂ, |z.arg| ≤ π - π/3 → R ≤ ‖z‖ →
    ∃ e d : ℂ, ‖e‖ ≤ C * ‖z‖ ^ (-(3/2) : ℝ) ∧ ‖d‖ ≤ C * ‖z‖ ^ (-(3/2) : ℝ) ∧
      Ai z = z ^ (-(1/4) : ℂ) / (2 * S) * exp (-2 * z ^ (3/2 : ℂ) / 3) * (1 + e) ∧
      deriv Ai z = -z ^ (1/4 : ℂ) / (2 * S) * exp (-2 * z ^ (3/2 : ℂ) / 3) * (1 + d)

private lemma ray_est {C R r : ℝ} (hs : Sector C R) (hr : 0 < r) (hr' : R ≤ r)
    (z a c t u v w : ℂ) (hz : z = exp t * r) (ht : t.re = 0)
    (ha : |t.im| ≤ π - π/3)
    (hu : a * exp (-t/4) = u) (hv : a*c * exp (t/4) = v)
    (hw : exp (t*3/2) = w) :
    ∃ e d : ℂ, ‖e‖ ≤ C * r ^ (-(3/2) : ℝ) ∧ ‖d‖ ≤ C * r ^ (-(3/2) : ℝ) ∧
      a * Ai z = (Q r)⁻¹ / (2*S) * (u * exp (-X r*w)) * (1+e) ∧
      a * (deriv Ai z * c) = -Q r / (2*S) * (v * exp (-X r*w)) * (1+d) := by
  have hn : ‖z‖ = r := by rw [hz, norm_mul, norm_exp, ht, Real.exp_zero, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hl : log z = t + log r := by
    have he : z = exp (t + log r) := by rw [exp_add, exp_log (by exact_mod_cast hr.ne'), hz]
    rw [he, ← ofReal_log hr.le]
    apply log_exp <;> simp only [add_im, ofReal_im, add_zero] <;>
      linarith [(abs_le.mp ha).1, (abs_le.mp ha).2, Real.pi_pos]
  have argz : |arg z| ≤ π - π/3 := by
    rw [← log_im, hl, ← ofReal_log hr.le, add_im, ofReal_im, add_zero]
    exact ha
  have pow (b : ℂ) : z ^ b = (r : ℂ) ^ b * exp (t*b) := by
    rw [cpow_def_of_ne_zero (norm_pos_iff.mp (hn.symm ▸ hr : 0 < ‖z‖)),
      cpow_def_of_ne_zero (by exact_mod_cast hr.ne' : (r : ℂ) ≠ 0), hl, add_mul, exp_add, mul_comm]
  have h := hs z argz (hn.symm ▸ hr')
  rw [hn] at h
  obtain ⟨e,d,he,hd,hf,hg⟩ := h
  have ex : exp (-2 * z ^ (3/2 : ℂ) / 3) = exp (-X r*w) := by
    rw [pow, show t*(3/2) = t*3/2 by ring, hw]
    unfold X
    congr 1
    ring
  refine ⟨e,d,he,hd,?_,?_⟩
  · rw [hf, ex, pow, cpow_neg, show t * -(1/4) = -t/4 by ring, ← hu]
    unfold Q
    ring
  · rw [hg, ex, pow, show t * (1/4) = t/4 by ring, ← hv]
    unfold Q
    ring

private lemma avg {b : ℝ} {e d : ℂ} (he : ‖e‖ ≤ b) (hd : ‖d‖ ≤ b)
    (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖(u*e + v*d)/2‖ ≤ b := by
  rw [norm_div, norm_ofNat]
  have h := norm_add_le (u*e) (v*d)
  rw [norm_mul, norm_mul, hu, hv] at h
  linarith

private lemma om_exp : omega^2 = exp (-(2*π*I/3)) := by
  rw [← conj_omega]
  unfold omega
  rw [← exp_conj]
  simp only [map_div₀, map_mul, map_ofNat, conj_ofReal, conj_I]
  congr 1
  ring

private lemma op_exp : omega = exp (2*π*I/3) := rfl

private lemma sn : S ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'

private lemma qn {r : ℝ} (hr : 0 < r) : Q r ≠ 0 :=
  cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast hr.ne'))

set_option maxHeartbeats 2000000 in
private lemma axes : Expected.connection := by
  obtain ⟨C,R,hC,hR,hs⟩ := Ai_sector (π/3) (by positivity) (by linarith [Real.pi_pos])
  refine ⟨C,R,hC,hR,?_⟩
  intro r hr'
  have hr := hR.trans_le hr'
  have rays := ray_est (C := C) (R := R) hs hr hr'
  obtain ⟨e0,d0,he0,hd0,f0,g0⟩ := rays (omega * (-r)) P omega (-π/3*I)
    (exp (π/4*I)) (exp (3*π/4*I)) (-I)
    (by rw [op_exp, mul_neg, ← neg_mul, ← exp_sub_pi_mul_I]; congr 2; ring)
    (by simp)
    (by simp; apply abs_le.mpr; constructor <;> linarith [Real.pi_pos])
    (by unfold P; rw [← exp_add]; congr 1; ring)
    (by unfold P; rw [op_exp, ← exp_add, ← exp_add]; congr 1; ring)
    (by rw [← exp_neg_pi_div_two_mul_I]; congr 1; ring)
  obtain ⟨e1,d1,he1,hd1,f1,g1⟩ := rays ((omega^2) * (-r)) M₀ (omega^2) (π/3*I)
    (exp (-π/4*I)) (exp (-3*π/4*I)) I
    (by rw [om_exp, mul_neg, ← neg_mul, ← exp_add_pi_mul_I]; congr 2; ring)
    (by simp)
    (by simp; apply abs_le.mpr; constructor <;> linarith [Real.pi_pos])
    (by unfold M₀; rw [← exp_add]; congr 1; ring)
    (by unfold M₀; rw [om_exp, ← exp_add, ← exp_add]; congr 1; ring)
    (by refine Eq.trans ?_ exp_pi_div_two_mul_I; congr 1; ring)
  obtain ⟨e2,d2,he2,hd2,f2,g2⟩ := rays (omega * r) P omega ((2*π*I/3))
    1 (-1) (-1)
    (by rw [op_exp])
    (by simp)
    (by simp; apply abs_le.mpr; constructor <;> linarith [Real.pi_pos])
    (by unfold P; rw [← exp_add, ← exp_zero]; congr 1; ring)
    (by unfold P; rw [op_exp, ← exp_add, ← exp_add, ← exp_pi_mul_I]; congr 1; ring)
    (by rw [← exp_pi_mul_I]; congr 1; ring)
  obtain ⟨e3,d3,he3,hd3,f3,g3⟩ := rays ((omega^2) * r) M₀ (omega^2) (-(2*π*I/3))
    1 (-1) (-1)
    (by rw [om_exp])
    (by simp)
    (by simp; apply abs_le.mpr; constructor <;> linarith [Real.pi_pos])
    (by unfold M₀; rw [← exp_add, ← exp_zero]; congr 1; ring)
    (by unfold M₀; rw [om_exp, ← exp_add, ← exp_add, ← exp_neg_pi_mul_I]; congr 1; ring)
    (by rw [← exp_neg_pi_mul_I]; congr 1; ring)
  let U := exp (T r * I)
  let V := exp (-T r * I)
  have ti : (T r).im = 0 := by
    have h := ofReal_cpow hr.le (3/2)
    push_cast at h
    unfold T X
    rw [← h]
    simp
  have nu : ‖U‖ = 1 := by simp [U, norm_exp, ti]
  have nv : ‖V‖ = 1 := by unfold V; rw [neg_mul, exp_neg, norm_inv, nu, inv_one]
  rw [← exp_add, show (π:ℂ)/4*I + -X r * -I = T r * I by unfold T; ring] at f0
  rw [← exp_add, show -(π:ℂ)/4*I + -X r * I = -T r * I by unfold T; ring] at f1
  rw [← exp_add, show 3*(π:ℂ)/4*I + -X r * -I = π/2*I + T r * I by unfold T; ring,
    exp_add, exp_pi_div_two_mul_I] at g0
  rw [← exp_add, show -3*(π:ℂ)/4*I + -X r * I = -π/2*I + -T r * I by unfold T; ring,
    exp_add, exp_neg_pi_div_two_mul_I] at g1
  have hp := sn
  have hq := qn hr
  obtain ⟨A,D,B⟩ := rotations (-r)
  simp only [neg_mul_neg, mul_one, one_mul] at f2 f3 g2 g3
  dsimp only
  rw [cpow_neg]
  refine ⟨?_,?_,?_,?_,(e2+e3)/2,(d2+d3)/2,?_,?_,?_,?_⟩
  · rw [A, f0, f1, sin]
    refine le_of_eq_of_le ?_ (avg he0 he1 (-I*U) (I*V) (by simp [nu]) (by simp [nv]))
    apply congrArg norm
    change S * Q r * (-I * ((Q r)⁻¹ / (2*S) * U * (1+e0)) +
      I * ((Q r)⁻¹ / (2*S) * V * (1+e1))) - (V-U)*I/2 = _
    field_simp
    ring
  · rw [D,g0,g1,cos]
    refine le_of_eq_of_le ?_ (avg hd0 hd1 (-U) (-V) (by simp [nu]) (by simp [nv]))
    apply congrArg norm
    change S * (Q r)⁻¹ * (-I * (-Q r / (2*S) * (I*U) * (1+d0)) +
      I * (-Q r / (2*S) * (-I*V) * (1+d1))) + (U+V)/2 = _
    field_simp
    ring_nf
    simp [I_sq]
    ring
  · unfold Bi
    rw [f1,f0,cos]
    refine le_of_eq_of_le ?_ (avg he0 he1 U V nu nv)
    apply congrArg norm
    change S * Q r * ((Q r)⁻¹ / (2*S) * V * (1+e1) +
      (Q r)⁻¹ / (2*S) * U * (1+e0)) - (U+V)/2 = _
    field_simp
    ring
  · rw [B,g1,g0,sin]
    refine le_of_eq_of_le ?_ (avg hd0 hd1 (-I*U) (I*V) (by simp [nu]) (by simp [nv]))
    apply congrArg norm
    change S * (Q r)⁻¹ * (-Q r / (2*S) * (-I*V) * (1+d1) +
      -Q r / (2*S) * (I*U) * (1+d0)) - (V-U)*I/2 = _
    field_simp
    ring
  · simpa using avg he2 he3 1 1 (by simp) (by simp)
  · simpa using avg hd2 hd3 1 1 (by simp) (by simp)
  · unfold Bi
    rw [f3,f2]
    unfold X Q S
    ring
  · rw [(rotations r).2.2,g3,g2]
    unfold X Q S
    ring

private def W (z : ℂ) := Ai z * deriv Bi z - deriv Ai z * Bi z

private lemma W_const (z y : ℂ) : W z = W y := by
  have a := canonicalAi.1
  have b := canonicalBi.1
  have h (x : ℂ) : HasDerivAt W 0 x := by
    have d := (((a x).hasDerivAt.mul (b.deriv x).hasDerivAt).sub
      ((a.deriv x).hasDerivAt.mul (b x).hasDerivAt))
    rw [canonicalAi.2, canonicalBi.2] at d
    convert d using 1
    · rfl
    ring
  exact is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) z y

private lemma small {C R : ℝ} {e : ℝ → ℂ}
    (h : ∀ r ≥ R, ‖e r‖ ≤ C * r ^ (-(3/2) : ℝ)) :
    Tendsto (fun r => 1 + e r) atTop (𝓝 1) := by
  have t : Tendsto e atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun r => norm_nonneg (e r))
      (eventually_atTop.2 ⟨R,h⟩)
    simpa using (tendsto_rpow_neg_atTop (show (0:ℝ) < 3/2 by norm_num)).const_mul C
  simpa using t.const_add 1

private lemma W_value (z : ℂ) : W z = 1 / π := by
  obtain ⟨C,R,_,hR,hs⟩ := Ai_sector (π/3) (by positivity) (by linarith [Real.pi_pos])
  obtain ⟨B,L,_,_,hb⟩ := axes
  have estimates (r : ℝ) (h : max R L ≤ r) :
      ∃ e d u v : ℂ, ‖e‖ ≤ C * r ^ (-(3/2) : ℝ) ∧ ‖d‖ ≤ C * r ^ (-(3/2) : ℝ) ∧
        ‖u‖ ≤ B * r ^ (-(3/2) : ℝ) ∧ ‖v‖ ≤ B * r ^ (-(3/2) : ℝ) ∧
        W z = ((1+e)*(1+v) + (1+d)*(1+u)) / (2*S^2) := by
    obtain ⟨hr,hl⟩ := max_le_iff.mp h
    have pos := hR.trans_le hr
    have nr : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos pos]
    have a := hs r (by rw [arg_ofReal_of_nonneg pos.le, abs_zero]; linarith [Real.pi_pos])
      (nr.symm ▸ hr)
    rw [nr] at a
    obtain ⟨e,d,he,hd,f,g⟩ := a
    obtain ⟨u,v,hu,hv,i,j⟩ := (hb r hl).2.2.2.2
    refine ⟨e,d,u,v,he,hd,hu,hv,?_⟩
    rw [W_const z r, W, f,g,i,j,cpow_neg]
    have hp := sn
    have hq := qn pos
    have hex := exp_ne_zero (X r)
    rw [show -2 * (r:ℂ) ^ (3/2 : ℂ) / 3 = -X r by unfold X; ring, exp_neg]
    unfold X at *
    unfold S at *
    unfold Q at hq
    field_simp
    ring
  choose! e d u v he hd hu hv eq using estimates
  have lim := (((small he).mul (small hv)).add ((small hd).mul (small hu))).div_const (2*S^2)
  have hh : Tendsto (fun _ : ℝ => W z) atTop (𝓝 ((1*1+1*1 : ℂ)/(2*S^2))) :=
    lim.congr' (eventually_atTop.2 ⟨max R L, fun r h => (eq r h).symm⟩)
  have sq : S^2 = (π:ℂ) := by
    unfold S
    rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  rw [tendsto_nhds_unique tendsto_const_nhds hh, sq]
  ring

theorem asymptotics : Expected.asymptotics := ⟨Ai_sector, axes, W_value⟩

end JointExpansions.AN15.Airy
