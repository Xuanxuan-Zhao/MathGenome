import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.D02_LAPLACE_SUM
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.RayLaplace
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C02_GAMMA_MOMENT

open MeasureTheory Set Filter Topology Complex
namespace JointExpansions.AN15
noncomputable section
namespace BorelLaplace

lemma germ (a : ℕ → ℂ) (C D : ℝ)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ C * D ^ n * (n.factorial : ℝ)) :
    HasBorelGerm a (borelGerm a) := by
  have h : ∀ᶠ s : ℂ in 𝓝 0, |D| * ‖s‖ < 1 :=
    (continuous_const.mul continuous_norm).continuousAt.eventually
      (gt_mem_nhds (by simp))
  filter_upwards [h] with s hs
  apply Summable.hasSum
  refine Summable.of_norm_bounded (g := fun n : ℕ => |C| * (|D| * ‖s‖) ^ n)
    ((summable_geometric_of_lt_one (by positivity) hs).mul_left _) ?_
  intro n
  rw [norm_mul, norm_div, norm_natCast, norm_pow, mul_pow, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (div_le_iff₀ (by positivity : 0 < (n.factorial : ℝ))).mpr
  exact (ha n).trans (by simpa [abs_mul, abs_pow] using
    (le_abs_self (C * D ^ n * (n.factorial : ℝ))))

lemma polarNorm {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) : ‖polarPoint t θ‖ = t := by
  simp [polarPoint, norm_exp, Real.norm_of_nonneg ht]

lemma remainder {a : ℕ → ℂ} {B : ℂ → ℂ} {θ C K : ℝ}
    (hb : HasBorelGerm a B) (hk : 0 ≤ K)
    (hg : ∀ t : ℝ, 0 ≤ t → ‖B (polarPoint t θ)‖ ≤ C * Real.exp (K * t)) :
    ∃ M r : ℝ, 0 < M ∧ 0 < r ∧ ∀ N : ℕ, ∀ t : ℝ, 0 ≤ t →
      ‖B (polarPoint t θ) - ∑ n ∈ Finset.range N,
        a n / (n.factorial : ℂ) * polarPoint t θ ^ n‖ ≤
        M * (t / r) ^ N * Real.exp (K * t) := by
  obtain ⟨d, hd, h⟩ := Metric.eventually_nhds_iff.mp hb
  let r := d / 2
  have hr : 0 < r := half_pos hd
  have H (t : ℝ) (ht : 0 ≤ t) (hlt : t ≤ r) :=
    h (y := polarPoint t θ) (by rw [dist_zero_right, polarNorm ht]; exact hlt.trans_lt (half_lt_self hd))
  let f := fun (t : ℝ) (n : ℕ) => a n / (n.factorial : ℂ) * polarPoint t θ ^ n
  let b := fun n => ‖f r n‖
  have bs : Summable b := (H r hr.le le_rfl).summable.norm
  let L := ∑' n, b n
  have bl (n) : 0 ≤ b n := norm_nonneg _
  have hl : 0 ≤ L := tsum_nonneg bl
  have hc : 0 ≤ C := by simpa using (norm_nonneg _).trans (hg 0 le_rfl)
  refine ⟨C + L + 1, r, by positivity, hr, ?_⟩
  intro N t ht
  let q := t / r
  have hq : 0 ≤ q := by unfold q; positivity
  have eq (n) : ‖f t n‖ = b n * q ^ n := by
    simp only [b, f, norm_mul, norm_pow, polarNorm ht, polarNorm hr.le, mul_assoc,
      ← mul_pow, q, mul_div_cancel₀ _ hr.ne']
  have he : 1 ≤ Real.exp (K * t) := Real.one_le_exp (by positivity)
  have aux : L * q ^ N ≤ L * q ^ N * Real.exp (K * t) :=
    le_mul_of_one_le_right (by positivity) he
  change ‖B _ - ∑ n ∈ Finset.range N, f t n‖ ≤ _
  by_cases tr : t ≤ r
  · have tail := (hasSum_nat_add_iff' (f := f t) N).mpr (H t ht tr)
    rw [← tail.tsum_eq]
    have sub := (summable_nat_add_iff N).mpr bs
    have le : (∑' n, b (n + N)) ≤ L := by
      unfold L
      rw [← bs.sum_add_tsum_nat_add N]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun n _ => bl n)
    refine (norm_tsum_le_tsum_norm tail.summable.norm).trans ?_
    refine (tail.summable.norm.tsum_le_tsum (g := fun n => b (n+N) * q ^ N)
      (fun n => ?_) (sub.mul_right _)).trans ?_
    · rw [eq]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hq ((div_le_one hr).mpr tr) (by omega)) (bl _)
    rw [tsum_mul_right]
    exact (mul_le_mul_of_nonneg_right (le.trans (by linarith : L ≤ C + L + 1)) (pow_nonneg hq N)).trans (le_mul_of_one_le_right (by positivity) he)
  · have one : 1 ≤ q := (one_le_div hr).mpr (le_of_not_ge tr)
    have poly : ‖∑ n ∈ Finset.range N, f t n‖ ≤ L * q ^ N := by
      refine (norm_sum_le _ _).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (bs.sum_le_tsum (Finset.range N) (fun n _ => bl n)) (pow_nonneg hq N))
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun n hn => by
        rw [eq]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (Finset.mem_range.mp hn).le) (bl n)
    refine (norm_sub_le _ _).trans ((add_le_add (hg t ht) (poly.trans aux)).trans ?_)
    have h1 := le_mul_of_one_le_right (show 0 ≤ C * Real.exp (K*t) by positivity)
      (one_le_pow₀ (n := N) one)
    change _ ≤ (C + L + 1) * q ^ N * _
    nlinarith [show 0 ≤ q ^ N * Real.exp (K*t) by positivity]

def term (a : ℕ → ℂ) (θ : ℝ) (z : ℂ) (n : ℕ) (t : ℝ) :=
  exp (-(polarPoint t θ) / z) * (a n / (n.factorial : ℂ) * polarPoint t θ ^ n)

lemma moment (a : ℕ → ℂ) (θ : ℝ) {z : ℂ} (hz : z ≠ 0)
    (hw : 0 < (exp (I * θ) / z).re) (n : ℕ) :
    IntegrableOn (term a θ z n) (Ioi 0) ∧
    z⁻¹ * exp (I * θ) * (∫ t in Ioi (0 : ℝ), term a θ z n t) = a n * z ^ n := by
  let u := exp (I * θ)
  let w := u / z
  have hu : u ≠ 0 := exp_ne_zero _
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  obtain ⟨_, hi, he⟩ := laplaceGammaMoment (n + 1) (by positivity) w hw
  simp only [add_sub_cancel_right, Real.rpow_natCast, ofReal_pow, Real.Gamma_nat_eq_factorial,
    ofReal_natCast, ofReal_add, ofReal_one] at hi he
  have e : exp (-((n : ℂ) + 1) * log w) = (w ^ (n+1))⁻¹ := by
    rw [neg_mul, exp_neg, add_mul, exp_add, one_mul, exp_nat_mul,
      exp_log (div_ne_zero hu hz), pow_succ]
  rw [e] at he
  have eq : term a θ z n = fun t : ℝ =>
      (a n / (n.factorial : ℂ) * u ^ n) * (exp (-(w * t)) * (t : ℂ) ^ n) := by
    funext t
    unfold term polarPoint
    change exp (-((t : ℂ) * u) / z) * (a n / _ * ((t : ℂ) * u) ^ n) = _
    rw [show -((t : ℂ) * u) / z = -(w * t) by unfold w; ring, mul_pow]
    ring
  rw [eq]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, he]
  change z⁻¹ * u * (_ * (_ * ((u / z) ^ (n+1))⁻¹)) = _
  rw [div_pow, pow_succ, pow_succ]
  field_simp

lemma decay {δ θ : ℝ} (hd : 0 < δ) {z : ℂ}
    (hs : z ∈ closedSector univ θ (Real.pi / 2 - δ)) :
    Real.sin δ / ‖z‖ ≤ (exp (I * θ) / z).re := by
  obtain ⟨r, _, hr, φ, hφ, rfl⟩ := hs
  rw [polarNorm hr.le]
  have he : exp (I * θ) / polarPoint r φ =
      exp (↑(θ - φ) * I) / (r : ℂ) := by
    rw [polarPoint, ofReal_sub, sub_mul, exp_sub, mul_comm (θ : ℂ), mul_comm (φ : ℂ)]
    ring
  rw [he, div_ofReal_re, exp_ofReal_mul_I_re]
  apply div_le_div_of_nonneg_right _ hr.le
  rw [← Real.cos_pi_div_two_sub, ← Real.cos_abs (θ - φ), abs_sub_comm θ φ]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hφ

lemma majorant (N : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ N * Real.exp (-(b * t))) (Ioi 0) ∧
    (∫ t : ℝ in Ioi 0, t ^ N * Real.exp (-(b * t))) =
       (1 / b) ^ (N + 1) * (N.factorial : ℝ) := by
  constructor
  · simpa [Real.rpow_natCast, neg_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := (N : ℝ)) (p := 1) (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by norm_num) hb
  · simpa only [add_sub_cancel_right, Real.rpow_one, Real.rpow_natCast, Real.Gamma_nat_eq_factorial, Real.rpow_add (by positivity : 0 < 1 / b),
      pow_succ] using Real.integral_rpow_mul_exp_neg_mul_Ioi (a := N + 1) (by positivity) hb

lemma estimate {a : ℕ → ℂ} {B : ℂ → ℂ} {θ K M r κ : ℝ}
    (hm : 0 < M) (hr : 0 < r) (hk : 0 < κ) (N : ℕ) {z : ℂ}
    (hc : DirectionalSumConverges B θ z)
    (hw : 0 < (exp (I * θ) / z).re)
    (hd : κ / (2 * ‖z‖) ≤ (exp (I * θ) / z).re - K)
    (h : ∀ t : ℝ, 0 ≤ t →
      ‖B (polarPoint t θ) - ∑ n ∈ Finset.range N,
        a n / (n.factorial : ℂ) * polarPoint t θ ^ n‖ ≤
        M * (t / r) ^ N * Real.exp (K * t)) :
    ‖directionalSum B θ z - ∑ n ∈ Finset.range N, a n * z ^ n‖ ≤
      2 * M / κ * (2 / (κ * r)) ^ N * (N.factorial : ℝ) * ‖z‖ ^ N := by
  have hz := norm_pos_iff.mpr hc.1
  let b := κ / (2 * ‖z‖)
  have hb : 0 < b := by unfold b; positivity
  let F := fun t => directionalKernel B θ z t - ∑ n ∈ Finset.range N, term a θ z n t
  have hi : IntegrableOn (directionalKernel B θ z) (Ioi 0) :=
    hc.2.mono_set Ioi_subset_Ici_self
  have hp := fun n (_ : n ∈ Finset.range N) => (moment a θ hc.1 hw n).1
  have eq : directionalSum B θ z - ∑ n ∈ Finset.range N, a n * z ^ n =
      z⁻¹ * exp (I * θ) * ∫ t in Ioi (0 : ℝ), F t := by
    unfold F directionalSum
    rw [← restrict_Ioi_eq_restrict_Ici, integral_sub hi (integrable_finsetSum _ hp),
      integral_finsetSum _ hp, mul_sub, Finset.mul_sum]
    exact congrArg (_ - ·) (Finset.sum_congr rfl fun n _ => (moment a θ hc.1 hw n).2.symm)
  obtain ⟨mi, me⟩ := majorant N hb
  have bound : ‖∫ t in Ioi (0 : ℝ), F t‖ ≤
      M / r ^ N * ((1 / b) ^ (N + 1) * (N.factorial : ℝ)) := by
    rw [← me, ← integral_const_mul]
    apply norm_integral_le_of_norm_le (mi.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    unfold F directionalKernel term
    rw [← Finset.mul_sum, ← mul_sub, norm_mul, norm_exp,
      show -(polarPoint t θ) / z = -((exp (I * θ) / z) * ↑t) by unfold polarPoint; ring,
      neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    refine (mul_le_mul_of_nonneg_left (h t ht.le) (Real.exp_pos _).le).trans ?_
    calc
      _ = M / r ^ N * (t ^ N * Real.exp (-((exp (I * θ) / z).re * t) + K*t)) := by
        rw [Real.exp_add, div_pow]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        change b ≤ _ at hd
        nlinarith
  rw [eq, norm_mul, norm_mul, norm_inv, norm_exp, I_mul_re, ofReal_im, neg_zero,
    Real.exp_zero, mul_one]
  refine (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ ‖z‖⁻¹)).trans_eq ?_
  unfold b
  rw [pow_succ, one_div_div, div_pow, mul_pow, div_pow, mul_pow]
  field_simp

end BorelLaplace
open BorelLaplace

theorem directionalBorelLaplace :
  ∀ (a : ℕ → ℂ) (C D : ℝ), (∀ n : ℕ, ‖a n‖ ≤ C * D ^ n * (n.factorial : ℝ)) →
  HasBorelGerm a (borelGerm a) ∧
  ∀ (B : ℂ → ℂ) (θ C₀ K : ℝ), HasBorelGerm a B → 0 ≤ K →
    (∀ t : ℝ, 0 ≤ t → DifferentiableAt ℂ B (polarPoint t θ)) →
    (∀ t : ℝ, 0 ≤ t → ‖B (polarPoint t θ)‖ ≤ C₀ * Real.exp (K * t)) →
    (∀ z : ℂ, z ≠ 0 → K < (Complex.exp (Complex.I * θ) / z).re →
      DirectionalSumConverges B θ z ∧ DifferentiableAt ℂ (directionalSum B θ) z) ∧
    ∀ δ : ℝ, 0 < δ → δ < Real.pi / 2 →
      UniformGevreyOne (closedSector univ θ (Real.pi / 2 - δ)) (directionalSum B θ) a := by
  intro a C D ha
  refine ⟨germ a C D ha, ?_⟩
  intro B θ C₀ K hb hk his hg
  have ray := rayLaplace B θ C₀ K hk his hg
  constructor
  · intro z hz h
    obtain ⟨hc, _, hd⟩ := ray z hz h
    exact ⟨hc, hd.differentiableAt⟩
  intro δ hd hd'
  let κ := Real.sin δ
  have hκ : 0 < κ := Real.sin_pos_of_pos_of_lt_pi hd (by linarith [Real.pi_pos])
  obtain ⟨M, r, hm, hr, H⟩ := remainder hb hk hg
  refine ⟨2 * M / κ, 2 / (κ * r), κ / (2 * (K + 1)), by positivity,
    by positivity, by positivity, ?_⟩
  intro N _ z hs hz hsmall
  have h1 : K < κ / (2 * ‖z‖) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    have h2 := (lt_div_iff₀ (by positivity : 0 < 2 * (K + 1))).mp hsmall
    nlinarith
  have h2 : κ / (2 * ‖z‖) ≤ (exp (I * θ) / z).re - K := by
    have h3 : κ / ‖z‖ ≤ (exp (I * θ) / z).re := decay hd hs
    rw [show κ / ‖z‖ = 2 * (κ / (2 * ‖z‖)) by ring] at h3
    linarith
  have hw : K < (exp (I * θ) / z).re := by linarith
  exact estimate hm hr hκ N (ray z (norm_pos_iff.mp hz) hw).1 (hk.trans_lt hw) h2 (H N)

end
end JointExpansions.AN15
