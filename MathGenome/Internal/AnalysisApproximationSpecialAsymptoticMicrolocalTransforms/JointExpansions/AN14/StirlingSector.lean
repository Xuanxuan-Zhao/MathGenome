import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.SlitLogGamma
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.StirlingSector
import Batteries.Tactic.OpenPrivate

noncomputable section
open Complex MeasureTheory Set Filter Topology
namespace JointExpansions.AN14
open private K intK shift from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.SlitLogGamma

private lemma sectorLower {θ : ℝ} (hθ : θ < Real.pi) {z : ℂ} (ha : |arg z| ≤ θ)
    {t : ℝ} (ht : 0 ≤ t) :
    Real.cos (θ/2) * (‖z‖ + t) ≤ ‖z + t‖ := by
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hθ.le ha
  rw [Real.cos_abs, show θ = 2*(θ/2) by ring, Real.cos_two_mul] at hc
  have he : ‖z + t‖^2 = ‖z‖^2 + t^2 + 2*t*z.re := by
    simp only [Complex.sq_norm, normSq_apply, add_re, add_im, ofReal_re, ofReal_im]
    ring
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [he, ← norm_mul_cos_arg]
  have h1 := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2*t*‖z‖ by positivity)
  have h2 := mul_nonneg (sq_nonneg (Real.sin (θ/2))) (sq_nonneg (‖z‖-t))
  rw [Real.sin_sq] at h2
  linarith only [h1,h2]

private def rem4 (z : ℂ) (k : ℕ) (t : ℝ) : ℂ :=
  ((t:ℂ)-k)^2 * ((t:ℂ)-k-1)^2 / 4 / (z+t)^4

private lemma remInt {z : ℂ} (hz : z ∈ slitPlane) (k : ℕ) :
    IntervalIntegrable (rem4 z k) volume (k:ℝ) (k+1) := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by linarith : (k:ℝ) ≤ k+1)]
  unfold rem4
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  exact fun t ht => pow_ne_zero _ (slitPlane_ne_zero
    (shift hz (le_trans (Nat.cast_nonneg k) ht.1)))

private lemma unitRem {z : ℂ} (hz : z ∈ slitPlane) (k : ℕ) :
    (∫ t : ℝ in (k:ℝ)..(k:ℝ)+1, K z t) =
    ∫ t : ℝ in (k:ℝ)..(k:ℝ)+1, rem4 z k t := by
  let p := fun x : ℂ => ((x-k)^3 - 3/2*(x-k)^2 + (x-k)/2)/6
  let q := fun x : ℂ => (x-k)^2 * (x-k-1)^2 / 24
  let F := fun x : ℂ => p x / (z+x)^2 + 2*q x / (z+x)^3
  have der (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (fun y : ℝ => F y)
        (((t-k:ℂ)^2 - (t-k) + 1/6)/2 / (z+t)^2 - rem4 z k t) t := by
    have hn := slitPlane_ne_zero (shift hz ht)
    apply HasDerivAt.comp_ofReal
    have e := (hasDerivAt_id' (t:ℂ)).sub_const (k:ℂ)
    have f := (hasDerivAt_id' (t:ℂ)).const_add z
    have dp : HasDerivAt p (((t-k:ℂ)^2 - (t-k) + 1/6)/2) t := by
      convert ((((e.pow 3).sub ((e.pow 2).const_mul (3/2:ℂ))).add
        (e.div_const 2)).div_const 6) using 1
      ring
    have dq : HasDerivAt q (p t) t := by
      convert (((e.pow 2).mul ((e.sub_const 1).pow 2)).div_const 24) using 1
      unfold p
      simp only [Pi.pow_apply]
      ring
    convert (dp.div (f.pow 2) (pow_ne_zero _ hn)).add
      ((dq.const_mul 2).div (f.pow 3) (pow_ne_zero _ hn)) using 1
    unfold rem4 q
    simp only [Pi.pow_apply]
    field_simp
    ring
  have hle : (k:ℝ) ≤ k+1 := by linarith
  have hi := intK hz (by positivity) hle
  have hj := remInt hz k
  apply sub_eq_zero.mp
  rw [← intervalIntegral.integral_sub hi hj,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun y : ℝ => F y) hle
      (fun t ht => (der t (le_trans (Nat.cast_nonneg k) ht.1)).continuousAt.continuousWithinAt)
      _ (hi.sub hj)]
  · unfold F p q
    push_cast
    simp
    left; ring
  · intro t ht
    have hf : ⌊t⌋ = (k:ℤ) := Int.floor_eq_iff.mpr (by push_cast; exact ⟨ht.1.le,ht.2⟩)
    simp only [K, stirlingP2, Int.fract, hf]
    push_cast
    exact der t (le_trans (Nat.cast_nonneg k) ht.1.le)

private lemma unitBound {z : ℂ} (hz : z ∈ slitPlane) (hr : 0 < ‖z‖)
    {c : ℝ} (hc : 0 < c) (hl : ∀ t : ℝ, 0 ≤ t → c * (‖z‖ + t) ≤ ‖z + t‖) (k : ℕ) :
    ‖∫ t : ℝ in (k:ℝ)..(k:ℝ)+1, K z t‖ ≤
      (1/c^4)/(‖z‖+k)^3 - (1/c^4)/(‖z‖+(k+1))^3 := by
  have hle : (k:ℝ) ≤ k+1 := by linarith
  let B := fun t : ℝ => 3 / (c * (‖z‖ + t))^4
  let G := fun t : ℝ => -(1/c^4)/(‖z‖+t)^3
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt G (B t) t := by
    have hp : 0 < ‖z‖ + t := by positivity
    convert (hasDerivAt_const t (-(1/c^4))).div
      (((hasDerivAt_id' t).const_add ‖z‖).pow 3) (pow_ne_zero _ hp.ne') using 1
    unfold B
    simp only [Pi.pow_apply]
    field_simp
    ring
  have hb : IntervalIntegrable B volume (k:ℝ) (k+1) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hle]
    unfold B
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro t ht
    have : 0 ≤ t := le_trans (Nat.cast_nonneg k) ht.1
    positivity
  rw [unitRem hz]
  refine (intervalIntegral.norm_integral_le_integral_norm hle).trans
    ((intervalIntegral.integral_mono_on hle (remInt hz k).norm hb ?_).trans ?_)
  · intro t ht
    have ht0 := le_trans (Nat.cast_nonneg k) ht.1
    have h1 : ‖(t:ℂ) - k‖ ≤ 1 := by
      rw [← Complex.ofReal_natCast, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [ht.1, ht.2]
    have h2 : ‖(t:ℂ) - k - 1‖ ≤ 1 := by
      rw [← Complex.ofReal_natCast, ← ofReal_sub, ← ofReal_one, ← ofReal_sub,
        norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [ht.1, ht.2]
    unfold rem4 B
    simp only [norm_div, norm_mul, norm_pow, Complex.norm_ofNat]
    refine div_le_div₀ (by norm_num) ?_ (by positivity) (pow_le_pow_left₀ (by positivity) (hl t ht0) 4)
    calc
      _ ≤ (1:ℝ)^2 * 1^2 / 4 := by gcongr
      _ ≤ 3 := by norm_num
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := G) hle
      (fun t ht => (hd t (le_trans (Nat.cast_nonneg k) ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => hd t (le_trans (Nat.cast_nonneg k) ht.1.le)) hb]
    unfold G
    exact le_of_eq (by ring)

theorem stirlingSector : Specs.stirlingSector := by
  intro δ hδ hπ
  let c := Real.cos ((Real.pi - δ)/2)
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  refine ⟨1/c^4, by positivity, ?_⟩
  intro z hr ha
  have hz : z ∈ slitPlane := mem_slitPlane_iff_arg.mpr
    ⟨ne_of_lt (by linarith [le_abs_self (arg z)]), norm_pos_iff.mp hr⟩
  have hl : ∀ t : ℝ, 0 ≤ t → c * (‖z‖ + t) ≤ ‖z + t‖ :=
    fun _ ht => sectorLower (by linarith) ha ht
  have hfin (n : ℕ) : ‖∫ t : ℝ in 0..n, K z t‖ ≤
      (1/c^4)/‖z‖^3 - (1/c^4)/(‖z‖+n)^3 := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (intK hz le_rfl (Nat.cast_nonneg n))
        (intK hz (b := (n:ℝ)+1) (by positivity) (by linarith))]
      exact (norm_add_le _ _).trans ((add_le_add ih (unitBound hz hr hc hl n)).trans
        (le_of_eq (by ring)))
  have hi : IntegrableOn (K z) (Ioi 0) := (slitLogGamma_spec.2.1 z hz).1
  have lim := intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_natCast_atTop_atTop
  exact le_of_tendsto lim.norm (Eventually.of_forall fun n =>
    (hfin n).trans (sub_le_self _ (by positivity)))

end JointExpansions.AN14
