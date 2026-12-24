import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.COneShift
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CMiddle
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CShiftCompare
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CShiftData
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSpacing
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CStep
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter Function Set Metric D12Complex
open scoped ENNReal Topology

namespace YeChenExp

open private greenReturnTime_return green_height_retained piece_riemann central_defined_mono
  central_nested from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSpacing
open private lagPiece_mapsTo_iterate f_differentiable from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CStep
open private iterate_lagPoint green_lt_top_of_ne from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHeightDef
open private iterate_exponential_ne_zero from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHeightDef
open private ball_riemann from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green

private theorem exp_gap {x K : ℝ} (hx : 0 ≤ x) (hK : x ≤ K) :
    x / (1 + K) ≤ 1 - Real.exp (-x) := by
  have h := Real.add_one_le_exp x
  have hp := Real.exp_pos (-x)
  have he : (1 + x) * Real.exp (-x) ≤ 1 := by
    calc
      _ ≤ Real.exp x * Real.exp (-x) := by gcongr; linarith
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hK' : 0 < 1 + K := by linarith
  have hh : x ≤ (1 - Real.exp (-x)) * (1 + x) := by nlinarith
  exact (div_le_iff₀ hK').2 <| hh.trans <|
    mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))

private theorem exponential_deficit {e : ℕ → ℝ} {w : ℕ → ℝ} {a : ℝ} {i : ℕ}
    (hzero : 0 ≤ e 0) (hupper : ∀ j ≤ i, e j ≤ 1)
    (hstep : ∀ j < i, e (j + 1) - e j ≥ a * (1 - e j) * w j) :
    1 - e i ≤ Real.exp (-a * ∑ j ∈ Finset.range i, w j) := by
  induction i with
  | zero => simpa using hzero
  | succ i ih =>
    have hi := ih (fun j hj => hupper j (by omega)) (fun j hj => hstep j (by omega))
    have hs := hstep i (by omega)
    have hnon : 0 ≤ 1 - e i := sub_nonneg.mpr (hupper i (by omega))
    calc
      1 - e (i + 1) ≤ (1 - e i) * (1 - a * w i) := by nlinarith
      _ ≤ (1 - e i) * Real.exp (-(a * w i)) :=
        mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg _) hnon
      _ ≤ Real.exp (-a * ∑ j ∈ Finset.range i, w j) * Real.exp (-(a * w i)) :=
        mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, Finset.sum_range_succ]; congr 1; ring

private theorem green_sum {Y : ℕ → ℝ≥0∞} {w : ℕ → ℝ} {i m : ℕ}
    (hw : ∀ j, 0 ≤ w j)
    (hY : ∀ j, i ≤ j → j < i + m → Y (j + 1) + ENNReal.ofReal (w j) ≤ Y j) :
    ENNReal.ofReal (∑ j ∈ Finset.range m, w (i + j)) ≤ Y i := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    have htail := ih (i := i + 1) (fun j hj hji => hY j (by omega) (by omega))
    have hsum : 0 ≤ ∑ j ∈ Finset.range m, w (i + 1 + j) :=
      Finset.sum_nonneg fun _ _ => hw _
    rw [Finset.sum_range_succ', Nat.add_zero]
    have hind : ∀ j : ℕ, i + (j + 1) = i + 1 + j := by intro j; omega
    have heq : (∑ j ∈ Finset.range m, w (i + (j + 1))) =
        ∑ j ∈ Finset.range m, w (i + 1 + j) :=
      Finset.sum_congr rfl fun j _ => congrArg w (hind j)
    rw [heq, ENNReal.ofReal_add hsum (hw i)]
    exact (add_le_add_left htail _).trans (hY i le_rfl (by omega))

private theorem small_shift_scales {l : Filter ℕ} {p : ShiftParameters} {cs : ℕ → ℂ}
    {Γs : ℕ → Set ℂ} {S : ℕ → ShiftInterval} (h : IsShiftComparisonFamily l p cs Γs S)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l,
      let σ := shiftSigma (cs n) (Γs n) (S n)
      let θ := shiftTheta p (cs n) (Γs n) (S n)
      σ ≤ 1 ∧ σ ^ (1 / 2 : ℝ) ≤ ε * θ ∧ σ ≤ ε * θ := by
  obtain ⟨hE₀, _, _, _, _, _, hdata, hlim, ho⟩ := h
  have hs₁ : ∀ᶠ n in l, shiftSigma (cs n) (Γs n) (S n) < 1 :=
    hlim.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [hs₁, ho.bound hε] with n hn hb
  obtain ⟨_, _, _, _, hE, hEe, hs⟩ := hdata n
  have ht : 0 < shiftTheta p (cs n) (Γs n) (S n) := div_pos hE (by linarith)
  have ht₁ : shiftTheta p (cs n) (Γs n) (S n) ≤ 1 := (div_le_one (by linarith)).mpr hEe
  change ‖Real.rpow (shiftSigma (cs n) (Γs n) (S n)) (1 / 8 : ℝ)‖ ≤
    ε * ‖shiftTheta p (cs n) (Γs n) (S n) ^ 4‖ at hb
  have hb' : Real.rpow (shiftSigma (cs n) (Γs n) (S n)) (1 / 8 : ℝ) ≤ ε * shiftTheta p (cs n) (Γs n) (S n) ^ 4 := by
    have he : |Real.rpow (shiftSigma (cs n) (Γs n) (S n)) (1 / 8 : ℝ)| =
        Real.rpow (shiftSigma (cs n) (Γs n) (S n)) (1 / 8 : ℝ) :=
      abs_of_nonneg (Real.rpow_nonneg hs.le _)
    simpa only [Real.norm_eq_abs, he, abs_of_nonneg (pow_nonneg ht.le 4)] using hb
  have ht₄ : shiftTheta p (cs n) (Γs n) (S n) ^ 4 ≤ shiftTheta p (cs n) (Γs n) (S n) := by
    calc
      _ ≤ shiftTheta p (cs n) (Γs n) (S n) ^ (1 : ℕ) := pow_le_pow_of_le_one ht.le ht₁ (by decide)
      _ = _ := pow_one _
  have hle := hb'.trans (mul_le_mul_of_nonneg_left ht₄ hε.le)
  refine ⟨hn.le, ?_, ?_⟩
  · exact (Real.rpow_le_rpow_of_exponent_ge hs hn.le (by norm_num)).trans hle
  · have hh := Real.rpow_le_rpow_of_exponent_ge hs hn.le (show (1 / 8 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at hh
    exact hh.trans hle


private theorem norm_disk_difference (z w : ℂ) :
    ‖1 - star z * w‖ ^ 2 = ‖z - w‖ ^ 2 + (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

private theorem disk_green_log {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (hne : z ≠ w) :
    2 * planeGreen unitDisk z w =
      Real.log (1 + (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖z - w‖ ^ 2) := by
  have hsub : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hprod : 0 ≤ (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) :=
    mul_nonneg (by nlinarith [norm_nonneg z]) (by nlinarith [norm_nonneg w])
  have hden : 0 < ‖1 - star z * w‖ := by
    have h := norm_disk_difference z w
    by_contra! hh
    have he := le_antisymm hh (norm_nonneg (1 - star z * w))
    rw [he] at h
    nlinarith
  have heq : 1 + (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖z - w‖ ^ 2 =
      (‖1 - star z * w‖ / ‖z - w‖) ^ 2 := by
    field_simp [hsub.ne']
    rw [mul_comm w (star z)]
    nlinarith [norm_disk_difference z w]
  have hg : planeGreen unitDisk z w = -Real.log ‖(w - z) / (1 - star z * w)‖ :=
    planeGreen_unitDisk (mem_ball_zero_iff.mpr hz) (mem_ball_zero_iff.mpr hw)
  rw [hg,
    norm_div, norm_sub_rev w z, heq, Real.log_pow, Real.log_div hsub.ne' hden.ne',
    Real.log_div hden.ne' hsub.ne']
  push_cast
  ring

private theorem green_in_chart {U : Set ℂ} {z w : ℂ} {ψ φ : ℂ → ℂ}
    (ho : IsOpen U) (hs : IsSimplyConnected U) (hp : U ≠ univ)
    (pair : BiholomorphicPair unitDisk U ψ φ) (hz : z ∈ U) (hw : w ∈ U) :
    planeGreen U z w = planeGreen unitDisk (φ z) (φ w) := by
  have hR := isRiemannComponent_of_domain ho hs hp hz
  have hD := ball_riemann one_pos (pair.2.2.2.1 hz)
  have hUeq := hs.isPathConnected.isConnected.isPreconnected.connectedComponentIn hz
  have hDeq := (convex_ball (0 : ℂ) 1).isPreconnected.connectedComponentIn (pair.2.2.2.1 hz)
  refine (planeGreen_biholomorphic hR hD ?_ ?_).symm
  · rw [hUeq, hDeq]
    exact ⟨ψ, pair.2.1, pair.1, pair.2.2.2.1, pair.2.2.1, pair.2.2.2.2.2, pair.2.2.2.2.1⟩
  · rwa [hUeq]

private theorem disk_green_upper {z w : ℂ} {r β : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1)
    (hz : ‖z‖ ≤ r) (hw : ‖w‖ = Real.exp (-β)) (hβ : 0 < β)
    (hsmall : β ≤ (1 - r) / 2) :
    z ≠ w ∧ planeGreen unitDisk z w ≤ (4 / (1 - r) ^ 2) * β := by
  have R : 0 < 1 - r := by linarith
  have hw₁ : ‖w‖ < 1 := hw.trans_lt (Real.exp_lt_one_iff.mpr (by linarith))
  have hd : (1 - r) / 2 ≤ ‖z - w‖ := by
    have ht := norm_sub_norm_le w z
    rw [norm_sub_rev w z, hw] at ht
    linarith [Real.one_sub_le_exp_neg β]
  have hne : z ≠ w := by
    rintro rfl
    simp at hd
    linarith
  have hδ : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hwδ : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hb : 1 - ‖w‖ ^ 2 ≤ 2 * β := by
    rw [hw, pow_two, ← Real.exp_add, show -β + -β = -(2 * β) by ring]
    linarith [Real.one_sub_le_exp_neg (2 * β)]
  have hdiv : (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖z - w‖ ^ 2 ≤
      2 * β / ((1 - r) / 2) ^ 2 := by
    apply div_le_div₀ (by positivity) ?_ (by positivity) ?_
    · nlinarith [mul_nonneg (sq_nonneg ‖z‖) hwδ]
    · exact pow_le_pow_left₀ (by linarith) hd 2
  refine ⟨hne, ?_⟩
  have he := disk_green_log (hz.trans_lt hr₁) hw₁ hne
  have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 +
      (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖z - w‖ ^ 2 by positivity)
  have heq : 2 * β / ((1 - r) / 2) ^ 2 = 2 * ((4 / (1 - r) ^ 2) * β) := by
    field_simp; norm_num
  linarith


set_option maxHeartbeats 500000 in
private theorem poisson_estimates {ζ w : ℂ} {β ρ : ℝ}
    (hζ : ‖ζ‖ = 1) (hρ : 0 < ρ) (hw : ‖w‖ ≤ 1 - ρ)
    (hβ : 0 < β) (hb : β ≤ ρ / 16) :
    let α := (Real.exp (-β) : ℂ) * ζ
    let v := planeGreen unitDisk α w
    let P := (1 - ‖w‖ ^ 2) / ‖ζ - w‖ ^ 2
    ρ / 2 ≤ P ∧ P ≤ 2 / ρ ∧
    |v / β - P| ≤ 160 * β / ρ ^ 2 ∧
    ρ * β / 32 ≤ v ∧ v ≤ 8 * β / ρ := by
  dsimp only
  let α : ℂ := (Real.exp (-β) : ℂ) * ζ
  let d := ‖ζ - w‖
  let q := ‖α - w‖
  let N := 1 - ‖w‖ ^ 2
  let h := 1 - Real.exp (-(2 * β))
  let X := h * N / q ^ 2
  let P := N / d ^ 2
  let v := planeGreen unitDisk α w
  change ρ / 2 ≤ P ∧ P ≤ 2 / ρ ∧ |v / β - P| ≤ 160 * β / ρ ^ 2 ∧
    ρ * β / 32 ≤ v ∧ v ≤ 8 * β / ρ
  have hw₀ := norm_nonneg w
  have hw₁ : ‖w‖ < 1 := by linarith
  have hl₁ : ρ ≤ 1 := by linarith
  have hb₁ : β ≤ 1 := by linarith
  have hdlo : 1 - ‖w‖ ≤ d := by simpa only [hζ, d] using norm_sub_norm_le ζ w
  have hdhi : d ≤ 1 + ‖w‖ := by simpa only [hζ, d] using norm_sub_le ζ w
  have hdρ : ρ ≤ d := by linarith
  have hd : 0 < d := hρ.trans_le hdρ
  have hα : ‖α‖ = Real.exp (-β) := by dsimp only [α]; rw [norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hα₁ : ‖α‖ < 1 := hα.trans_lt (Real.exp_lt_one_iff.mpr (by linarith))
  have he : ‖α - ζ‖ ≤ β := by
    have hex : Real.exp (-β) ≤ 1 := by linarith
    have heq : α - ζ = ((Real.exp (-β) - 1 : ℝ) : ℂ) * ζ := by
      push_cast
      simp [α, sub_mul]
    rw [heq, norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith [Real.one_sub_le_exp_neg β]
  have hqd : |q - d| ≤ β := by
    apply (abs_le.mpr ⟨?_, ?_⟩)
    · have H := norm_sub_norm_le (ζ - w) (α - w)
      rw [sub_sub_sub_cancel_right, norm_sub_rev ζ α] at H
      dsimp [q, d]
      linarith
    · have H := norm_sub_norm_le (α - w) (ζ - w)
      rw [sub_sub_sub_cancel_right] at H
      exact H.trans he
  have hdq := abs_le.mp hqd
  have hqlo : d / 2 ≤ q := by linarith
  have hqhi : q ≤ 3 * d / 2 := by linarith
  have hq : 0 < q := (half_pos hd).trans_le hqlo
  have hne : α ≠ w := by
    intro heq
    simp [q, heq] at hq
  have hN : 0 < N := by dsimp [N]; nlinarith
  have hNlo : (1 - ‖w‖) * d ≤ N := by
    calc
      _ ≤ (1 - ‖w‖) * (1 + ‖w‖) :=
        mul_le_mul_of_nonneg_left hdhi (by linarith)
      _ = N := by dsimp [N]; ring
  have hNhi : N ≤ 2 * d := by
    calc
      N = (1 + ‖w‖) * (1 - ‖w‖) := by dsimp [N]; ring
      _ ≤ 2 * d := by gcongr; linarith
  have hPlo : ρ / 2 ≤ P := by
    apply (le_div_iff₀ (by positivity : 0 < d ^ 2)).2
    calc
      ρ / 2 * d ^ 2 ≤ ρ * d := by
        have hd₂ : d ≤ 2 := by linarith
        nlinarith [mul_nonneg (mul_nonneg hρ.le hd.le) (sub_nonneg.mpr hd₂)]
      _ ≤ (1 - ‖w‖) * d := by gcongr; linarith
      _ ≤ N := hNlo
  have hPhi : P ≤ 2 / ρ := by
    calc
      P ≤ 2 / d := by
        apply (div_le_div_iff₀ (by positivity : 0 < d ^ 2) hd).2
        nlinarith [mul_le_mul_of_nonneg_right hNhi hd.le]
      _ ≤ 2 / ρ := div_le_div_of_nonneg_left (by norm_num) hρ hdρ
  have hhhi : h ≤ 2 * β := by dsimp [h]; linarith [Real.one_sub_le_exp_neg (2 * β)]
  have hhlo : 2 * β / (1 + 2 * β) ≤ h := exp_gap (K := 2 * β) (by positivity) le_rfl
  have hh : 0 < h := (by positivity : 0 < 2 * β / (1 + 2 * β)).trans_le hhlo
  have hherr : |h / (2 * β) - 1| ≤ 2 * β := by
    rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ (by positivity)).2 (by simpa using hhhi)))]
    have he := (div_le_iff₀ (show 0 < 1 + 2 * β by positivity)).1 hhlo
    have ht : 1 - h / (2 * β) ≤ 2 * β := by
      have H := mul_le_mul_of_nonneg_right (show h ≤ 2 * β by
        dsimp [h]; linarith [Real.one_sub_le_exp_neg (2 * β)]) (show 0 ≤ 2 * β by positivity)
      have : 2 * β - h ≤ (2 * β) * (2 * β) := by nlinarith
      have eq : 1 - h / (2 * β) = (2 * β - h) / (2 * β) := by field_simp
      rw [eq]
      exact (div_le_iff₀ (by positivity)).2 this
    linarith
  have hX : 0 ≤ X := by positivity
  have hXd : X ≤ 16 * β / d := by
    have hs := pow_le_pow_left₀ (by positivity) hqlo 2
    calc
      X ≤ (2 * β) * (2 * d) / (d / 2) ^ 2 := by
        apply div_le_div₀ (by positivity) (mul_le_mul hhhi hNhi hN.le (by positivity))
          (by positivity) hs
      _ = 16 * β / d := by field_simp; ring
  have hX₁ : X ≤ 1 := hXd.trans ((div_le_one hd).2 (by linarith))
  have hlog : 2 * v = Real.log (1 + X) := by
    dsimp [v, X, h, N, q]
    rw [disk_green_log hα₁ hw₁ hne, hα, pow_two, ← Real.exp_add,
      show -β + -β = -(2 * β) by ring]
  have hloglo : X / 2 ≤ Real.log (1 + X) := by
    have ht := Real.le_log_one_add_of_nonneg hX
    apply le_trans _ ht
    apply (le_div_iff₀ (by linarith : 0 < X + 2)).2
    nlinarith [mul_nonneg hX (sub_nonneg.mpr hX₁)]
  have hloghi : Real.log (1 + X) ≤ X := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + X by positivity)]
  have hvhi : v ≤ 8 * β / ρ := by
    have ht := div_le_div_of_nonneg_left (show 0 ≤ 16 * β by positivity) hρ hdρ
    have hh : 8 * β / ρ = (16 * β / ρ) / 2 := by ring
    rw [hh]
    linarith
  have hvlo : ρ * β / 32 ≤ v := by
    have hh' : 2 * β / 3 ≤ h :=
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith : 1 + 2 * β ≤ 3)).trans hhlo
    have hq' : q ^ 2 ≤ (3 * d / 2) ^ 2 := pow_le_pow_left₀ hq.le hqhi 2
    have hX' : (2 * β / 3) * P * (4 / 9) ≤ X := by
      have HP : P * d ^ 2 = N := div_mul_cancel₀ N (by positivity)
      apply (le_div_iff₀ (show 0 < q ^ 2 by positivity)).2
      calc
        _ ≤ (2 * β / 3) * P * (4 / 9) * (3 * d / 2) ^ 2 := by gcongr
        _ = (2 * β / 3) * N := by rw [← HP]; ring
        _ ≤ h * N := by gcongr
    have H := mul_le_mul_of_nonneg_left hPlo (show 0 ≤ 2 * β / 3 by positivity)
    nlinarith
  refine ⟨hPlo, hPhi, ?_, hvlo, hvhi⟩
  have hlogerr : |Real.log (1 + X) - X| ≤ X ^ 2 / 2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hloghi)]
    have hl := Real.le_log_one_add_of_nonneg hX
    have he : X - X ^ 2 / 2 ≤ 2 * X / (X + 2) := by
      apply (le_div_iff₀ (by linarith : 0 < X + 2)).2
      nlinarith [mul_nonneg hX (sq_nonneg X)]
    linarith
  have hvErr : |v / β - X / (2 * β)| ≤ 64 * β / d ^ 2 := by
    have hrw : v / β - X / (2 * β) = (Real.log (1 + X) - X) / (2 * β) := by
      rw [← hlog]
      field_simp
    rw [hrw, abs_div, abs_of_pos (by positivity : 0 < 2 * β)]
    apply (div_le_iff₀ (by positivity)).2
    have hs := pow_le_pow_left₀ hX hXd 2
    have heq : (16 * β / d) ^ 2 / 2 = 64 * β / d ^ 2 * (2 * β) := by field_simp; ring
    rw [← heq]
    linarith
  have hsq : |d ^ 2 - q ^ 2| ≤ β * (5 * d / 2) := by
    rw [show d ^ 2 - q ^ 2 = (d - q) * (d + q) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ d + q), abs_sub_comm]
    gcongr
    linarith
  have hratio : |d ^ 2 / q ^ 2 - 1| ≤ 10 * β / d := by
    rw [show d ^ 2 / q ^ 2 - 1 = (d ^ 2 - q ^ 2) / q ^ 2 by field_simp,
      abs_div, abs_of_pos (by positivity : 0 < q ^ 2)]
    calc
      _ ≤ (β * (5 * d / 2)) / (d / 2) ^ 2 :=
        div_le_div₀ (by positivity) hsq (by positivity) (pow_le_pow_left₀ (by positivity) hqlo 2)
      _ = _ := by field_simp; ring
  have hP_d : P ≤ 2 / d := by
    apply (div_le_div_iff₀ (by positivity : 0 < d ^ 2) hd).2
    nlinarith [mul_le_mul_of_nonneg_right hNhi hd.le]
  have hrd : d ^ 2 / q ^ 2 ≤ 4 := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ d / 2) hqlo 2]
  have hdiff : |X / (2 * β) - P| ≤  (16 * β / d + 20 * β / d ^ 2) := by
    have heq : X / (2 * β) - P =
        (h / (2 * β) - 1) * (d ^ 2 / q ^ 2) * P + (d ^ 2 / q ^ 2 - 1) * P := by
      dsimp [X, P]
      field_simp [hβ.ne', hd.ne', hq.ne']
      ring
    rw [heq]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul (h / (2 * β) - 1), abs_mul, abs_of_nonneg (show 0 ≤ P by positivity),
      abs_of_nonneg (by positivity : 0 ≤ d ^ 2 / q ^ 2)]
    have hA : |h / (2 * β) - 1| * (d ^ 2 / q ^ 2) * P ≤ 2 * β * 4 * (2 / d) := by gcongr
    have hB : |d ^ 2 / q ^ 2 - 1| * P ≤ (10 * β / d) * (2 / d) := by gcongr
    calc
      _ ≤ _ := add_le_add hA hB
      _ = _ := by ring
  calc
    |v / β - P| ≤ |v / β - X / (2 * β)| + |X / (2 * β) - P| := by
      exact abs_sub_le _ _ _
    _ ≤ 64 * β / d ^ 2 + (16 * β / d + 20 * β / d ^ 2) := add_le_add hvErr hdiff
    _ ≤ 160 * β / ρ ^ 2 := by
      have hd2 : d ≤ 2 := by linarith
      have he : 16 * β / d ≤ 32 * β / d ^ 2 := by
        apply (div_le_div_iff₀ hd (by positivity)).2
        nlinarith [mul_nonneg (mul_nonneg hβ.le hd.le) (sub_nonneg.mpr hd2)]
      have hj : 160 * β / d ^ 2 ≤ 160 * β / ρ ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hρ.le hdρ 2)
      refine le_trans ?_ hj
      have H : 64 * β / d ^ 2 + (32 * β / d ^ 2 + 20 * β / d ^ 2) ≤
           160 * β / d ^ 2 := by
        rw [← add_div, ← add_div]
        exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
      exact (add_le_add_right (add_le_add_left he _) _).trans H


private theorem disk_green_schwarz {f : ℂ → ℂ} {z w : ℂ}
    (hf : HolomorphicOn unitDisk f) (hm : MapsTo f unitDisk unitDisk)
    (hz : z ∈ unitDisk) (hw : w ∈ unitDisk) (hne : f z ≠ f w) :
    planeGreen unitDisk z w ≤ planeGreen unitDisk (f z) (f w) := by
  have hg₁ : planeGreen unitDisk z w = -Real.log ‖(w - z) / (1 - star z * w)‖ :=
    planeGreen_unitDisk hz hw
  have hg₂ : planeGreen unitDisk (f z) (f w) =
      -Real.log ‖(f w - f z) / (1 - star (f z) * f w)‖ :=
    planeGreen_unitDisk (hm hz) (hm hw)
  have hv := SchwarzPick.value_le f hf hm z hz w hw
  have hden : 1 - star (f z) * f w ≠ 0 := by
    intro h
    have hh := congrArg norm (sub_eq_zero.mp h)
    rw [norm_one, norm_mul, norm_star] at hh
    have h₁ := mem_ball_zero_iff.mp (hm hz)
    have h₂ := mem_ball_zero_iff.mp (hm hw)
    have : ‖f z‖ * ‖f w‖ < 1 := by
      exact (mul_le_mul_of_nonneg_right h₁.le (norm_nonneg _)).trans_lt (by simpa using h₂)
    linarith
  rw [hg₁, hg₂, neg_le_neg_iff]
  exact Real.log_le_log (norm_pos_iff.mpr (div_ne_zero (sub_ne_zero.mpr hne.symm) hden)) hv

private theorem chart_centered_norm {U : Set ℂ} {x y : ℂ} {ψ φ : ℂ → ℂ}
    (hU : IsRiemannComponent U x)
    (pair : BiholomorphicPair unitDisk (connectedComponentIn U x) ψ φ)
    (hcenter : ψ 0 = x) (hy : y ∈ connectedComponentIn U x) (hne : y ≠ x) :
    ‖φ y‖ = Real.exp (-planeGreen U x y) := by
  have hp : 0 < ‖φ y‖ := norm_pos_iff.mpr fun hzero =>
    hne (by rw [← pair.2.2.2.2.2 hy, hzero, hcenter])
  have he : planeGreen U x y = -Real.log ‖φ y‖ :=
    planeGreen_eq_riemann hU pair hcenter hy hne
  rw [he, neg_neg, Real.exp_log hp]

private theorem central_radius_drop_nonneg {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval}
    (hΓ : PuzzleBoundary c Γ) (hlo : s.lo ≤ s.hi)
    (hc : PuzzlePieceDefined c Γ (s.m + s.hi) 0) :
    0 ≤ shiftRadiusDrop c Γ s := by
  let U := centralPiece c Γ (s.m + s.lo)
  let V := centralPiece c Γ (s.m + s.hi)
  have hdepth : s.m + s.lo ≤ s.m + s.hi := by omega
  have hcl := central_defined_mono hΓ hdepth hc
  have hU := piece_riemann hΓ hcl (mem_connectedComponentIn hcl)
  have hV := piece_riemann hΓ hc (mem_connectedComponentIn hc)
  have hsub := connectedComponentIn_mono (0 : ℂ) (central_nested hΓ hdepth hc)
  have hle := conformalRadius_comp_le (f := id) hV hU
    ⟨hV.1.connectedComponentIn, fun _ _ => differentiableAt_id⟩ hsub
  have hp := conformalRadius_pos hV
  have hrad : conformalRadius V 0 ≤ conformalRadius U 0 := by
    change conformalRadius (puzzlePiece c Γ (s.m + s.hi) 0) 0 ≤
      conformalRadius (puzzlePiece c Γ (s.m + s.lo) 0) 0
    simpa only [id_eq, deriv_id, norm_one, one_mul] using hle
  change 0 ≤ Real.log (conformalRadius U 0 / conformalRadius V 0)
  exact Real.log_nonneg ((one_le_div hp).2 hrad)

private theorem one_shift_return {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval} {g : ShiftProgression}
    {ε j₀ : ℝ}
    (hretain : ∀ {U V : Set ℂ} {w : ℂ}, IsRiemannComponent U 0 →
      IsRiemannComponent V 0 → V ⊆ U → w ≠ 0 →
      Real.log (conformalRadius U 0 / conformalRadius V 0) ≤ j₀ →
      ε ≤ planeGreen U 0 w → w ∈ V ∧ ε / 2 ≤ planeGreen V 0 w)
    (hΓ : PuzzleBoundary c Γ) (hlo : s.lo ≤ s.hi)
    (hc : PuzzlePieceDefined c Γ (s.m + s.hi) 0) (hJ : shiftRadiusDrop c Γ s ≤ j₀)
    (hT : Specs.YeChenExp.CSpacing.greenReturnTime c Γ (s.m + s.lo) ε = (g.T : ℕ∞)) :
    a c g.T ∈ centralPiece c Γ (s.m + s.hi) ∧
      ε / 2 ≤ planeGreen (centralPiece c Γ (s.m + s.hi)) 0 (a c g.T) := by
  have hd : s.m + s.lo ≤ s.m + s.hi := by omega
  have hcl := central_defined_mono hΓ hd hc
  have hU := piece_riemann hΓ hcl (mem_connectedComponentIn hcl)
  have hV := piece_riemann hΓ hc (mem_connectedComponentIn hc)
  obtain ⟨hTp, hheight⟩ := greenReturnTime_return hT
  exact hretain hU hV (central_nested hΓ hd hc)
    (iterate_exponential_ne_zero hΓ.1 (by omega : 0 < g.T) 0) hJ hheight


private theorem return_comparison {U V : Set ℂ} {F : ℂ → ℂ} {x y : ℂ} {ε : ℝ}
    (hU : IsOpen U) (hsU : IsSimplyConnected U) (hpU : U ≠ univ) (h0U : 0 ∈ U)
    (hV : IsOpen V) (hsV : IsSimplyConnected V) (hpV : V ≠ univ) (h0V : 0 ∈ V)
    (hF : HolomorphicOn V F) (hm : MapsTo F V U) (hy : y ∈ V)
    (hx : F y = x) (hx₀ : x ≠ 0) (hF₀ : F 0 ≠ 0)
    (hε : 0 < ε) (hheight : ε / 2 ≤ planeGreen U 0 (F 0))
    (hsmall : planeGreen U 0 x ≤ (1 - Real.exp (-(ε / 2))) / 2) :
    green U (F 0) x < ⊤ ∧
    planeGreen V 0 y ≤ planeGreen U (F 0) x ∧
    planeGreen U (F 0) x ≤ (4 / (1 - Real.exp (-(ε / 2))) ^ 2) * planeGreen U 0 x := by
  let p := normalizedRiemannPair U 0
  let q := normalizedRiemannPair V 0
  have hxU := hx ▸ hm hy
  have haU := hm h0V
  have hUr := isRiemannComponent_of_domain hU hsU hpU h0U
  have hVr := isRiemannComponent_of_domain hV hsV hpV h0V
  have hu := normalized_riemann_pair hUr
  have hv := normalized_riemann_pair hVr
  have hUc := hsU.isPathConnected.isConnected.isPreconnected.connectedComponentIn h0U
  have hVc := hsV.isPathConnected.isConnected.isPreconnected.connectedComponentIn h0V
  have hu' : BiholomorphicPair unitDisk U p.1 p.2 := hUc ▸ hu.2.1
  have hv' : BiholomorphicPair unitDisk V q.1 q.2 := hVc ▸ hv.2.1
  have hβ : 0 < planeGreen U 0 x := planeGreen_pos hUr (hUc.symm ▸ hxU) hx₀
  have hnorm := chart_centered_norm hUr hu.2.1 hu.2.2.1 (hUc.symm ▸ hxU) hx₀
  have hanorm := chart_centered_norm hUr hu.2.1 hu.2.2.1 (hUc.symm ▸ haU) hF₀
  have hrad : ‖p.2 (F 0)‖ ≤ Real.exp (-(ε / 2)) := by
    change ‖(normalizedRiemannPair U 0).2 (F 0)‖ ≤ _
    rw [hanorm]
    exact Real.exp_le_exp.mpr (by linarith)
  obtain ⟨hne, hle⟩ := disk_green_upper (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by linarith : -(ε / 2) < 0)) hrad hnorm hβ hsmall
  have hne' : F 0 ≠ x := fun hh => hne (congrArg p.2 hh)
  refine ⟨green_lt_top_of_ne _ hne'.symm, ?_, ?_⟩
  · let M := p.2 ∘ F ∘ q.1
    have hMd : HolomorphicOn unitDisk M :=
      ⟨hv'.1.1, fun w hw => (hu'.2.1.2 _ (hm (hv'.2.2.1 hw))).comp w
        ((hF.2 _ (hv'.2.2.1 hw)).comp w (hv'.1.2 w hw))⟩
    have hMm : MapsTo M unitDisk unitDisk :=
      hu'.2.2.2.1.comp (hm.comp hv'.2.2.1)
    have hm0 : M (q.2 0) = p.2 (F 0) := by
      simp only [M, Function.comp_apply, hv'.2.2.2.2.2 h0V]
    have hmy : M (q.2 y) = p.2 x := by
      simp only [M, Function.comp_apply, hv'.2.2.2.2.2 hy, hx]
    have hMne : M (q.2 0) ≠ M (q.2 y) := by rwa [hm0, hmy]
    have hs := disk_green_schwarz hMd hMm (hv'.2.2.2.1 h0V) (hv'.2.2.2.1 hy) hMne
    rw [hm0, hmy] at hs
    rw [green_in_chart hV hsV hpV hv' h0V hy, green_in_chart hU hsU hpU hu' haU hxU]
    exact hs
  · rw [green_in_chart hU hsU hpU hu' haU hxU]
    exact hle

private theorem prefix_shift {β : ℕ → ℝ} (b i : ℕ) :
    (∑ j ∈ Finset.range i, β (j + b) ^ 2) =
      (∑ j ∈ Finset.range (b + i), β j ^ 2) - ∑ j ∈ Finset.range b, β j ^ 2 := by
  rw [Finset.sum_range_add]
  simp only [add_comm b, add_sub_cancel_left]


set_option maxHeartbeats 1000000 in
/-- Single-block estimates uniform over the varying maps and boundaries. -/
theorem one_shift_family : Specs.YeChenExp.COneShift.one_shift_family_type := by
  intro ε κ D hε hκ hD
  obtain ⟨j₀, hj₀, hretain⟩ := green_height_retained hε
  refine ⟨j₀, hj₀, ?_⟩
  intro E₀ hE₀
  have hE₀p : 0 < E₀ := by linarith
  obtain ⟨gain, loss, hgain, hloss, hcompare⟩ := shift_compare_family
  let r := Real.exp (-(ε / 2))
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let K := 4 / (1 - r) ^ 2
  have hK : 0 < K := by dsimp [K]; positivity
  let u := (loss / K) * (κ / 2)
  have hu : 0 < u := by dsimp [u]; positivity
  let t := u * E₀ / (1 + u * E₀)
  let m := gain * (κ / 2)
  let R := m * E₀ / (1 + m * E₀)
  have ht : 0 < t := by dsimp [t]; positivity
  have hm : 0 < m := by dsimp [m]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  let a₀ := min u (min gain (min R (t / 32)))
  have ha₀ : 0 < a₀ := lt_min hu (lt_min hgain (lt_min hR (by positivity)))
  have hau : a₀ ≤ u := min_le_left ..
  have hag : a₀ ≤ gain := (min_le_right ..).trans (min_le_left ..)
  have haR : a₀ ≤ R := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have hat : a₀ ≤ t / 32 := (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  let C := max K (max (160 / t ^ 2) (8 / t))
  have hCK : K ≤ C := le_max_left ..
  have hCE : 160 / t ^ 2 ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hCV : 8 / t ≤ C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨a₀, C, ha₀, hK.trans_le hCK, ?_⟩
  obtain ⟨_, _, hvcompare⟩ := hcompare u hu
  intro l p cs Γs S hcomp hpE hpJ
  let τ := min ((1 - r) / 2) (min (t / 16) (κ / (2 * D)))
  have hτ : 0 < τ := lt_min (by linarith) (lt_min (by positivity) (by positivity))
  have hτr : τ ≤ (1 - r) / 2 := min_le_left ..
  have hτt : τ ≤ t / 16 := (min_le_right ..).trans (min_le_left ..)
  have hτκ : τ ≤ κ / (2 * D) := (min_le_right ..).trans (min_le_right ..)
  filter_upwards [small_shift_scales hcomp hτ, hvcompare l p cs Γs S hcomp 1 zero_lt_one] with n hscale hcmp
  dsimp only at hcmp ⊢
  obtain ⟨hE₀', _, _, _, hC₀, hA, hdata, _, _⟩ := hcomp
  obtain ⟨hI, hcentral, _, hJ, hE, hEmax, hσ⟩ := hdata n
  let c := cs n
  let Γ := Γs n
  let s := S n
  let E := shiftEnergy c Γ s
  let θ := shiftTheta p c Γ s
  let σ := shiftSigma c Γ s
  change 0 < E at hE
  change E ≤ p.E₀ at hEmax
  rw [hpE] at hEmax
  have hθeq : θ * E₀ = E := by
    change E / p.E₀ * E₀ = E
    rw [hpE, div_mul_cancel₀ E hE₀p.ne']
  have hθ : 0 < θ := by
    change 0 < E / p.E₀
    rw [hpE]
    positivity
  have hθ₁ : θ ≤ 1 := by
    change E / p.E₀ ≤ 1
    rw [hpE]
    exact (div_le_one hE₀p).2 hEmax
  have hkmax : 1 ≤ shiftMax p c Γ s := by
    change 0 < Nat.ceil (p.A * θ ^ (-3 : ℤ) * Real.log (p.C₀ / θ))
    apply Nat.ceil_pos.mpr
    have hpC : 1 < p.C₀ := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hC₀
    exact mul_pos (mul_pos (by linarith) (zpow_pos hθ _))
      (Real.log_pos ((lt_div_iff₀ hθ).2 (by linarith)))
  have hsmallr : σ ≤ (1 - r) / 2 :=
    hscale.2.2.trans ((mul_le_of_le_one_right hτ.le hθ₁).trans hτr)
  have hsmallt : σ ≤ t * θ / 16 := by
    calc
      σ ≤ τ * θ := hscale.2.2
      _ ≤ (t / 16) * θ := mul_le_mul_of_nonneg_right hτt hθ.le
      _ = _ := by ring
  have hsmallκ : D * σ ^ (1 / 2 : ℝ) ≤ κ / 2 * E := by
    have h₁ := mul_le_mul_of_nonneg_left hscale.2.1 hD.le
    have h₂ := (le_div_iff₀ (show 0 < 2 * D by positivity)).1 hτκ
    have h₃ := mul_le_mul_of_nonneg_right h₂ hθ.le
    have h₄ := mul_le_mul_of_nonneg_left hθ.le (show 0 ≤ κ / 2 by positivity)
    have h₅ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ E₀ - 1 by linarith)
    nlinarith [congrArg (fun x : ℝ => κ * x) hθeq]
  obtain ⟨hΓ, hadm, _, hlohi, hhiq, hrStar, hmarks⟩ := hI
  have hJ₀ := central_radius_drop_nonneg hΓ hlohi hcentral
  intro g χ hT hg hcover hχ hnon hend hblock hside
  let b := shiftBlock g
  let j₁ := shiftMiddleFirst c Γ s g
  let j₂ := shiftMiddleLast c Γ s g
  let U := shiftPiece c Γ s g
  let x := shiftMark c s g
  let β := shiftHeight c Γ s g
  let P := shiftPrefixEnergy c Γ s g
  let Y := fun i => shiftGreen c Γ s g i b
  let v := fun i => (shiftGreenAtZero c Γ s g i b).toReal
  let e := fun i => shiftRadiusRatio c Γ s g i b
  let aT := a c g.T
  change j₂ + 2 * b ≤ g.N at hend
  change ∀ i, i + b ≤ g.N → P (i + b) - P i ≤ D * σ ^ (1 / 2 : ℝ) at hblock
  change ∀ i, j₁ - b ≤ i → i ≤ j₂ + b →
    κ * E ≤ P i ∧ κ * E ≤ P (g.N + 1) - P i at hside
  have hcentral' : PuzzlePieceDefined c Γ (s.m + s.hi) 0 := hcentral
  obtain ⟨haT, hheight⟩ := one_shift_return (@hretain) hΓ hlohi hcentral
    (hJ.trans hpJ) hT
  have haT₀ : aT ≠ 0 := iterate_exponential_ne_zero hΓ.1 hg.1 0
  have hlagrange : ∀ i ≤ g.N, shiftLag g i ∈ Finset.Icc s.lo s.hi := by
    intro i hi
    have hh := Finset.mem_Icc.mp (hg.2.2.2.2.2.1 i hi).1
    have hlow : s.lo + 2 * g.T ≤ shiftLag g i := hh.1
    exact Finset.mem_Icc.mpr ⟨by omega, hh.2⟩
  have hlagq : ∀ i ≤ g.N, shiftLag g i ≤ s.q := fun i hi =>
    (Finset.mem_Icc.mp (hlagrange i hi)).2.trans hhiq
  have hactive : ∀ i ≤ g.N, 0 ∈ U i := fun i hi => (hg.2.2.2.2.2.1 i hi).2.2
  have hdom : ∀ i ≤ g.N, IsOpen (U i) ∧ IsSimplyConnected (U i) ∧
      U i ≠ univ ∧ x i ∈ U i := by
    intro i hi
    obtain ⟨hh, hs, hp⟩ := puzzlePiece_domain hΓ (hadm _ (hlagq i hi))
    exact ⟨hh.2.1, hs, hp, mem_connectedComponentIn (hadm _ (hlagq i hi))⟩
  have hcen : ∀ i ≤ g.N, U i = centralPiece c Γ (s.m + shiftLag g i) := by
    intro i hi
    exact (puzzleActive_iff (hlagq i hi) (hadm _ (hlagq i hi))).1 (hg.2.2.2.2.2.1 i hi).2
  have hnest : ∀ i j, i ≤ j → j ≤ g.N → U j ⊆ U i := by
    intro i j hij hj
    rw [hcen j hj, hcen i (hij.trans hj)]
    have hdepth : s.m + shiftLag g i ≤ s.m + shiftLag g j := by
      unfold shiftLag Specs.YeChenExp.CShiftData.shiftLag
      gcongr
    have hdepth' : s.m + shiftLag g j ≤ s.m + s.hi :=
      Nat.add_le_add_left (Finset.mem_Icc.mp (hlagrange j hj)).2 _
    exact central_nested hΓ hdepth (central_defined_mono hΓ hdepth' hcentral')
  have hdeep : ∀ i ≤ g.N, centralPiece c Γ (s.m + s.hi) ⊆ U i := by
    intro i hi
    rw [hcen i hi]
    exact central_nested hΓ (Nat.add_le_add_left (Finset.mem_Icc.mp (hlagrange i hi)).2 _) hcentral'
  have hx₀ : ∀ i ≤ g.N, x i ≠ 0 := by
    intro i hi hzero
    have hh := hmarks _ (hlagrange i hi)
    change s.rStar ≤ ‖x i‖ at hh
    simp [hzero] at hh
    linarith
  have hβ : ∀ i ≤ g.N, 0 < β i := by
    intro i hi
    obtain ⟨ho, hs, hp, hx⟩ := hdom i hi
    have hU := isRiemannComponent_of_domain ho hs hp (hactive i hi)
    have hcc := hs.isPathConnected.isConnected.isPreconnected.connectedComponentIn (hactive i hi)
    exact planeGreen_pos hU (hcc.symm ▸ hx) (hx₀ i hi)
  have hβσ : ∀ i ≤ g.N, β i ≤ σ := by
    intro i hi
    have hh := (intervalMaxHeight_spec c Γ s.x s.q s.m s.lo s.hi hlohi).2 _ (hlagrange i hi)
    change β i ≤ Specs.YeChenExp.CEnergyDef.intervalMaxHeight c Γ s.x s.q s.m s.lo s.hi at hh
    have hR := conformalRadius_pos (piece_riemann hΓ
      (central_defined_mono hΓ (Nat.add_le_add_left hlohi s.m) hcentral')
      (mem_connectedComponentIn (central_defined_mono hΓ (Nat.add_le_add_left hlohi s.m) hcentral')))
    change 0 < Specs.YeChenExp.CPuzzleDef.centralRadius c Γ (s.m + s.lo) at hR
    exact hh.trans (le_add_of_nonneg_right (le_min hJ₀ (div_nonneg hR.le hrStar.le)))
  have hβ₀ : ∀ i, 0 ≤ β i := fun _ => ENNReal.toReal_nonneg
  have hQ : ∀ i, shiftLag g (i + b) - shiftLag g i = g.T := by
    intro i
    have hd := Nat.div_mul_cancel hg.2.2.2.1
    change g.t₀ + (i + b) * g.d - (g.t₀ + i * g.d) = g.T
    rw [Nat.add_mul, ← Nat.add_assoc, Nat.add_sub_cancel_left]
    exact hd
  have hret : ∀ i, i + b ≤ g.N →
      green (U i) aT (x i) < ⊤ ∧ β (i + b) ≤ planeGreen (U i) aT (x i) ∧
        planeGreen (U i) aT (x i) ≤ K * β i := by
    intro i hi
    have hi' : i ≤ g.N := by omega
    obtain ⟨ho, hs, hp, hx⟩ := hdom i hi'
    obtain ⟨ho', hs', hp', hx'⟩ := hdom (i + b) hi
    let F := (f c)^[g.T]
    have hFd : Differentiable ℂ F := (f_differentiable c).iterate _
    have hlag : shiftLag g i ≤ shiftLag g (i + b) := by
      change g.t₀ + i * g.d ≤ g.t₀ + (i + b) * g.d
      gcongr
      omega
    have hFm := lagPiece_mapsTo_iterate (j := shiftLag g (i + b)) (i := shiftLag g i)
      hadm hlag (hlagq _ hi)
    rw [hQ i] at hFm
    have hFx := iterate_lagPoint c s.x hlag (hlagq _ hi)
    rw [hQ i] at hFx
    have hG := planeGreen_mono (y := aT)
      (piece_riemann hΓ hcentral (mem_connectedComponentIn hcentral))
      (isRiemannComponent_of_domain ho hs hp (hactive i hi')) (hdeep i hi')
    exact return_comparison ho hs hp (hactive i hi') ho' hs' hp' (hactive _ hi)
      ⟨ho', fun z _ => hFd z⟩ hFm hx' hFx (hx₀ i hi') haT₀ hε
      (hheight.trans hG) ((hβσ i hi').trans hsmallr)
  have hcmp' := hcmp g hg hcover 1 le_rfl hkmax
  simp only [Specs.YeChenExp.CShiftData.shiftOffset, one_mul] at hcmp'
  have hcmp'' := fun i (hi : i + b ≤ g.N) => hcmp' i hi
  have hrec : ∀ i, i + b ≤ g.N →
      Y (i + 1) + ENNReal.ofReal (loss * β i * β (i + b)) ≤ Y i := by
    intro i hi
    have hh := hcmp'' i hi
    exact hh.2.2.2.2.1.trans hh.2.2.2.1
  have hP : Monotone P := by
    apply monotone_nat_of_le_succ
    intro j
    change (∑ k ∈ Finset.range j, β k ^ 2) ≤ ∑ k ∈ Finset.range (j + 1), β k ^ 2
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hj : j₁ ≤ j₂ := by
    change Specs.YeChenExp.CShiftData.shiftMiddleFirst c Γ s g ≤
      Specs.YeChenExp.CShiftData.shiftMiddleLast c Γ s g
    rw [Specs.YeChenExp.CShiftData.shiftMiddleFirst, Specs.YeChenExp.CShiftData.shiftMiddleLast,
      dite_eq_left hnon, dite_eq_left hnon]
    exact Finset.min'_le _ _ (Finset.max'_mem _ _)
  have hvail : ∀ i ≤ j₂ + b, i + b ≤ g.N := by intro i hi; omega
  have htail : ∀ i ≤ j₂ + b, κ / 2 * E ≤ P (g.N + 1) - P (i + b) := by
    intro i hi
    have hh := (hside (j₂ + b) (by omega) le_rfl).2
    have hcut := (hblock (j₂ + b) (hvail _ le_rfl)).trans hsmallκ
    have hp := hP (show i + b ≤ (j₂ + b) + b by omega)
    linarith
  have hY : ∀ i ≤ j₂ + b, ENNReal.ofReal (u * E) ≤ Y i := by
    intro i hi
    let k := g.N + 1 - (i + b)
    have hk : i + b + k = g.N + 1 := by have := hvail i hi; omega
    have htel := green_sum (Y := Y) (w := fun j => loss * β j * β (j + b))
      (i := i) (m := k) (fun j => mul_nonneg (mul_nonneg hloss.le (hβ₀ j)) (hβ₀ (j + b)))
      (fun j _ hj => hrec j (by omega))
    refine (ENNReal.ofReal_le_ofReal ?_).trans htel
    have hsum : (∑ j ∈ Finset.range k, β (i + j + b) ^ 2) = P (g.N + 1) - P (i + b) := by
      have heq : ∀ j, β (i + j + b) ^ 2 = β (j + (i + b)) ^ 2 := by
        intro j
        congr 2
        omega
      simp only [heq]
      rw [prefix_shift (β := β), hk]
      rfl
    calc
      u * E ≤ (loss / K) * (∑ j ∈ Finset.range k, β (i + j + b) ^ 2) := by
        rw [hsum]
        dsimp only [u]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (htail i hi) (by positivity)
      _ = ∑ j ∈ Finset.range k, (loss / K) * β (i + j + b) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j hj
        have hij : i + j + b ≤ g.N := by have := Finset.mem_range.mp hj; omega
        have hle := (hret (i + j) hij).2.1.trans (hret (i + j) hij).2.2
        have hle' := (div_le_iff₀ hK).2 (by simpa only [mul_comm K] using hle)
        calc
          _ = loss * (β (i + j + b) / K) * β (i + j + b) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hle' hloss.le) (hβ₀ _)
  have hv_small : ∀ i ≤ j₂ + b, v i ≤ 1 := fun i hi =>
    ((hcmp'' i (hvail i hi)).2.2.2.2.2.1 (hY i hi)).2
  have hchart : ∀ i ≤ j₂ + b,
      ‖shiftDiskPoint c s g χ i‖ ≤ 1 - t * θ ∧
      t * θ / 2 ≤ shiftPoissonKernel c Γ s g χ i ∧
      shiftPoissonKernel c Γ s g χ i ≤ 2 / (t * θ) ∧
      |v i / β i - shiftPoissonKernel c Γ s g χ i| ≤ 160 * β i / (t * θ) ^ 2 ∧
      t * θ * β i / 32 ≤ v i ∧ v i ≤ 8 * β i / (t * θ) := by
    intro i hi
    have hi' : i ≤ g.N := by have := hvail i hi; omega
    obtain ⟨ho, hs, hp, hx⟩ := hdom i hi'
    have hx' : x (i + b) ∈ U i :=
      hnest i (i + b) (by omega) (hvail i hi) (hdom _ (hvail i hi)).2.2.2
    have h0 := hactive i hi'
    have hxR := isRiemannComponent_of_domain ho hs hp hx
    have hxc := hs.isPathConnected.isConnected.isPreconnected.connectedComponentIn hx
    obtain ⟨pair, hcenter⟩ := hχ.1 i hi'
    change χ.forward i 0 = x i at hcenter
    have pair' : BiholomorphicPair unitDisk (connectedComponentIn (U i) (x i))
        (χ.forward i) (χ.inverse i) := hxc.symm ▸ pair
    let w := shiftDiskPoint c s g χ i
    have hw : ‖w‖ ≤ Real.exp (-(u * E)) := by
      by_cases heq : x (i + b) = x i
      · have hw0 : w = 0 := by
          change χ.inverse i (x (i + b)) = 0
          rw [heq, ← hcenter]
          exact pair.2.2.2.2.1 (mem_ball_self zero_lt_one)
        simp [hw0, (Real.exp_pos _).le]
      · have hwR := chart_centered_norm hxR pair' hcenter (hxc.symm ▸ hx') heq
        change ‖w‖ = _ at hwR
        have hh := hY i hi
        change ENNReal.ofReal (u * E) ≤
          (if i + b ≤ g.N then green (U i) (x i) (x (i + b)) else 0) at hh
        rw [ite_eq_left (hvail i hi)] at hh
        have hr := ENNReal.toReal_mono (green_lt_top_of_ne _ heq).ne hh
        rw [ENNReal.toReal_ofReal (by positivity)] at hr
        rw [hwR]
        exact Real.exp_le_exp.mpr (neg_le_neg hr)
    have hw' : ‖w‖ ≤ 1 - t * θ := by
      have H := exp_gap (x := u * E) (K := u * E₀) (by positivity) (by gcongr)
      have heq : u * E / (1 + u * E₀) = t * θ := by
        dsimp only [t]
        rw [← hθeq]
        ring
      rw [heq] at H
      linarith
    have hα := chart_centered_norm hxR pair' hcenter (hxc.symm ▸ h0) (hx₀ i hi').symm
    have hsym : planeGreen (U i) (x i) 0 = β i := by
      exact planeGreen_symm hxR (hxc.symm ▸ h0)
    rw [hsym] at hα
    have hζ : ‖shiftDirection c Γ s g χ i‖ = 1 := by
      change ‖(Real.exp (β i) : ℂ) * χ.inverse i 0‖ = 1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        hα, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hv : v i = planeGreen unitDisk (shiftAlpha χ i) w :=
      green_in_chart ho hs hp pair h0 hx'
    have hαζ : shiftAlpha χ i = (Real.exp (-β i) : ℂ) * shiftDirection c Γ s g χ i :=
      shiftAlpha_eq c Γ s g χ i
    rw [hαζ] at hv
    have hpois := poisson_estimates hζ (mul_pos ht hθ) hw' (hβ i hi')
      ((hβσ i hi').trans hsmallt)
    have hKeq : shiftPoissonKernel c Γ s g χ i =
        (1 - ‖w‖ ^ 2) / ‖shiftDirection c Γ s g χ i - w‖ ^ 2 := rfl
    refine ⟨hw', hpois.1, hpois.2.1, ?_, ?_, ?_⟩
    · rw [hKeq, hv]
      exact hpois.2.2.1
    · rw [hv]
      exact hpois.2.2.2.1
    · rw [hv]
      exact hpois.2.2.2.2
  unfold Specs.YeChenExp.COneShift.OneShiftBounds
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hf, hle, hh⟩ := hret i hi
    exact ⟨hf, hle, hh.trans (mul_le_mul_of_nonneg_right hCK (hβ₀ i))⟩
  · intro i hi
    obtain ⟨hw, hPl, hPu, herr, hvl, hvu⟩ := hchart i hi
    have hat' : a₀ ≤ t / 2 := hat.trans (by linarith)
    have hat'' : a₀ ≤ t := hat'.trans (by linarith)
    have he₁ : 2 / (t * θ) = (2 / t) / θ := by ring
    have he₂ : 160 * β i / (t * θ) ^ 2 = (160 / t ^ 2) * β i / θ ^ 2 := by ring
    have he₃ : 8 * β i / (t * θ) = (8 / t) * β i / θ := by ring
    refine ⟨(ENNReal.ofReal_le_ofReal (by gcongr)).trans (hY i hi),
      hw.trans (by gcongr), le_trans ?_ hPl, hPu.trans ?_,
      herr.trans ?_, le_trans ?_ hvl, hvu.trans ?_, hv_small i hi⟩
    · calc
        a₀ * θ ≤ (t / 2) * θ := by gcongr
        _ = _ := by ring
    · change 2 / (t * θ) ≤ C / θ
      rw [he₁]
      apply div_le_div_of_nonneg_right _ hθ.le
      exact (div_le_div_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 8) ht.le).trans hCV
    · change 160 * β i / (t * θ) ^ 2 ≤ C * σ / θ ^ 2
      rw [he₂]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul hCE (hβσ i (by have := hvail i hi; omega)) (hβ₀ i)
        ((div_nonneg (by norm_num) (sq_nonneg _)).trans hCE)
    · calc
        a₀ * θ * β i ≤ (t / 32) * θ * β i :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hat hθ.le) (hβ₀ i)
        _ = _ := by ring
    · change 8 * β i / (t * θ) ≤ C * β i / θ
      rw [he₃]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCV (hβ₀ i)) hθ.le
  · intro i hi hj'
    change j₁ - b ≤ i at hi
    change i ≤ j₂ + b at hj'
    let B := ∑ j ∈ Finset.range i, β (j + b) ^ 2
    have hB : κ / 2 * E ≤ B := by
      have hh := (hside i hi hj').1
      have hh' := (hblock 0 (by omega)).trans hsmallκ
      rw [Nat.zero_add] at hh'
      have h0P : P 0 = 0 := by simp [P, shiftPrefixEnergy, Specs.YeChenExp.CShiftData.shiftPrefixEnergy]
      have hp := hP (show i ≤ b + i by omega)
      change κ / 2 * E ≤ B
      rw [show B = P (b + i) - P b from prefix_shift _ _]
      linarith
    have hExp : 1 - e i ≤ Real.exp (-gain * B) :=
      exponential_deficit (e := e) (w := fun j => β (j + b) ^ 2)
        ((hcmp'' 0 (hvail 0 (by omega))).2.1.le)
        (fun j hj => (hcmp'' j (hvail j (hj.trans hj'))).2.2.1)
        (fun j hj => (hcmp'' j (hvail j (by omega))).2.2.2.2.2.2
          (show j + b < g.N by have := hvail i hj'; omega) (hv_small j (by omega)))
    have helo : R * θ ≤ e i := by
      have hL : m * E ≤ gain * B := by
        dsimp [m]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hB hgain.le
      have he' := Real.exp_le_exp.mpr (neg_le_neg hL)
      have hgap := exp_gap (x := m * E) (K := m * E₀) (by positivity) (by gcongr)
      have heq : m * E / (1 + m * E₀) = R * θ := by
        dsimp only [R]
        rw [← hθeq]
        ring
      rw [heq] at hgap
      simp only [neg_mul] at hExp
      linarith
    exact ⟨hB, hExp.trans (Real.exp_le_exp.mpr (by
      have hnn : 0 ≤ B := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hag hnn])),
      (mul_le_mul_of_nonneg_right haR hθ.le).trans helo⟩


/-- Single-shift estimates on the progression selected by the middle-third argument. -/
theorem one_shift_middle_family : Specs.YeChenExp.COneShift.one_shift_middle_family_type := by
  obtain ⟨ε, j₀, C₀, κ, hε, hj₀, hC₀, hκ, hmiddle⟩ := shift_middle_family
  obtain ⟨j₁, hj₁, hshift⟩ := one_shift_family ε κ (2 * C₀) hε hκ (by positivity)
  refine ⟨ε, κ, min j₀ j₁, hε, hκ, lt_min hj₀ hj₁, ?_⟩
  intro E₀ hE₀
  obtain ⟨a, C, ha, hC, hone⟩ := hshift E₀ hE₀
  refine ⟨a, C, ha, hC, ?_⟩
  intro l p cs Γs S hcomp hpE hpj
  obtain ⟨g, hdata, _, henergy, _⟩ :=
    hmiddle l p cs Γs S hcomp (hpj.trans (min_le_left ..))
  refine ⟨g, ?_, henergy⟩
  filter_upwards [hdata, hone l p cs Γs S hcomp hpE (hpj.trans (min_le_right ..))] with n hm hs
  dsimp only at hm hs ⊢
  obtain ⟨hT, hg, _, _, _, hcover, ⟨χ, hχ⟩, hblock, hnon, hmove, hside, _, hshort⟩ := hm
  let c := cs n
  let Γ := Γs n
  let j := Specs.YeChenExp.CShiftData.shiftMiddleLast c Γ (S n) (g n)
  let b := Specs.YeChenExp.CShiftData.shiftBlock (g n)
  have hj : j ∈ shiftMiddle c Γ (S n) (g n) := by
    change Specs.YeChenExp.CShiftData.shiftMiddleLast c Γ (S n) (g n) ∈ _
    rw [Specs.YeChenExp.CShiftData.shiftMiddleLast, dite_eq_left hnon]
    exact Finset.max'_mem _ _
  have he := (hmove j hj).2
  have hb : j + 2 * b ≤ (g n).N := by
    apply le_trans _ he
    gcongr
    omega
  have hblock' i (hi : i + b ≤ (g n).N) :
      shiftPrefixEnergy c Γ (S n) (g n) (i + b) -
        shiftPrefixEnergy c Γ (S n) (g n) i ≤
        2 * C₀ * shiftSigma c Γ (S n) ^ (1 / 2 : ℝ) := by
    have hbound := hblock 1 (by omega) i (by simpa only [one_mul] using hi)
    simp only [one_mul, Nat.cast_add, Nat.cast_one] at hbound
    have hP := monotone_nat_of_le_succ (f := shiftPrefixEnergy c Γ (S n) (g n)) (by
      intro j
      change (∑ k ∈ Finset.range j, shiftHeight c Γ (S n) (g n) k ^ 2) ≤
        ∑ k ∈ Finset.range (j + 1), shiftHeight c Γ (S n) (g n) k ^ 2
      rw [Finset.sum_range_succ]
      exact le_add_of_nonneg_right (sq_nonneg _))
    calc
      _ ≤ shiftPrefixEnergy c Γ (S n) (g n) (i + b + 1) -
          shiftPrefixEnergy c Γ (S n) (g n) i := sub_le_sub_right (hP (by omega)) _
      _ ≤ C₀ * (1 + 1) * shiftSigma c Γ (S n) ^ (1 / 2 : ℝ) := hbound
      _ = _ := by ring
  exact ⟨hT, hg, hcover, hnon, hmove, hshort, χ, hχ,
    hs (g n) χ hT hg hcover hχ hnon hb hblock' hside⟩

theorem one_shift : Specs.YeChenExp.COneShift.one_shift_type := by
  intro ε κ D hε hκ hD
  obtain ⟨j₀, hj₀, hshift⟩ := one_shift_family ε κ D hε hκ hD
  refine ⟨j₀, hj₀, ?_⟩
  intro E₀ hE₀
  obtain ⟨a, C, ha, hC, hfamily⟩ := hshift E₀ hE₀
  refine ⟨a, C, ha, hC, ?_⟩
  intro l p c Γ S hcomp hpE hpJ
  exact hfamily l p (fun _ => c) (fun _ => Γ) S hcomp hpE hpJ

theorem one_shift_middle : Specs.YeChenExp.COneShift.one_shift_middle_type := by
  obtain ⟨ε, κ, j₀, hε, hκ, hj₀, hshift⟩ := one_shift_middle_family
  refine ⟨ε, κ, j₀, hε, hκ, hj₀, ?_⟩
  intro E₀ hE₀
  obtain ⟨a, C, ha, hC, hfamily⟩ := hshift E₀ hE₀
  refine ⟨a, C, ha, hC, ?_⟩
  intro l p c Γ S hcomp hpE hpJ
  exact hfamily l p (fun _ => c) (fun _ => Γ) S hcomp hpE hpJ

end YeChenExp
