import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CLocalWidth
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CWidthDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CStep
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Poisson
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Batteries.Tactic.OpenPrivate

noncomputable section

open Function Set D12Complex
open scoped ENNReal

namespace YeChenExp

open Specs.YeChenExp.CLocalWidth
open private zero_mem_unitDisk isOpen_unitDisk holomorphic_comp from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk
open private f_differentiable f_lagPoint lagPiece_mapsTo_iterate lagPiece_step_factor
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CStep
open private iterate_lagPoint iterate_exponential_ne_zero from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHeightDef
open private disk_simplyConnected plane_cover_of_pair plane_cover_mapsTo from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MetricLaws
open private unitDisk_hyperbolic from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic
open private sinh_exp_difference from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLoss

private theorem lagPoint_mem {c x : ℂ} {Γ : Set ℂ} {q m i : ℕ}
    (h : PuzzleAdmissible c Γ x q m) (hi : i ≤ q) :
    lagPoint c x q i ∈ lagPiece c Γ x q m i :=
  mem_connectedComponentIn (h i hi)

private theorem lagComponent {c x : ℂ} {Γ : Set ℂ} {q m i : ℕ} {y : ℂ}
    (hb : PuzzleBoundary c Γ) (h : PuzzleAdmissible c Γ x q m) (hi : i ≤ q)
    (hy : y ∈ lagPiece c Γ x q m i) :
    IsRiemannComponent (lagPiece c Γ x q m i) y ∧
      connectedComponentIn (lagPiece c Γ x q m i) y = lagPiece c Γ x q m i := by
  obtain ⟨hd, hs, hp⟩ := puzzlePiece_domain hb (h i hi)
  exact ⟨isRiemannComponent_of_domain hd.2.1 hs hp hy,
    hs.isPathConnected.isConnected.isPreconnected.connectedComponentIn hy⟩

/-- Multiplying the one-step factors cancels the conformal radii at intermediate lags. -/
private theorem iterateChart_deriv_zero {c x : ℂ} {Γ : Set ℂ} {q m i k : ℕ} {χ ψ : ℂ → ℂ}
    (hb : PuzzleBoundary c Γ) (h : PuzzleAdmissible c Γ x q m) (hi : i ≤ q)
    (hχ : IsLagRiemannPair c Γ x q m i χ ψ) (hk : k ≤ i) :
    ‖deriv ((f c)^[i - k] ∘ χ) 0‖ = lagRadius c Γ x q m k *
      ∏ j ∈ Finset.Ico k i, B (lagHeight c Γ x q m j).toReal := by
  induction hk using Nat.decreasingInduction with
  | self =>
    obtain ⟨hR, hc⟩ := lagComponent hb h hi (lagPoint_mem h hi)
    have hr := conformalRadius_eq_norm_deriv hR (hc.symm ▸ hχ.1) hχ.2
    simpa [lagRadius, Specs.YeChenExp.CHeightDef.lagRadius] using hr.symm
  | of_succ k hk ih =>
    have hkq : k < q := hk.trans_le hi
    have hR := (lagComponent hb h (Nat.le_of_lt hkq) (lagPoint_mem h (Nat.le_of_lt hkq))).1
    have hstep := (lagPiece_step_factor hb h hkq (lagPoint_mem h hkq)).2
    rw [f_lagPoint hkq] at hstep
    change ‖deriv (f c) (lagPoint c x q (k + 1))‖ * lagRadius c Γ x q m (k + 1) /
      lagRadius c Γ x q m k = B (lagHeight c Γ x q m k).toReal at hstep
    have heval : (f c)^[i - (k + 1)] (χ 0) = lagPoint c x q (k + 1) := by
      rw [hχ.2, iterate_lagPoint c x hk hi]
    rw [show i - k = i - (k + 1) + 1 by omega, iterate_succ', comp_assoc,
      deriv_comp 0 (f_differentiable c _) (((f_differentiable c).iterate _ _).comp _
        (hχ.1.1.2 0 zero_mem_unitDisk)), norm_mul, comp_apply, heval,
      ih, Finset.prod_eq_prod_Ico_succ_bot hk]
    have hp : 0 < lagRadius c Γ x q m k := conformalRadius_pos hR
    rw [← mul_assoc, (div_eq_iff hp.ne').mp hstep]
    ring

theorem additiveLagMap_deriv_zero : additiveLagMap_deriv_zero_type := by
  intro c x Γ q m i χ ψ hb h hi hχ
  change ‖deriv (fun z => ((f c)^[i] ∘ χ) z - lagPoint c x q 0) 0‖ = additiveWidth c Γ x q m i
  rw [deriv_sub_const]
  simpa only [additiveWidth, Nat.sub_zero, Finset.range_eq_Ico] using
    iterateChart_deriv_zero hb h hi hχ (Nat.zero_le i)

theorem relativeLagMap_exp : relativeLagMap_exp_type := by
  intro c x Γ q m i χ ψ hip hi _ z
  have hmark := f_lagPoint (c := c) (x := x) (i := 0) (q := q) (by omega)
  change (f c)^[i] (χ z) = lagPoint c x q 0 *
    Complex.exp ((f c)^[i - 1] (χ z) - lagPoint c x q 1)
  rw [← hmark]
  change _ = (c * Complex.exp (lagPoint c x q 1)) * Complex.exp _
  rw [mul_assoc, ← Complex.exp_add]
  rw [show lagPoint c x q 1 + ((f c)^[i - 1] (χ z) - lagPoint c x q 1) =
    (f c)^[i - 1] (χ z) by abel]
  conv_lhs => rw [show i = i - 1 + 1 by omega, iterate_succ_apply']
  rfl

private theorem centered_chart_height {c x : ℂ} {Γ : Set ℂ} {q m : ℕ} {φ η : ℂ → ℂ}
    (hb : PuzzleBoundary c Γ) (h : PuzzleAdmissible c Γ x q m) (hq : 0 < q)
    (hφ : BiholomorphicPair unitDisk (lagPiece c Γ x q m 0) φ η) (hφ0 : φ 0 = 0) :
    let y := lagPoint c x q 0
    let p := η y
    0 < ‖p‖ ∧ ‖p‖ < 1 ∧
    ‖p‖ = Real.exp (-(lagHeight c Γ x q m 0).toReal) ∧
    lagRadius c Γ x q m 0 = ‖deriv φ p‖ * (1 - ‖p‖ ^ 2) := by
  let y := lagPoint c x q 0
  let p := η y
  have hy : y ∈ lagPiece c Γ x q m 0 := lagPoint_mem h (Nat.zero_le q)
  have hyne : y ≠ 0 := by
    change (f c)^[q - 0] x ≠ 0
    exact iterate_exponential_ne_zero hb.1 (by omega) x
  have hpy : φ p = y := hφ.2.2.2.2.2 hy
  have hp := hφ.2.2.2.1 hy
  have hpn : 0 < ‖p‖ := norm_pos_iff.mpr (fun hz => hyne (by rw [← hpy, hz, hφ0]))
  obtain ⟨hR, hc⟩ := lagComponent hb h (Nat.zero_le q) (hφ0 ▸ hφ.2.2.1 zero_mem_unitDisk)
  have hg : (lagHeight c Γ x q m 0).toReal = -Real.log ‖p‖ :=
    planeGreen_eq_riemann hR (hc.symm ▸ hφ) hφ0 (hc.symm ▸ hy) hyne
  refine ⟨hpn, by simpa [unitDisk, Specs.YeChenExp.Base.unitDisk,
    Specs.YeChenExp.Base.disk, Metric.mem_ball, dist_zero_right] using hp, ?_, ?_⟩
  · rw [hg, neg_neg, Real.exp_log hpn]
  · obtain ⟨hRy, hcy⟩ := lagComponent hb h (Nat.zero_le q) hy
    have hD := isRiemannComponent_of_domain isOpen_unitDisk
      (by exact disk_simplyConnected) (by
        intro hd
        have : (1 : ℂ) ∈ unitDisk := hd ▸ mem_univ 1
        simp [unitDisk, Specs.YeChenExp.Base.unitDisk, Specs.YeChenExp.Base.disk] at this) hp
    have hcD := disk_simplyConnected.isPathConnected.isConnected.isPreconnected.connectedComponentIn hp
    have hRy' : IsRiemannComponent (lagPiece c Γ x q m 0) (φ p) := hpy.symm ▸ hRy
    have hr := conformalRadius_covariance hD hRy'
      (f := φ) ⟨η, by rw [hpy, hcD, hcy]; exact hφ⟩
    change conformalRadius _ (φ p) = _ at hr
    rw [hpy, conformalRadius_unitDisk hp] at hr
    exact hr

theorem relativeLagMap_deriv_zero : relativeLagMap_deriv_zero_type := by
  intro c x Γ q m i χ ψ φ η hb h hip hi hχ hc hφ hφ0
  let y := lagPoint c x q 0
  let p := η y
  let t := (lagHeight c Γ x q m 0).toReal
  have hφ' := hc.symm ▸ hφ
  obtain ⟨hp, hp1, hpt, hr⟩ := centered_chart_height hb h (by omega) hφ' hφ0
  change ‖p‖ = Real.exp (-t) at hpt
  change ‖p‖ = Real.exp (-t) ∧ ‖deriv (relativeLagMap c x q i χ) 0‖ =
    2 * ‖p * deriv φ p / φ p‖ * relativeWidth c Γ x q m i
  refine ⟨hpt, ?_⟩
  have ht : 0 < t := by
    have he : Real.exp (-t) < Real.exp 0 := by simpa [← hpt] using hp1
    linarith [Real.exp_lt_exp.mp he]
  have hpy : φ p = y := hφ'.2.2.2.2.2 (lagPoint_mem h (Nat.zero_le q))
  have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr
    (iterate_exponential_ne_zero hb.1 (by omega : 0 < q - 0) x)
  let L := relativeLagMap c x q i χ
  have hL0 : L 0 = 0 := by
    change (f c)^[i - 1] (χ 0) - lagPoint c x q 1 = 0
    rw [hχ.2, iterate_lagPoint c x hip hi, sub_self]
  have hLd : DifferentiableAt ℂ L 0 :=
    (((f_differentiable c).iterate _ _).comp 0 (hχ.1.1.2 0 zero_mem_unitDisk)).sub_const _
  have hfun : (f c)^[i] ∘ χ = fun z => y * Complex.exp (L z) :=
    funext (relativeLagMap_exp hip hi hχ)
  have hder := (((Complex.hasDerivAt_exp (L 0)).comp 0 hLd.hasDerivAt).const_mul y).deriv
  rw [hL0, Complex.exp_zero, one_mul] at hder
  have he := additiveLagMap_deriv_zero hb h hi hχ
  change ‖deriv (fun z => ((f c)^[i] ∘ χ) z - y) 0‖ = _ at he
  rw [deriv_sub_const, hfun] at he
  change ‖deriv (fun z => y * Complex.exp (L z)) 0‖ = _ at he
  change deriv (fun z => y * Complex.exp (L z)) 0 = y * deriv L 0 at hder
  rw [hder, norm_mul] at he
  change ‖y‖ * ‖deriv L 0‖ = lagRadius c Γ x q m 0 *
    ∏ j ∈ Finset.range i, B (lagHeight c Γ x q m j).toReal at he
  rw [hr, Finset.range_eq_Ico, Finset.prod_eq_prod_Ico_succ_bot (by omega : 0 < i)] at he
  change ‖y‖ * ‖deriv L 0‖ = ‖deriv φ p‖ * (1 - ‖p‖ ^ 2) *
    (B t * ∏ j ∈ Finset.Ico 1 i, B (lagHeight c Γ x q m j).toReal) at he
  rw [hpt, sinh_exp_difference]
    at he
  change ‖deriv L 0‖ = 2 * ‖p * deriv φ p / φ p‖ *
    (t * ∏ j ∈ Finset.Ico 1 i, B (lagHeight c Γ x q m j).toReal)
  rw [norm_div, norm_mul, hpy, hpt]
  apply (mul_right_inj' hyn).mp
  rw [he]
  change _ * ((if t = 0 then 1 else t / Real.sinh t) * _) = _
  rw [ite_eq_right ht.ne']
  field_simp [hyn, (Real.sinh_pos_iff.mpr ht).ne']


private theorem B_positive (t : ℝ) (ht : 0 ≤ t) : 0 < B t := by
  change 0 < (if t = 0 then 1 else t / Real.sinh t)
  split_ifs with hz
  · exact zero_lt_one
  · exact div_pos (lt_of_le_of_ne ht (Ne.symm hz))
      (Real.sinh_pos_iff.mpr (lt_of_le_of_ne ht (Ne.symm hz)))

private theorem relativeWidth_nonneg (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m i : ℕ) :
    0 ≤ relativeWidth c Γ x q m i :=
  mul_nonneg ENNReal.toReal_nonneg
    (Finset.prod_nonneg fun _ _ => (B_positive _ ENNReal.toReal_nonneg).le)

private theorem norm_le_half_of_height {r t : ℝ} (ht : 1 ≤ t) (hr : r = Real.exp (-t)) :
    r ≤ 1 / 2 := by
  have hx : 2 ≤ Real.exp t := (by linarith : (2 : ℝ) ≤ t + 1) |>.trans (Real.add_one_le_exp t)
  rw [hr, Real.exp_neg]
  exact inv_le_comm₀ (Real.exp_pos t) (by norm_num) |>.2 (by simpa using hx)

private theorem terminal_chart {c x : ℂ} {Γ : Set ℂ} {q m : ℕ}
    (hb : PuzzleBoundary c Γ) (h : PuzzleAdmissible c Γ x q m)
    (hc : lagPiece c Γ x q m 0 = centralPiece c Γ m) :
    ∃ φ η, BiholomorphicPair unitDisk (centralPiece c Γ m) φ η ∧ φ 0 = 0 := by
  have hz : (0 : ℂ) ∈ lagPiece c Γ x q m 0 :=
    hc.symm ▸ mem_connectedComponentIn (by
      have hy := lagPoint_mem h (Nat.zero_le q)
      exact connectedComponentIn_nonempty_iff.mp ⟨_, hc ▸ hy⟩)
  obtain ⟨hr, he⟩ := lagComponent hb h (Nat.zero_le q) hz
  obtain ⟨_, hp, hp0, _⟩ := normalized_riemann_pair hr
  exact ⟨_, _, (he.trans hc) ▸ hp, hp0⟩

private theorem relative_ratio_bounds :
    ∃ a b C : ℝ, 0 < a ∧ 0 < b ∧ 0 < C ∧
      ∀ (φ : ℂ → ℂ), UnivalentOn unitDisk φ → φ 0 = 0 →
      ∀ p : ℂ, 0 < ‖p‖ → ‖p‖ ≤ 1 / 2 →
        a ≤ ‖p * deriv φ p / φ p‖ ∧ ‖p * deriv φ p / φ p‖ ≤ b ∧
        |‖p * deriv φ p / φ p‖ - 1| ≤ C * ‖p‖ := by
  obtain ⟨a, b, ha, hb, htwo⟩ := koebe_twoPoint (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨C, hC, hclose⟩ := koebe_halfDiskQuotients
  refine ⟨a / b, b / a, (2 * C) / a, div_pos ha hb, div_pos hb ha, by positivity, ?_⟩
  intro φ hφ h0 p hp hp1
  have hzero : (0 : ℂ) ∈ Metric.closedBall 0 ((1 / 2 : ℝ) * 1) := by simp
  have hpoint : p ∈ Metric.closedBall 0 ((1 / 2 : ℝ) * 1) := by simpa only [mul_one, Metric.mem_closedBall, dist_zero_right] using hp1
  have hpne := norm_pos_iff.mp hp
  obtain ⟨hder, hslope⟩ := htwo φ 0 1 zero_lt_one hφ 0 hzero p hpoint
  have hslope := hslope (Ne.symm hpne)
  rw [h0, sub_zero, sub_zero] at hslope
  have hdz : deriv φ 0 ≠ 0 := by
    intro hd
    have hs := hslope.2
    rw [hd, norm_zero, mul_zero, norm_le_zero_iff, div_eq_zero_iff] at hs
    have hpD : p ∈ unitDisk := by
      change dist p 0 < 1
      rw [dist_zero_right]
      linarith
    exact hpne (hφ.2 hpD zero_mem_unitDisk ((hs.resolve_right hpne).trans h0.symm))
  let A := deriv φ p / deriv φ 0
  let D := (φ p / p) / deriv φ 0
  have hdpos := norm_pos_iff.mpr hdz
  have hA : a ≤ ‖A‖ ∧ ‖A‖ ≤ b := by
    dsimp [A]
    rw [norm_div]
    constructor
    · exact (le_div_iff₀ hdpos).mpr hder.1
    · exact (div_le_iff₀ hdpos).mpr hder.2
  have hD : a ≤ ‖D‖ ∧ ‖D‖ ≤ b := by
    dsimp only [D]
    rw [norm_div]
    constructor
    · exact (le_div_iff₀ hdpos).mpr hslope.1
    · exact (div_le_iff₀ hdpos).mpr hslope.2
  have hd : 0 < ‖D‖ := ha.trans_le hD.1
  have he : p * deriv φ p / φ p = A / D := by
    dsimp [A, D]
    by_cases hφp : φ p = 0
    · simp [hφp]
    · field_simp [hpne, hdz, hφp]
  rw [he]
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_div]
    apply (le_div_iff₀ hd).mpr
    exact (mul_le_mul_of_nonneg_left hD.2 (by positivity)).trans
      (by rw [div_mul_cancel₀ _ hb.ne']; exact hA.1)
  · rw [norm_div]
    apply (div_le_iff₀ hd).mpr
    exact hA.2.trans (calc
      b = (b / a) * a := (div_mul_cancel₀ _ ha.ne').symm
      _ ≤ (b / a) * ‖D‖ := mul_le_mul_of_nonneg_left hD.1 (by positivity))
  · obtain ⟨hAc, hDc⟩ := hclose φ 0 1 zero_lt_one hφ 0
      (by simp) p (by simpa using hpoint)
    have hAc : ‖A - 1‖ ≤ C * ‖p‖ := by simpa [A] using hAc
    have hDc : ‖D - 1‖ ≤ C * ‖p‖ := by
      simpa [D, h0] using hDc (Ne.symm hpne)
    calc
      |‖A / D‖ - 1| ≤ ‖A / D - 1‖ := by simpa using abs_norm_sub_norm_le (A / D) 1
      _ = ‖A - D‖ / ‖D‖ := by
        have heq : A / D - 1 = (A - D) / D := by
          rw [sub_div, div_self (norm_pos_iff.mp hd)]
        rw [heq]
        exact norm_div _ _
      _ ≤ (‖A - 1‖ + ‖D - 1‖) / ‖D‖ := by
        apply div_le_div_of_nonneg_right _ hd.le
        simpa only [sub_sub_sub_cancel_right, norm_sub_rev D 1] using norm_sub_le (A - 1) (D - 1)
      _ ≤ (2 * C) / a * ‖p‖ := by
        apply (div_le_iff₀ hd).mpr
        calc
          ‖A - 1‖ + ‖D - 1‖ ≤ (2 * C) * ‖p‖ := by linarith
          _ = ((2 * C) / a * ‖p‖) * a := by field_simp
          _ ≤ ((2 * C) / a * ‖p‖) * ‖D‖ :=
            mul_le_mul_of_nonneg_left hD.1 (by positivity)

theorem relativeLagMap_deriv_error : relativeLagMap_deriv_error_type := by
  obtain ⟨a, b, C, ha, hb, hC, hr⟩ := relative_ratio_bounds
  refine ⟨2 * C, by positivity, ?_⟩
  intro c x Γ q m i χ ψ hΓ h hip hi hχ hc ht
  obtain ⟨φ, η, hφ, hφ0⟩ := terminal_chart hΓ h hc
  obtain ⟨hpt, he⟩ := relativeLagMap_deriv_zero hΓ h hip hi hχ hc hφ hφ0
  let p := η (lagPoint c x q 0)
  change ‖p‖ = Real.exp (-(lagHeight c Γ x q m 0).toReal) at hpt
  have hp : 0 < ‖p‖ := hpt.symm ▸ Real.exp_pos _
  have hφu : UnivalentOn unitDisk φ := ⟨hφ.1, hφ.2.2.2.2.1.injOn⟩
  have hratio := (hr φ hφu hφ0 p hp (norm_le_half_of_height ht hpt)).2.2
  change ‖deriv (relativeLagMap c x q i χ) 0‖ =
    2 * ‖p * deriv φ p / φ p‖ * relativeWidth c Γ x q m i at he
  change |‖deriv (relativeLagMap c x q i χ) 0‖ - 2 * relativeWidth c Γ x q m i| ≤
    2 * C * Real.exp (-(lagHeight c Γ x q m 0).toReal) * relativeWidth c Γ x q m i
  rw [he, show 2 * ‖p * deriv φ p / φ p‖ * relativeWidth c Γ x q m i -
      2 * relativeWidth c Γ x q m i =
      2 * (‖p * deriv φ p / φ p‖ - 1) * relativeWidth c Γ x q m i from by ring]
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_nonneg (relativeWidth_nonneg c Γ x q m i), ← hpt]
  simp only [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa only [mul_assoc] using (mul_le_mul_of_nonneg_right hratio
    (relativeWidth_nonneg c Γ x q m i))


private theorem norm_mem_unitDisk {z : ℂ} : z ∈ unitDisk ↔ ‖z‖ < 1 := by
  change dist z 0 < 1 ↔ _
  rw [dist_zero_right]

private theorem small_disk_hyperbolic {R s : ℝ} (hR1 : R < 1) (hs : 0 < s) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Metric.closedBall (0 : ℂ) R, ∀ w ∈ disk z r,
      w ∈ unitDisk ∧ hyperbolicDistance unitDisk z w < ENNReal.ofReal s := by
  let t := Real.tanh (s / 2)
  have ht : 0 < t := by
    rw [show t = Real.sinh (s / 2) / Real.cosh (s / 2) from Real.tanh_eq_sinh_div_cosh _]
    exact div_pos (Real.sinh_pos_iff.mpr (by linarith)) (Real.cosh_pos _)
  have ht1 : t < 1 := Real.tanh_lt_one _
  let r := (1 - R) * t
  refine ⟨r, by dsimp [r]; positivity, ?_⟩
  intro z hz w hw
  have hzn : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall] using hz
  have hwd : ‖w - z‖ < r := by simpa only [dist_eq_norm] using Metric.mem_ball.mp hw
  have hrl : r < 1 - R := by dsimp [r]; nlinarith only [mul_lt_mul_of_pos_left ht1 (sub_pos.mpr hR1)]
  have hwn : ‖w‖ < 1 := by linarith [norm_sub_norm_le w z]
  refine ⟨norm_mem_unitDisk.mpr hwn, ?_⟩
  have hprod : ‖star z * w‖ ≤ R := by
    rw [norm_mul, norm_star]
    exact (mul_le_mul_of_nonneg_left hwn.le (norm_nonneg z)).trans (by simpa)
  have hden : 1 - R ≤ ‖1 - star z * w‖ := by
    have := norm_sub_norm_le (1 : ℂ) (star z * w)
    rw [norm_one] at this
    linarith
  have hphi : ‖DiskPhi z w‖ < t := by
    change ‖(w - z) / (1 - star z * w)‖ < t
    rw [norm_div, div_lt_iff₀ ((sub_pos.mpr hR1).trans_le hden)]
    exact hwd.trans_le (by rw [mul_comm t]; exact mul_le_mul_of_nonneg_right hden ht.le)
  change Specs.YeChenExp.Geometry.hyperbolicDistance unitDisk z w < _
  rw [hyperbolicDistance_unitDisk (norm_mem_unitDisk.mpr (hzn.trans_lt hR1))
    (norm_mem_unitDisk.mpr hwn)]
  apply (ENNReal.ofReal_lt_ofReal_iff hs).mpr
  have hh := Real.artanh_lt_artanh ((by norm_num : (-1 : ℝ) < 0).trans_le (norm_nonneg _)) ht1 hphi
  rw [show Real.artanh t = s / 2 from Real.artanh_tanh _] at hh
  linarith

private theorem exp_inj_dist {u v : ℂ} (h : Complex.exp u = Complex.exp v)
    (hd : dist u v < 2 * Real.pi) : u = v := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  by_cases hzero : n = 0
  · simpa [hzero] using hn
  have hnabs : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast (show (1 : ℤ) ≤ |n| from (Int.add_one_le_iff).mpr (abs_pos.mpr hzero))
  have hsub : u - v = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by rw [hn]; ring
  rw [dist_eq_norm, hsub, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_two, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_intCast] at hd
  exfalso
  nlinarith [mul_le_mul_of_nonneg_right hnabs (show 0 ≤ 2 * Real.pi by positivity)]

private theorem iterateChart_local_inj {R M : ℝ} (hR : 0 ≤ R) (hR1 : R < 1) (hM : 0 ≤ M) :
    ∃ r : ℝ, 0 < r ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) R, disk z r ⊆ unitDisk ∧
        ∀ {c x : ℂ} {Γ : Set ℂ} {q m i k : ℕ} {χ ψ : ℂ → ℂ},
          PuzzleBoundary c Γ → PuzzleAdmissible c Γ x q m → i ≤ q → k ≤ i →
          IsLagRiemannPair c Γ x q m i χ ψ →
          (∀ j ∈ Finset.Ico k i, (lagHeight c Γ x q m j).toReal ≤ M) →
          InjOn ((f c)^[i - k] ∘ χ) (disk z r) := by
  let K := Metric.closedBall (0 : ℂ) R
  have hK : K ⊆ unitDisk := fun z hz => norm_mem_unitDisk.mpr
    ((show ‖z‖ ≤ R by simpa [K, Metric.mem_closedBall] using hz).trans_lt hR1)
  obtain ⟨C, hC, hharnack⟩ := harnack_compact unitDisk
    ⟨⟨0, zero_mem_unitDisk⟩, isOpen_unitDisk,
      disk_simplyConnected.isPathConnected.isConnected.isPreconnected⟩ 0 zero_mem_unitDisk
    K (isCompact_closedBall 0 R) hK
  let s := Real.arsinh (Real.pi / (2 * (C * M + 1)))
  have hCM : 0 ≤ C * M := mul_nonneg (by linarith) hM
  have hs : 0 < s := Real.arsinh_pos_iff.mpr (by positivity)
  have hsinh : Real.sinh s = Real.pi / (2 * (C * M + 1)) := Real.sinh_arsinh _
  obtain ⟨r, hr, hsmall⟩ := small_disk_hyperbolic hR1 hs
  refine ⟨r, hr, fun z hz => ⟨fun w hw => (hsmall z hz w hw).1, ?_⟩⟩
  intro c x Γ q m i k χ ψ hb h hi hk hχ hheights
  induction hk using Nat.decreasingInduction with
  | self =>
    have hbase := hχ.1.2.2.2.2.1.injOn
    simpa using hbase.mono (fun w hw => (hsmall z hz w hw).1)
  | of_succ k hk ih =>
    let U := lagPiece c Γ x q m k
    let V := lagPiece c Γ x q m (k + 1)
    let P := (f c)^[i - (k + 1)] ∘ χ
    have hkq : k < q := hk.trans_le hi
    have ih' : InjOn P (disk z r) :=
      ih (fun j hj => hheights j (Finset.mem_Ico.mpr
        ⟨(Finset.mem_Ico.mp hj).1.trans' (Nat.le_succ k), (Finset.mem_Ico.mp hj).2⟩))
    have hPV : MapsTo P unitDisk V :=
      (lagPiece_mapsTo_iterate h hk hi).comp hχ.1.2.2.1
    have hPh : HolomorphicOn unitDisk P :=
      ⟨isOpen_unitDisk, fun w hw =>
        ((f_differentiable c).iterate _ _).comp _ (hχ.1.1.2 w hw)⟩
    have hstep := puzzlePiece_step (n := m + k) (z := lagPoint c x q (k + 1)) hb
      (by simpa only [Nat.add_assoc] using h (k + 1) (by omega))
    dsimp only at hstep
    rw [Nat.add_assoc] at hstep
    let U' := puzzlePiece c Γ (m + k) (f c (lagPoint c x q (k + 1)))
    change (0 ∉ U' → ∃ g, BiholomorphicPair V U' (f c) g) ∧
      (0 ∈ U' → V = f c ⁻¹' U' ∧ IsSimplyConnected V ∧
        PlaneHolomorphicCover V (U' \ {0}) (f c)) at hstep
    have heU : U' = U := by dsimp [U']; rw [f_lagPoint hkq]; rfl
    rw [heU] at hstep
    rw [show i - k = i - (k + 1) + 1 by omega, iterate_succ', comp_assoc]
    change InjOn (f c ∘ P) (disk z r)
    by_cases h0 : 0 ∈ U
    · -- Harnack bounds the real part at the center of the lifted hyperbolic ball.
      obtain ⟨hU, hsU, hpU⟩ := puzzlePiece_domain hb (h k hkq.le)
      have hc := (hstep.2 h0).2
      obtain ⟨φ, η, g, ginv, hφ, hφ0, hg, hmodel⟩ :=
        universal_cover_model hU.2.1 hsU hpU h0 hc.1 hc.2
      let F := g ∘ P
      have hFH : HolomorphicOn unitDisk F := holomorphic_comp hg.1 hPh hPV
      have hFm : MapsTo F unitDisk {w : ℂ | 0 < w.re} := hg.2.2.1.comp hPV
      have hplane : ∀ w ∈ ({w : ℂ | 0 < w.re} : Set ℂ),
          IsHyperbolicComponent {w : ℂ | 0 < w.re} w := by
        intro w hw
        have hproper : ({w : ℂ | 0 < w.re} : Set ℂ) ≠ univ := by
          intro he
          have hh : (0 : ℂ) ∈ ({w : ℂ | 0 < w.re} : Set ℂ) := he ▸ mem_univ 0
          simp at hh
        have hR := isRiemannComponent_of_domain hg.2.1.1 halfPlane_cover.1 hproper hw
        obtain ⟨_, hp, hp0, _⟩ := normalized_riemann_pair hR
        exact ⟨hg.2.1.1, _, plane_cover_of_pair hp, hp0⟩
      have hEq : ∀ w ∈ unitDisk, (F w).re = (movingLagHeight c Γ x q m i k χ w).toReal := by
        intro w hw
        have he := hmodel (hPV hw)
        change η (f c (P w)) = Complex.exp (-F w) at he
        have hy := (plane_cover_mapsTo hc.2) (hPV hw)
        have hy0 : f c (P w) ≠ 0 := by simpa using hy.2
        obtain ⟨hR, heq⟩ := lagComponent hb h hkq.le h0
        change BiholomorphicPair unitDisk (lagPiece c Γ x q m k) φ η at hφ
        have hyU : f c (P w) ∈ lagPiece c Γ x q m k := hy.1
        have hgreen := planeGreen_eq_riemann hR (heq.symm ▸ hφ) hφ0 (heq.symm ▸ hyU) hy0
        change (green U 0 (f c (P w))).toReal = _ at hgreen
        rw [he, Complex.norm_exp, Real.log_exp, Complex.neg_re, neg_neg] at hgreen
        change _ = (green U 0 ((f c)^[i - k] (χ w))).toReal
        rw [show i - k = i - (k + 1) + 1 by omega, iterate_succ_apply']
        exact hgreen.symm
      obtain ⟨hhar, hnon⟩ := movingLagHeight_harmonic hb h hk hi hχ
      have hheight := (hharnack _ hhar hnon z hz).2
      change (movingLagHeight c Γ x q m i k χ z).toReal ≤
        C * (movingLagHeight c Γ x q m i k χ 0).toReal at hheight
      rw [movingLagHeight_zero c Γ x q m i k χ ψ hk hi hχ] at hheight
      have hmax : (F z).re ≤ C * M := (hEq z (hK hz)).trans_le
        (hheight.trans (mul_le_mul_of_nonneg_left (hheights k (Finset.mem_Ico.mpr ⟨le_rfl, hk⟩))
          (by linarith)))
      have hball : ∀ w ∈ disk z r,
          F w ∈ disk (⟨(F z).re * Real.cosh s, (F z).im⟩ : ℂ) ((F z).re * Real.sinh s) := by
        intro w hw
        have hcontract := hyperbolicDistance_contract (x := z) (y := w)
          hFH hFm unitDisk_hyperbolic hplane
        have hmem := hcontract.trans_lt (hsmall z hz w hw).2
        change F w ∈ Specs.YeChenExp.Geometry.hyperbolicBall {w : ℂ | 0 < w.re}
          (F z) (ENNReal.ofReal s) at hmem
        rw [(hyperbolicBall_halfPlane 0 (F z) s hs.le).2 (hFm (hK hz))] at hmem
        simpa only [zero_add, sub_zero] using hmem
      intro a ha b hb' he
      apply ih' ha hb'
      apply hg.2.2.2.2.1.injOn (hPV (hsmall z hz a ha).1) (hPV (hsmall z hz b hb').1)
      have hea := hmodel (hPV (hsmall z hz a ha).1)
      have heb := hmodel (hPV (hsmall z hz b hb').1)
      change f c (P a) = f c (P b) at he
      have hexp : Complex.exp (-F a) = Complex.exp (-F b) :=
        hea.symm.trans ((congrArg η he).trans heb)
      have hdiam : dist (F a) (F b) < 2 * Real.pi := by
        have hsum := dist_triangle_right (F a) (F b)
          (⟨(F z).re * Real.cosh s, (F z).im⟩ : ℂ)
        have ha' := Metric.mem_ball.mp (hball a ha)
        have hb'' := Metric.mem_ball.mp (hball b hb')
        have hprod := mul_le_mul_of_nonneg_right hmax (Real.sinh_pos_iff.mpr hs).le
        rw [hsinh] at hprod ha' hb''
        have hrad : (C * M) * (Real.pi / (2 * (C * M + 1))) < Real.pi := by
          rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
          nlinarith [Real.pi_pos, mul_nonneg hCM Real.pi_pos.le]
        linarith
      change F a = F b
      exact neg_injective (exp_inj_dist hexp (by rwa [dist_neg_neg]))
    · obtain ⟨g, hg⟩ := hstep.1 h0
      exact (hg.2.2.2.2.1.injOn).comp ih' (fun w hw => hPV (hsmall z hz w hw).1)


private theorem local_koebe_chain {R r : ℝ} (hR : 0 ≤ R) (hR1 : R < 1) (hr : 0 < r) :
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧
    ∀ L : ℂ → ℂ, L 0 = 0 →
      (∀ z ∈ Metric.closedBall (0 : ℂ) R, UnivalentOn (disk z r) L) →
      ∀ z ∈ Metric.closedBall (0 : ℂ) R,
        A * ‖deriv L 0‖ ≤ ‖deriv L z‖ ∧
        ‖deriv L z‖ ≤ D * ‖deriv L 0‖ ∧ ‖L z‖ ≤ D * ‖deriv L 0‖ := by
  obtain ⟨a, b, ha, hb, hkoebe⟩ := koebe_twoPoint (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / r)
  have hNp : 0 < (N : ℝ) := (div_pos (by norm_num) hr).trans hN
  have hstep : 1 / (N : ℝ) < r / 2 := by
    have hNr := (div_lt_iff₀ hr).mp hN
    apply (div_lt_iff₀ hNp).mpr
    nlinarith only [hNr]
  refine ⟨a ^ N, b ^ N, by positivity, by positivity, ?_⟩
  intro L hL0 hL
  have hchain : ∀ z ∈ Metric.closedBall (0 : ℂ) R,
      a ^ N * ‖deriv L 0‖ ≤ ‖deriv L z‖ ∧ ‖deriv L z‖ ≤ b ^ N * ‖deriv L 0‖ := by
    intro z hz
    have hzn : ‖z‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    -- A fixed number of equal subdivisions suffices for every radius of the closed disk.
    let p (n : ℕ) : ℂ := ((n : ℝ) / (N : ℝ)) • z
    have hp (n : ℕ) (hn : n ≤ N) : p n ∈ Metric.closedBall (0 : ℂ) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      change ‖((n : ℝ) / (N : ℝ)) • z‖ ≤ R
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_right ((div_le_one hNp).mpr (by exact_mod_cast hn))
        (norm_nonneg _)).trans (by simpa only [one_mul] using hzn)
    have hdist (n : ℕ) : p (n + 1) ∈ Metric.closedBall (p n) ((1 / 2 : ℝ) * r) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      change ‖(((n + 1 : ℕ) : ℝ) / (N : ℝ)) • z - ((n : ℝ) / (N : ℝ)) • z‖ ≤ _
      rw [← sub_smul, Nat.cast_succ, ← sub_div, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc
        (1 / (N : ℝ)) * ‖z‖ ≤ 1 / (N : ℝ) := mul_le_of_le_one_right (by positivity) (hzn.trans hR1.le)
        _ ≤ (1 / 2 : ℝ) * r := by linarith
    have hp0 : p 0 = 0 := by simp [p]
    have hpN : p N = z := by
      change ((N : ℝ) / (N : ℝ)) • z = z
      rw [div_self hNp.ne', one_smul]
    have hcomp : ∀ n ≤ N, a ^ n * ‖deriv L 0‖ ≤ ‖deriv L (p n)‖ ∧
        ‖deriv L (p n)‖ ≤ b ^ n * ‖deriv L 0‖ := by
      intro n
      induction n with
      | zero => simp [hp0]
      | succ n ih =>
        intro hn
        have hn' : n ≤ N := (Nat.le_succ n).trans hn
        have hcenter : p n ∈ Metric.closedBall (p n) ((1 / 2 : ℝ) * r) :=
          Metric.mem_closedBall_self (by positivity)
        have hd := (hkoebe L (p n) r hr (hL _ (hp n hn')) _ hcenter _ (hdist n)).1
        obtain ⟨hl, hu⟩ := ih hn'
        constructor
        · calc
            a ^ (n + 1) * ‖deriv L 0‖ = a * (a ^ n * ‖deriv L 0‖) := by rw [pow_succ]; ring
            _ ≤ a * ‖deriv L (p n)‖ := mul_le_mul_of_nonneg_left hl ha.le
            _ ≤ _ := hd.1
        · calc
            ‖deriv L (p (n + 1))‖ ≤ b * ‖deriv L (p n)‖ := hd.2
            _ ≤ b * (b ^ n * ‖deriv L 0‖) := mul_le_mul_of_nonneg_left hu hb.le
            _ = b ^ (n + 1) * ‖deriv L 0‖ := by rw [pow_succ]; ring
    simpa only [hpN] using hcomp N le_rfl
  intro z hz
  obtain ⟨ha', hb'⟩ := hchain z hz
  refine ⟨ha', hb', ?_⟩
  have hdiff (w : ℂ) (hw : w ∈ Metric.closedBall (0 : ℂ) R) : DifferentiableAt ℂ L w :=
    (hL w hw).1.2 w (Metric.mem_ball_self hr)
  have hzero : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) R := Metric.mem_closedBall_self hR
  have hm := (convex_closedBall (0 : ℂ) R).norm_image_sub_le_of_norm_deriv_le hdiff
    (fun w hw => (hchain w hw).2) hzero hz
  rw [hL0, sub_zero, sub_zero] at hm
  have hzn : ‖z‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  exact hm.trans (mul_le_of_le_one_right (by positivity) (hzn.trans hR1.le))

private theorem lagMap_univalent {c x : ℂ} {Γ : Set ℂ} {q m i k : ℕ} {χ ψ : ℂ → ℂ}
    {z : ℂ} {r : ℝ} (hχ : IsLagRiemannPair c Γ x q m i χ ψ)
    (hsub : disk z r ⊆ unitDisk) (hinj : InjOn ((f c)^[i - k] ∘ χ) (disk z r)) :
    UnivalentOn (disk z r) (fun w => (f c)^[i - k] (χ w) - lagPoint c x q k) := by
  refine ⟨⟨Metric.isOpen_ball, fun w hw => ?_⟩, fun a ha b hb he => ?_⟩
  · exact (((f_differentiable c).iterate _ _).comp w (hχ.1.1.2 _ (hsub hw))).sub_const _
  · exact hinj ha hb (sub_left_inj.mp he)

theorem lagMap_local_bounds : lagMap_local_bounds_type := by
  intro K hK hKD M hM
  obtain ⟨R, hR, hR1, hKR⟩ : ∃ R : ℝ, 0 ≤ R ∧ R < 1 ∧
      K ⊆ Metric.closedBall (0 : ℂ) R := by
    by_cases he : K.Nonempty
    · obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn he (continuous_norm.continuousOn)
      exact ⟨‖z‖, norm_nonneg _, norm_mem_unitDisk.mp (hKD hz), fun w hw =>
        Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hmax hw)⟩
    · exact ⟨0, le_rfl, zero_lt_one, fun w hw => (he ⟨w, hw⟩).elim⟩
  obtain ⟨r, hr, hinj⟩ := iterateChart_local_inj hR hR1 hM
  obtain ⟨A, D, hA, hD, hdist⟩ := local_koebe_chain hR hR1 hr
  obtain ⟨a, b, _, ha, hb, _, hratio⟩ := relative_ratio_bounds
  let l := min A (A * (2 * a))
  let u := max D (D * (2 * b))
  refine ⟨r, l, u, hr, lt_min hA (by positivity), hD.trans_le (le_max_left _ _),
    fun z hz => (hinj z (hKR hz)).1, ?_⟩
  intro c x Γ q m i χ ψ hΓ hadm hi hχ hbounded
  have hbound (j : ℕ) (hj : j ∈ Finset.Ico 1 i) :
      (lagHeight c Γ x q m j).toReal ≤ M :=
    (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbounded j hj))
      ENNReal.ofReal_ne_top).mpr (hbounded j hj) |>.trans_eq (ENNReal.toReal_ofReal hM)
  constructor
  · intro hterminal
    let L := additiveLagMap c x q i χ
    have hL0 : L 0 = 0 := by
      change (f c)^[i - 0] (χ 0) - lagPoint c x q 0 = 0
      rw [hχ.2, iterate_lagPoint c x (Nat.zero_le i) hi, sub_self]
    have hLu (z : ℂ) (hz : z ∈ Metric.closedBall 0 R) : UnivalentOn (disk z r) L := by
      have hloss (j : ℕ) (hj : j ∈ Finset.Ico 0 i) :
          (lagHeight c Γ x q m j).toReal ≤ M := by
        by_cases hj0 : j = 0
        · subst j
          exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hterminal)
            ENNReal.ofReal_ne_top).mpr hterminal |>.trans_eq (ENNReal.toReal_ofReal hM)
        · exact hbound j (Finset.mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr hj0, (Finset.mem_Ico.mp hj).2⟩)
      exact lagMap_univalent (k := 0) hχ (hinj z hz).1
        ((hinj z hz).2 hΓ hadm hi (Nat.zero_le i) hχ hloss)
    have hder : ‖deriv L 0‖ = additiveWidth c Γ x q m i :=
      additiveLagMap_deriv_zero hΓ hadm hi hχ
    intro z hz
    change UnivalentOn (disk z r) L ∧ l * additiveWidth c Γ x q m i ≤ ‖deriv L z‖ ∧
      ‖deriv L z‖ ≤ u * additiveWidth c Γ x q m i ∧ ‖L z‖ ≤ u * additiveWidth c Γ x q m i
    obtain ⟨hl, hu, hv⟩ := hdist L hL0 hLu z (hKR hz)
    rw [← hder]
    exact ⟨hLu z (hKR hz), (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans hl,
      hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
      hv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
  · intro hip hc ht
    let L := relativeLagMap c x q i χ
    let W := relativeWidth c Γ x q m i
    have hW : 0 ≤ W := relativeWidth_nonneg c Γ x q m i
    have hL0 : L 0 = 0 := by
      change (f c)^[i - 1] (χ 0) - lagPoint c x q 1 = 0
      rw [hχ.2, iterate_lagPoint c x hip hi, sub_self]
    have hLu (z : ℂ) (hz : z ∈ Metric.closedBall 0 R) : UnivalentOn (disk z r) L :=
      lagMap_univalent (k := 1) hχ (hinj z hz).1 ((hinj z hz).2 hΓ hadm hi hip hχ hbound)
    obtain ⟨φ, η, hφ, hφ0⟩ := terminal_chart hΓ hadm hc
    obtain ⟨hp, he⟩ := relativeLagMap_deriv_zero hΓ hadm hip hi hχ hc hφ hφ0
    let p := η (lagPoint c x q 0)
    change ‖p‖ = Real.exp (-(lagHeight c Γ x q m 0).toReal) at hp
    change ‖deriv L 0‖ = 2 * ‖p * deriv φ p / φ p‖ * W at he
    obtain ⟨hlo, hup, _⟩ := hratio φ ⟨hφ.1, hφ.2.2.2.2.1.injOn⟩ hφ0 p
      (hp.symm ▸ Real.exp_pos _) (norm_le_half_of_height ht hp)
    have hlo' : (2 * a) * W ≤ ‖deriv L 0‖ := he ▸
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlo (by norm_num)) hW
    have hup' : ‖deriv L 0‖ ≤ (2 * b) * W := he ▸
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hup (by norm_num)) hW
    intro z hz
    change UnivalentOn (disk z r) L ∧ l * W ≤ ‖deriv L z‖ ∧
      ‖deriv L z‖ ≤ u * W ∧ ‖L z‖ ≤ u * W
    obtain ⟨hl, hu, hv⟩ := hdist L hL0 hLu z (hKR hz)
    have hlo'' : l * W ≤ A * ‖deriv L 0‖ := calc
      l * W ≤ (A * (2 * a)) * W := mul_le_mul_of_nonneg_right (min_le_right _ _) hW
      _ = A * ((2 * a) * W) := mul_assoc _ _ _
      _ ≤ A * ‖deriv L 0‖ := mul_le_mul_of_nonneg_left hlo' hA.le
    have hup'' : D * ‖deriv L 0‖ ≤ u * W := calc
      D * ‖deriv L 0‖ ≤ D * ((2 * b) * W) := mul_le_mul_of_nonneg_left hup' hD.le
      _ = (D * (2 * b)) * W := (mul_assoc _ _ _).symm
      _ ≤ u * W := mul_le_mul_of_nonneg_right (le_max_right _ _) hW
    exact ⟨hLu z (hKR hz), hlo''.trans hl, hu.trans hup'', hv.trans hup''⟩

end YeChenExp
