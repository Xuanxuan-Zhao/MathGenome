import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CShiftCompare
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CFiber
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CGain
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CProgression
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

noncomputable section

open Set Filter Function D12Complex
open scoped BigOperators ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp.CShiftCompare
open Specs.YeChenExp.CShiftData
open Specs.YeChenExp.Geometry (IsRiemannComponent normalizedRiemannPair conformalRadius)
local notation "𝔻₀" => Specs.YeChenExp.Base.unitDisk
local notation "G₀" => Specs.YeChenExp.Green.planeGreen
local notation "G∞" => Specs.YeChenExp.Green.planeGreenExtended
open Specs.YeChenExp.CGain (IsStep)

open private radius_ratio_bounds compare_marked_heights from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CGain
open private consecutive_pieces maxHeight_le_sigma from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CProgression

private theorem disk_green_height_bound {α w : ℂ} {β : ℝ}
    (hα : α ∈ 𝔻₀) (hw : w ∈ 𝔻₀)
    (hβ : ‖α‖ = Real.exp (-β)) (hsmall : β ≤ (1 - ‖w‖) / 2) :
    G₀ 𝔻₀ α w ≤ 8 * β / (1 - ‖w‖) := by
  have hnα : ‖α‖ < 1 := by
    change dist α 0 < 1 at hα
    rwa [dist_zero_right] at hα
  have hnw : ‖w‖ < 1 := by
    change dist w 0 < 1 at hw
    rwa [dist_zero_right] at hw
  let d := 1 - ‖w‖
  let A := ‖w - α‖
  let B := ‖1 - star α * w‖
  have hd : 0 < d := sub_pos.mpr hnw
  have hβ0 : 0 ≤ β := by
    have he : Real.exp (-β) ≤ Real.exp 0 := by simpa [← hβ] using hnα.le
    linarith [Real.exp_le_exp.mp he]
  have hαβ : 1 - ‖α‖ ≤ β := by
    rw [hβ]
    linarith [Real.add_one_le_exp (-β)]
  have hA : d / 2 ≤ A := by
    have h := norm_sub_norm_le α w
    rw [norm_sub_rev] at h
    change β ≤ d / 2 at hsmall
    dsimp [d, A] at *
    linarith
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by
    have h := norm_sub_norm_le (1 : ℂ) (star α * w)
    rw [norm_one, norm_mul, norm_star] at h
    have hprod : ‖α‖ * ‖w‖ < 1 :=
      (mul_le_of_le_one_right (norm_nonneg α) hnw.le).trans_lt hnα
    exact (sub_pos.mpr hprod).trans_le h
  have hsq : B ^ 2 - A ^ 2 = (1 - ‖α‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
    simp only [B, A, Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    ring
  have hα' : 1 - ‖α‖ ^ 2 ≤ 2 * β := by
    nlinarith [sq_nonneg (1 - ‖α‖)]
  have hw' : 1 - ‖w‖ ^ 2 ≤ 2 * d := by
    dsimp [d]
    nlinarith [sq_nonneg (1 - ‖w‖)]
  have hwp : 0 ≤ 1 - ‖w‖ ^ 2 := by
    nlinarith [mul_nonneg (norm_nonneg w) (sub_nonneg.mpr hnw.le)]
  have hnum : B ^ 2 - A ^ 2 ≤ 4 * β * d := by
    rw [hsq]
    calc
      _ ≤ (2 * β) * (2 * d) := mul_le_mul hα' hw' hwp (by positivity)
      _ = _ := by ring
  have hAsq : (d / 2) ^ 2 ≤ A ^ 2 := by gcongr
  have hfrac : (B ^ 2 - A ^ 2) / A ^ 2 ≤ 16 * β / d := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hA0) hd]
    have h1 := mul_le_mul_of_nonneg_right hnum hd.le
    have h2 := mul_le_mul_of_nonneg_left hAsq (show 0 ≤ 16 * β by positivity)
    linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos (sq_pos_of_pos hB0) (sq_pos_of_pos hA0))
  rw [← div_pow, Real.log_pow, Real.log_div hB0.ne' hA0.ne'] at hlog
  have heq : B ^ 2 / A ^ 2 - 1 = (B ^ 2 - A ^ 2) / A ^ 2 := by
    rw [sub_div, div_self (pow_ne_zero _ hA0.ne')]
  rw [← div_pow] at heq
  rw [heq] at hlog
  rw [planeGreen_unitDisk hα hw, norm_div, Real.log_div hA0.ne' hB0.ne']
  change -(Real.log A - Real.log B) ≤ 8 * β / d
  linarith [show 16 * β / d = 2 * (8 * β / d) by ring]


open private green_change inverse_pair from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CFiber
open private ball_simplyConnected ball_proper from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green
open private zero_mem_unitDisk from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk

private theorem confined_mark_height {U : Set ℂ} {x z : ℂ} {a E θ : ℝ}
    (ho : IsOpen U) (hs : IsSimplyConnected U) (hp : U ≠ univ)
    (hzero : 0 ∈ U) (hx : x ∈ U) (hz : z ∈ U) (hx0 : x ≠ 0)
    (ha : 0 < a) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hθE : θ ≤ E)
    (hY : ENNReal.ofReal (a * E) ≤ G∞ U x z)
    (hsmall : G₀ U 0 x ≤ ((1 - Real.exp (-a)) / 2) * θ) :
    G₀ U 0 z ≤ (8 / (1 - Real.exp (-a))) * G₀ U 0 x / θ := by
  have hR := isRiemannComponent_of_domain ho hs hp hx
  have hcomp := hs.isPathConnected.isConnected.isPreconnected.connectedComponentIn hx
  obtain ⟨_, hpair, hcenter, _⟩ := normalized_riemann_pair hR
  let φ := (normalizedRiemannPair U x).2
  have hp' : BiholomorphicPair 𝔻₀ U (normalizedRiemannPair U x).1 φ :=
    by rwa [hcomp] at hpair
  have hα := hp'.2.2.2.1 hzero
  have hw := hp'.2.2.2.1 hz
  have hexp : ‖φ 0‖ = Real.exp (-G₀ U 0 x) := by
    rw [← planeGreen_symm hR (hcomp.symm ▸ hzero),
      planeGreen_eq_riemann hR hpair hcenter (hcomp.symm ▸ hzero) (Ne.symm hx0), neg_neg]
    have hn : φ 0 ≠ 0 := by
      intro h
      apply hx0
      exact hcenter.symm.trans ((congrArg _ h.symm).trans (hp'.2.2.2.2.2 hzero))
    exact (Real.exp_log (norm_pos_iff.mpr hn)).symm
  have hwexp : ‖φ z‖ ≤ Real.exp (-(a * E)) := by
    by_cases hzx : z = x
    · subst z
      have h := hp'.2.2.2.2.1 zero_mem_unitDisk
      rw [hcenter] at h
      simpa [h] using (Real.exp_pos (-(a * E))).le
    · change ENNReal.ofReal (a * E) ≤ Specs.YeChenExp.Geometry.green U x z at hY
      rw [planeGreenExtended_eq_riemann hR hpair hcenter (hcomp.symm ▸ hz) hzx] at hY
      have hmis : φ z ≠ 0 := by
        intro he
        apply hzx
        exact (hp'.2.2.2.2.2 hz).symm.trans ((congrArg _ he).trans hcenter)
      have hn : ‖φ z‖ ≤ 1 := by
        change dist (φ z) 0 < 1 at hw
        rw [dist_zero_right] at hw
        exact hw.le
      have he := (ENNReal.ofReal_le_ofReal_iff (neg_nonneg.mpr (Real.log_nonpos
        (norm_nonneg _) hn))).mp hY
      rw [← Real.exp_log (norm_pos_iff.mpr hmis)]
      exact Real.exp_le_exp.mpr (by linarith)
  have hL : 0 < 1 - Real.exp (-a) := by
    rw [sub_pos, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr ha)
  have hconv := convexOn_exp.2 (x := 0) (y := -a) (mem_univ _) (mem_univ _)
    (sub_nonneg.mpr hθ1) hθ.le (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have hlower : (1 - Real.exp (-a)) * θ ≤ 1 - ‖φ z‖ := by
    have hexp_le : Real.exp (-(a * E)) ≤ Real.exp (θ * -a) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hθE ha.le]
    nlinarith [hwexp.trans (hexp_le.trans hconv)]
  have hb := disk_green_height_bound hα hw hexp (hsmall.trans (by linarith))
  have hchange := green_change (inverse_pair hp') hs hp
    (ball_simplyConnected (0 : ℂ) zero_lt_one) (ball_proper (0 : ℂ) 1) hzero hz
  have hv : G₀ 𝔻₀ (φ 0) (φ z) = G₀ U 0 z :=
    congrArg ENNReal.toReal hchange
  rw [hv] at hb
  calc
    _ ≤ _ := hb
    _ ≤ 8 * G₀ U 0 x / ((1 - Real.exp (-a)) * θ) :=
      div_le_div_of_nonneg_left (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
        (mul_pos hL hθ) hlower
    _ = _ := by rw [div_mul_eq_div_div, div_mul_eq_mul_div]


private theorem height_le_shift_sigma {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval} {t : ℕ}
    (he : EnergyInterval c Γ s.x s.q s.m s.lo s.hi s.rStar)
    (hcentral : PuzzlePieceDefined c Γ (s.m + s.hi) 0)
    (ht : t ∈ Finset.Icc s.lo s.hi) :
    (lagHeight c Γ s.x s.q s.m t).toReal ≤ shiftSigma c Γ s :=
  ((intervalMaxHeight_spec c Γ s.x s.q s.m s.lo s.hi he.2.2.2.1).2 t ht).trans
    (maxHeight_le_sigma he hcentral)

private theorem shift_lag_data {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval} {g : ShiftProgression}
    (he : EnergyInterval c Γ s.x s.q s.m s.lo s.hi s.rStar)
    (hg : IsShiftProgression c Γ s g) {j : ℕ} (hj : j ≤ g.N) :
    IsOpen (shiftPiece c Γ s g j) ∧ IsSimplyConnected (shiftPiece c Γ s g j) ∧
      shiftPiece c Γ s g j ≠ univ ∧ 0 ∈ shiftPiece c Γ s g j ∧
      shiftMark c s g j ∈ shiftPiece c Γ s g j ∧ shiftMark c s g j ≠ 0 ∧
      shiftLag g j ∈ Finset.Icc s.lo s.hi := by
  obtain ⟨hΓ, hadm, _, _, _, hr, hmarks⟩ := he
  obtain ⟨hmem, hactive⟩ := hg.2.2.2.2.2.1 j hj
  have ht := Finset.mem_Icc.mp hmem
  have ht' : shiftLag g j ∈ Finset.Icc s.lo s.hi :=
    Finset.mem_Icc.mpr ⟨(Nat.le_add_right s.lo (2 * g.T)).trans ht.1, ht.2⟩
  have hd := hadm _ hactive.1
  obtain ⟨hD, hs, hp⟩ := puzzlePiece_domain hΓ hd
  refine ⟨hD.2.1, hs, hp, hactive.2, mem_connectedComponentIn hd, ?_, ht'⟩
  intro hzero
  have h := hmarks _ ht'
  change s.rStar ≤ ‖shiftMark c s g j‖ at h
  rw [hzero, norm_zero] at h
  exact hr.not_ge h

private theorem shift_piece_nested {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval}
    {g : ShiftProgression} {i j : ℕ} (hΓ : PuzzleBoundary c Γ)
    (hij : i ≤ j) (hi : 0 ∈ shiftPiece c Γ s g i) (hj : 0 ∈ shiftPiece c Γ s g j) :
    shiftPiece c Γ s g j ⊆ shiftPiece c Γ s g i := by
  have hlag : shiftLag g i ≤ shiftLag g j :=
    Nat.add_le_add_left (Nat.mul_le_mul_right g.d hij) g.t₀
  exact puzzlePiece_nested hΓ (Nat.add_le_add_left hlag _) ⟨0, hj, hi⟩

/-- Consecutive retained active lags give the covers required in the comparison. -/
theorem shift_progression_has_covers {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval}
    {g : ShiftProgression} (he : EnergyInterval c Γ s.x s.q s.m s.lo s.hi s.rStar)
    (hg : IsShiftProgression c Γ s g) : HasShiftCovers c Γ s g :=
  consecutive_pieces he hg

theorem shift_compare_family : shift_compare_family_type := by
  obtain ⟨gain, hgain, gain_step⟩ := radius_gain_step 1
  obtain ⟨loss, hloss, fiber, terminal⟩ := green_fiber_lower 1
  refine ⟨gain, loss, hgain, hloss, ?_⟩
  intro a ha
  let L := 1 - Real.exp (-a)
  let C := 8 / L
  have hL : 0 < L := by
    dsimp [L]
    rw [sub_pos, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr ha)
  have hC : 0 < C := div_pos (by norm_num) hL
  refine ⟨C, hC, ?_⟩
  intro l p cs Γs S hS ε hε
  obtain ⟨hE₀, _, _, _, _, _, hdata, hlim, hlittle⟩ := hS
  have hp0 : 0 < p.E₀ := by linarith
  let δ := min (L / 2) (ε / C)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hσ := hlim.eventually_le_const (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hσ, hlittle.bound hδ] with n hnσ hnδ
  intro c Γ s g hg hcov k _ _ Q i hiQ
  dsimp only
  change i + Q ≤ g.N at hiQ
  obtain ⟨he, hcentral, _, _, hE, hEE, hσ0⟩ := hdata n
  change 0 < shiftEnergy c Γ s at hE
  change shiftEnergy c Γ s ≤ p.E₀ at hEE
  have hθ : 0 < shiftTheta p c Γ s := div_pos hE hp0
  have hθ1 : shiftTheta p c Γ s ≤ 1 := (div_le_one hp0).mpr hEE
  have hσle : shiftSigma c Γ s ≤ δ * shiftTheta p c Γ s := by
    have hr := Real.rpow_le_rpow_of_exponent_ge hσ0 hnσ (show (1 / 8 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at hr
    have hθ4 : shiftTheta p c Γ s ^ 4 ≤ shiftTheta p c Γ s := by
      simpa using (pow_le_pow_of_le_one hθ.le hθ1 (show 1 ≤ (4 : ℕ) by omega))
    have hb : Real.rpow (shiftSigma c Γ s) (1 / 8 : ℝ) ≤ δ * shiftTheta p c Γ s ^ 4 := by
      change ‖Real.rpow (shiftSigma c Γ s) (1 / 8 : ℝ)‖ ≤
        δ * ‖shiftTheta p c Γ s ^ 4‖ at hnδ
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hθ.le 4)] at hnδ
      exact (le_abs_self _).trans hnδ
    exact hr.trans (hb.trans (mul_le_mul_of_nonneg_left hθ4 hδ.le))
  have hD {j : ℕ} (hj : j ≤ g.N) := shift_lag_data he hg hj
  have hi : i ≤ g.N := by omega
  have ⟨hoi, hsi, hpi, h0i, hxi, hx0, hti⟩ := hD hi
  have ⟨hoj, hsj, hpj, h0j, hxj, hz0, htj⟩ := hD hiQ
  have hinc := shift_piece_nested he.1 (Nat.le_add_right i Q) h0i h0j
  have hu := height_le_shift_sigma he hcentral hti
  have hu' := height_le_shift_sigma he hcentral htj
  have hβ : shiftHeight c Γ s g i ≤ 1 := hu.trans hnσ
  have hβ' : shiftHeight c Γ s g (i + Q) ≤ 1 := hu'.trans hnσ
  have hβv := compare_marked_heights hoj hsj hpj hoi hsi hpi hinc hxj
  have he' := radius_ratio_bounds hoj hsj hpj hoi hsi hpi hinc hxj
  refine ⟨hβv, he'.1, he'.2, ?_, ?_, ?_, ?_⟩
  · by_cases hnext : i + Q < g.N
    · have hi' : i + 1 ≤ g.N := by omega
      have hj' : i + Q + 1 ≤ g.N := by omega
      obtain ⟨ho', hs', hp', _, hx', _, _⟩ := hD hi'
      have hz' := (hD hj').2.2.2.2.1
      have hsub := shift_piece_nested he.1 (show i + 1 ≤ i + Q + 1 by omega)
        (hD hi').2.2.2.1 (hD hj').2.2.2.1
      have hc := fiber hoi hsi hpi h0i ho' hs' hp' (hcov i (by omega)).2.1 hx' (hsub hz')
      rw [(hcov i (by omega)).2.2, (hcov (i + Q) hnext).2.2] at hc
      specialize hc hβ
      simp only [Specs.YeChenExp.CShiftData.shiftGreen, ite_eq_left hiQ,
        ite_eq_left hj', show i + 1 + Q = i + Q + 1 by omega]
      exact hc
    · have ht := terminal hoi hsi hpi h0i
        (show shiftMark c s g i ∈ shiftPiece c Γ s g i \ {0} from ⟨hxi, hx0⟩)
        (show shiftMark c s g (i + Q) ∈ shiftPiece c Γ s g i \ {0} from ⟨hinc hxj, hz0⟩)
        hβ
      simp only [Specs.YeChenExp.CShiftData.shiftGreen, ite_eq_left hiQ,
        ite_eq_right (show ¬ i + 1 + Q ≤ g.N by omega), zero_add]
      exact ht
  · apply add_le_add_right
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left (le_min hβv hβ')
      (mul_nonneg hloss.le ENNReal.toReal_nonneg)
  · intro hY
    have hsmall : shiftHeight c Γ s g i ≤ (L / 2) * shiftTheta p c Γ s :=
      (hu.trans hσle).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hθ.le)
    have hθE : shiftTheta p c Γ s ≤ shiftEnergy c Γ s := by
      apply (div_le_iff₀ hp0).mpr
      exact le_mul_of_one_le_right hE.le hE₀
    have hv := confined_mark_height hoi hsi hpi h0i hxi (hinc hxj) hx0 ha hθ hθ1 hθE
      (by rw [Specs.YeChenExp.CShiftData.shiftGreen, ite_eq_left hiQ] at hY; exact hY) hsmall
    refine ⟨hv, hv.trans ?_⟩
    apply (div_le_iff₀ hθ).mpr
    calc
      _ ≤ C * (δ * shiftTheta p c Γ s) :=
        mul_le_mul_of_nonneg_left (hu.trans hσle) hC.le
      _ ≤ C * ((ε / C) * shiftTheta p c Γ s) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_right _ _) hθ.le) hC.le
      _ = _ := by field_simp
  · intro hnext hv
    obtain ⟨hiO, hiS, hiP, hi0, _, _, _⟩ := hD (show i + 1 ≤ g.N by omega)
    obtain ⟨hjO, hjS, hjP, hj0, hjx, _, _⟩ := hD (show i + Q + 1 ≤ g.N by omega)
    have hsub := shift_piece_nested he.1 (show i + 1 ≤ i + Q + 1 by omega) hi0 hj0
    have hc := hcov i (by omega)
    have hc' := hcov (i + Q) hnext
    have hstep := gain_step hjO hjS hjP hiO hiS hiP hoj hsj hpj hoi hsi hpi
      hsub hinc hjx (by rw [hc'.2.2]; exact hxj)
      (show IsStep _ _ _ from ⟨fun h => (h h0j).elim, fun _ => hc'.2.1⟩)
      (show IsStep _ _ _ from ⟨fun h => (h h0i).elim, fun _ => hc.2.1⟩)
    have hresult := hstep.2
    rw [hc'.2.2] at hresult
    rw [Specs.YeChenExp.CShiftData.shiftRadiusRatio, show i + 1 + Q = i + Q + 1 by omega]
    exact hresult hv

theorem shift_compare : shift_compare_type := by
  obtain ⟨gain, loss, hgain, hloss, hcompare⟩ := shift_compare_family
  refine ⟨gain, loss, hgain, hloss, ?_⟩
  intro l p c Γ S hS a ha
  obtain ⟨C, hC, hfamily⟩ := hcompare a ha
  exact ⟨C, hC, hfamily l p (fun _ => c) (fun _ => Γ) S hS⟩

/-- Summing the Green comparisons on a closed interval also works at a pole. -/
theorem shift_green_sum_lower {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval}
    {g : ShiftProgression} {Q i last : ℕ} {loss : ℝ} (hi : i ≤ last)
    (hstep : ∀ j ∈ Finset.Icc i last,
      shiftGreen c Γ s g (j + 1) Q + ENNReal.ofReal
        (loss * shiftHeight c Γ s g j * shiftHeight c Γ s g (j + Q)) ≤
          shiftGreen c Γ s g j Q) :
    ENNReal.ofReal (loss * ∑ j ∈ Finset.Icc i last,
      shiftHeight c Γ s g j * shiftHeight c Γ s g (j + Q)) ≤ shiftGreen c Γ s g i Q := by
  let Y := fun j => shiftGreen c Γ s g j Q
  let f := fun j => loss * (shiftHeight c Γ s g j * shiftHeight c Γ s g (j + Q))
  have hsum (k : ℕ) (hik : i ≤ k) (hk : k ≤ last + 1) :
      Y k + ENNReal.ofReal (∑ j ∈ Finset.Ico i k, f j) ≤ Y i := by
    induction k, hik using Nat.le_induction with
    | base => simp
    | succ k hik ih =>
      rw [Finset.sum_Ico_succ_top hik]
      have h := hstep k (Finset.mem_Icc.mpr ⟨hik, by omega⟩)
      change Y (k + 1) + ENNReal.ofReal (loss * _ * _) ≤ Y k at h
      rw [mul_assoc] at h
      calc
        _ ≤ Y (k + 1) + (ENNReal.ofReal (∑ j ∈ Finset.Ico i k, f j) +
              ENNReal.ofReal (f k)) := add_le_add_right ENNReal.ofReal_add_le _
        _ = (Y (k + 1) + ENNReal.ofReal (f k)) +
              ENNReal.ofReal (∑ j ∈ Finset.Ico i k, f j) := by ac_rfl
        _ ≤ Y k + ENNReal.ofReal (∑ j ∈ Finset.Ico i k, f j) := add_le_add_left h _
        _ ≤ Y i := ih (by omega)
  rw [Finset.mul_sum, ← Finset.Ico_add_one_right_eq_Icc]
  exact (le_add_of_nonneg_left bot_le).trans (hsum (last + 1) (by omega) le_rfl)

end YeChenExp
