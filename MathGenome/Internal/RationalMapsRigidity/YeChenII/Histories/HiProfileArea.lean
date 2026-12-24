import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiProfileArea
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiProfileCount
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch10.ConformalArea
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Set Metric Filter MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace YeChenII

open DiskSpec RatdefsSpec HistorySpec LimitSpec HiRescaledSpec HiRadialDataSpec
open HiProfileSpec HiProfileCountSpec HiProfileAreaSpec

abbrev radialProfileGoodSet := HiProfileAreaSpec.radialProfileGoodSet
abbrev radialBoundaryWeight := HiProfileAreaSpec.radialBoundaryWeight
abbrev radialLogDenominator := HiProfileAreaSpec.radialLogDenominator
abbrev radialProfileEnergy := @HiProfileAreaSpec.radialProfileEnergy
abbrev radialProfileMultiplicity := @HiProfileAreaSpec.radialProfileMultiplicity

open private radial_profile_univalent radial_profile_nonzero from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiProfileCount
open private univalent_deriv_ne from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe

variable {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u}

private theorem unitDisk_deriv_bounds (U : ℂ → ℂ) (hU : UnivalentOn unitDisk U)
    {z : ℂ} (hz : z ∈ unitDisk) :
    ‖deriv U 0‖ * (1 - ‖z‖) / 8 ≤ ‖deriv U z‖ ∧
      ‖deriv U z‖ ≤ 2 * ‖deriv U 0‖ / (1 - ‖z‖) ^ 3 := by
  have hnorm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have ha : deriv U 0 ≠ 0 :=
    univalent_deriv_ne zero_lt_one hU (mem_ball_self zero_lt_one)
  let V := fun x => (U x - U 0) / deriv U 0
  have hV {w : ℂ} (hw : w ∈ unitDisk) :
      HasDerivAt V (deriv U w / deriv U 0) w :=
    ((hU.1.2 w hw).hasDerivAt.sub_const _).div_const _
  have hVN : KoebeSpec.NormalizedUnivalent V := by
    refine ⟨⟨⟨isOpen_ball, fun x hx => (hV hx).differentiableAt⟩, ?_⟩, by simp [V], ?_⟩
    · intro x hx y hy heq
      apply hU.2 hx hy
      change (U x - U 0) / deriv U 0 = (U y - U 0) / deriv U 0 at heq
      exact sub_left_inj.mp ((div_left_inj' ha).mp heq)
    · rw [(hV (mem_ball_self (x := (0 : ℂ)) zero_lt_one)).deriv, div_self ha]
  obtain ⟨hl, hu⟩ := koebeDerivative V hVN z hz
  rw [(hV hz).deriv, norm_div] at hl hu
  have hapos := norm_pos_iff.mpr ha
  have h1 : 0 < 1 + ‖z‖ := by positivity
  have h2 : (1 + ‖z‖) ^ 3 ≤ (8 : ℝ) := by
    calc
      _ ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ h1.le (by linarith) _
      _ = _ := by norm_num
  constructor
  · calc
      _ ≤ (1 - ‖z‖) / (1 + ‖z‖) ^ 3 * ‖deriv U 0‖ := by
        have H : (1 - ‖z‖) / 8 ≤ (1 - ‖z‖) / (1 + ‖z‖) ^ 3 :=
          div_le_div_of_nonneg_left (by linarith) (by positivity) h2
        rw [mul_div_assoc, mul_comm ‖deriv U 0‖]
        exact mul_le_mul_of_nonneg_right H hapos.le
      _ ≤ _ := (le_div_iff₀ hapos).mp hl
  · calc
      _ ≤ (1 + ‖z‖) / (1 - ‖z‖) ^ 3 * ‖deriv U 0‖ := (div_le_iff₀ hapos).mp hu
      _ = (1 + ‖z‖) * ‖deriv U 0‖ / (1 - ‖z‖) ^ 3 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hapos.le)
        (by positivity)

theorem radialProfileDyadicRange : radialProfileDyadicRange_type := by
  intro d f u h data
  let U := data.parametrization
  have hU := data.parametrization_univalent
  have hU₀ : 0 < ‖deriv U 0‖ := norm_pos_iff.mpr
    (univalent_deriv_ne zero_lt_one hU (mem_ball_self zero_lt_one))
  refine ⟨1 / (2 * ‖deriv U 0‖), 32 / ‖deriv U 0‖, by positivity, by positivity, ?_⟩
  intro C hh hC c P hP M β z hz
  obtain ⟨hz, _, _, hlog⟩ := hz
  have hP₀ := radial_profile_nonzero data hh hC hP hz
  have hPu := radial_profile_univalent data hh hC hP
  let s := 1 - ‖z‖
  have hs : 0 < s := sub_pos.mpr (mem_ball_zero_iff.mp hz)
  have hsub : disk z s ⊆ unitDisk := by
    intro w hw
    apply mem_ball_zero_iff.mpr
    have hwd : ‖w - z‖ < s := by simpa only [dist_eq_norm] using Metric.mem_ball.mp hw
    have htri := norm_add_le (w - z) z
    rw [sub_add_cancel] at htri
    dsimp [s] at hwd
    linarith
  have hball : UnivalentOn (disk z s) P :=
    ⟨⟨isOpen_ball, fun w hw => hPu.1.2 w (hsub hw)⟩, hPu.2.mono hsub⟩
  have hquarter : s * ‖deriv P z‖ / 4 ≤ ‖P z‖ := by
    by_contra! he
    have : (0 : ℂ) ∈ disk (P z) (s * ‖deriv P z‖ / 4) := by
      change dist (0 : ℂ) (P z) < _
      simpa only [dist_zero_left] using he
    obtain ⟨w, hw, hw₀⟩ := quarter P z s hs hball this
    exact radial_profile_nonzero data hh hC hP (hsub hw) hw₀
  obtain ⟨hl, hu⟩ := unitDisk_deriv_bounds U hU hz
  have hUz : 0 < ‖deriv U z‖ := norm_pos_iff.mpr (univalent_deriv_ne zero_lt_one hU hz)
  have hPz := norm_pos_iff.mpr hP₀
  have heq : ‖radialProfileDerivative data P z‖ = ‖deriv P z / P z‖ / ‖deriv U z‖ := by
    simp only [HiProfileSpec.radialProfileDerivative, ← div_div, norm_div, U]
  rw [heq]
  change 1 / (2 * ‖deriv U 0‖) * s ^ 3 ≤ _ ∧ _ ≤ 32 / ‖deriv U 0‖ * s ^ (-2 : ℤ)
  have hlog' : ‖deriv P z / P z‖ ≤ 4 / s := by
    rw [norm_div, div_le_div_iff₀ hPz hs]
    linarith
  constructor
  · apply (le_div_iff₀ hUz).mpr
    calc
      _ ≤ 1 / (2 * ‖deriv U 0‖) * s ^ 3 * (2 * ‖deriv U 0‖ / s ^ 3) :=
        mul_le_mul_of_nonneg_left hu (by positivity)
      _ = 1 := by field_simp
      _ ≤ _ := hlog
  · have hlpos : 0 < ‖deriv U 0‖ * s / 8 := by positivity
    calc
      _ ≤ (4 / s) / ‖deriv U z‖ := div_le_div_of_nonneg_right hlog' hUz.le
      _ ≤ (4 / s) / (‖deriv U 0‖ * s / 8) :=
        div_le_div_of_nonneg_left (by positivity) hlpos hl
      _ = _ := by rw [zpow_neg, zpow_ofNat]; field_simp; ring

/-- Both tails of the dyadic decomposition admit geometric majorants. -/
private theorem radialWeight_summable_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ W : ℤ → ℝ≥0, Summable (fun k => (W k : ℝ)) ∧
      ∀ (s D : ℝ) (k : ℤ), 0 < s → a * s ^ 3 ≤ D → D ≤ b * s ^ (-2 : ℤ) →
        (2 : ℝ) ^ k ≤ D → D < (2 : ℝ) ^ (k + 1) → Real.sqrt s ≤ W k := by
  let A := b ^ (1 / 4 : ℝ)
  let B := (2 / a) ^ (1 / 6 : ℝ)
  let q := (2 : ℝ) ^ (-1 / 4 : ℝ)
  let r := (2 : ℝ) ^ (-1 / 6 : ℝ)
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hr : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hqs : Summable fun k : ℤ => q ^ k.natAbs := by
    apply summable_int_iff_summable_nat_and_neg.mpr
    have H := summable_geometric_of_lt_one (by positivity : 0 ≤ q) hq
    exact ⟨by simpa using H, by simpa using H⟩
  have hrs : Summable fun k : ℤ => r ^ k.natAbs := by
    apply summable_int_iff_summable_nat_and_neg.mpr
    have H := summable_geometric_of_lt_one (by positivity : 0 ≤ r) hr
    exact ⟨by simpa using H, by simpa using H⟩
  refine ⟨fun k => ⟨A * q ^ k.natAbs + B * r ^ k.natAbs, by positivity⟩,
    (hqs.mul_left A).add (hrs.mul_left B), ?_⟩
  intro s D k hs hlo hhi hk hk'
  change Real.sqrt s ≤ A * q ^ k.natAbs + B * r ^ k.natAbs
  by_cases hk₀ : 0 ≤ k
  · have he : s ^ 2 ≤ b * (2 : ℝ) ^ (-k) := by
      rw [zpow_neg, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      have H := hk.trans hhi
      rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at H
      simpa [mul_comm] using H
    have hw := Real.rpow_le_rpow (by positivity) he (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le, Real.mul_rpow hb.le (by positivity),
      ← Real.rpow_intCast_mul (by norm_num : (0 : ℝ) ≤ 2)] at hw
    have hnat : (k.natAbs : ℝ) = (k : ℝ) := by
      simpa only [Int.cast_natCast] using congrArg (fun i : ℤ => (i : ℝ)) (Int.natAbs_of_nonneg hk₀)
    have hg : ((2 : ℝ) ^ (-1 / 4 : ℝ)) ^ k.natAbs = (2 : ℝ) ^ ((-k : ℤ) * (1 / 4 : ℝ)) := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), hnat, Int.cast_neg]
      congr 1
      ring
    rw [Real.sqrt_eq_rpow]
    norm_cast at hw
    rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num] at hw
    exact hw.trans (show b ^ (1 / 4 : ℝ) * _ ≤ _ by
      change _ ≤ b ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ (-1 / 4 : ℝ)) ^ k.natAbs + B * r ^ k.natAbs
      rw [hg]
      exact le_add_of_nonneg_right (by positivity : 0 ≤ B * r ^ k.natAbs))
  · have he : s ^ 3 ≤ (2 / a) * (2 : ℝ) ^ k := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha]
      have H := hlo.trans hk'.le
      rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)] at H
      simpa [mul_comm] using H
    have hw := Real.rpow_le_rpow (by positivity) he (show (0 : ℝ) ≤ 1 / 6 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_intCast_mul (by norm_num : (0 : ℝ) ≤ 2)] at hw
    have hnat : (k.natAbs : ℝ) = -(k : ℝ) := by
      have H := Int.natAbs_of_nonneg (show 0 ≤ -k by omega)
      simpa only [Int.natAbs_neg, Int.cast_natCast, Int.cast_neg] using
        congrArg (fun i : ℤ => (i : ℝ)) H
    have hg : ((2 : ℝ) ^ (-1 / 6 : ℝ)) ^ k.natAbs = (2 : ℝ) ^ ((k : ℤ) * (1 / 6 : ℝ)) := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), hnat]
      congr 1
      ring
    rw [Real.sqrt_eq_rpow]
    norm_cast at hw
    rw [show (3 : ℝ) * (1 / 6) = 1 / 2 by norm_num] at hw
    exact hw.trans (show (2 / a) ^ (1 / 6 : ℝ) * _ ≤ _ by
      change _ ≤ A * q ^ k.natAbs + (2 / a) ^ (1 / 6 : ℝ) * ((2 : ℝ) ^ (-1 / 6 : ℝ)) ^ k.natAbs
      rw [hg]
      exact le_add_of_nonneg_left (by positivity : 0 ≤ A * q ^ k.natAbs))

private theorem profileRepresentative_spec {data : RadialData h}
    {C : HistoryCriticalPoint f → S → S} (p : ProfileIndex data C) :
    IsRadialProfile data C p.1 (profileRepresentative p) ∧
      p.2.val = fun z : unitDisk => profileRepresentative p z :=
  Classical.choose_spec p.2.property

private theorem finite_history_labels (h : RescaledHistory f u) : Finite (HistoryCriticalPoint f) := by
  obtain ⟨A, hA, _⟩ := rat_total_ramification (h.levels.history 0).admissible.1 f
  exact (A.finite_toSet.subset (fun c hc => (hA c).2 hc) :
    (DegreeDefsSpec.criticalSet univ f.val).Finite).to_subtype

theorem radialProfileMultiplicity_bound : radialProfileMultiplicity_bound_type := by
  classical
  intro d f u h data C hh hC M σ hM hσ hgap
  obtain ⟨a, b, ha, hb, hRange⟩ := radialProfileDyadicRange data
  obtain ⟨W, hW, hWeight⟩ := radialWeight_summable_bound ha hb
  obtain ⟨N, hN⟩ := radialProfileBin_bound M σ hM hσ
  let := finite_history_labels h
  let := Fintype.ofFinite (HistoryCriticalPoint f)
  let T : ℝ≥0 := ∑' k, W k
  refine ⟨Fintype.card (HistoryCriticalPoint f) * (N * T), ?_⟩
  intro β v hv
  unfold HiProfileAreaSpec.radialProfileMultiplicity
  rw [ENNReal.tsum_sigma']
  have hlabel (c : HistoryCriticalPoint f) :
      (∑' p : radialProfiles data C c,
        let P := profileRepresentative (⟨c,p⟩ : ProfileIndex data C)
        (P '' radialProfileGoodSet data.parametrization P M β).indicator
          (fun w => radialBoundaryWeight (Function.invFunOn P unitDisk w)) v) ≤
        (N : ℝ≥0∞) * T := by
    let P (p : radialProfiles data C c) := profileRepresentative (⟨c,p⟩ : ProfileIndex data C)
    let S := {p : radialProfiles data C c |
      v ∈ P p '' radialProfileGoodSet data.parametrization (P p) M β}
    let z (p : radialProfiles data C c) := Function.invFunOn (P p) unitDisk v
    change (∑' p, S.indicator (fun p => radialBoundaryWeight (z p)) p) ≤ _
    rw [← tsum_subtype]
    let D (p : S) := ‖radialProfileDerivative data (P p) (z p)‖
    let k (p : S) := Int.log 2 (D p)
    have hgood (p : S) : z p ∈ radialProfileGoodSet data.parametrization (P p) M β ∧
        P p (z p) = v := by
      obtain ⟨x, hx, he⟩ := p.property
      have hi := (radial_profile_univalent data hh hC (profileRepresentative_spec
        (⟨c,p.val⟩ : ProfileIndex data C)).1).2
      have hz : z p = x := by
        change Function.invFunOn (P p) unitDisk v = x
        rw [← he]
        exact hi.leftInvOn_invFunOn hx.1
      rw [hz]
      exact ⟨hx, he⟩
    have hbounds (p : S) := hRange C hh hC c (P p)
      (profileRepresentative_spec (⟨c,p.val⟩ : ProfileIndex data C)).1 M β (z p) (hgood p).1
    have hdepth (p : S) : 0 < 1 - ‖z p‖ :=
      sub_pos.mpr (mem_ball_zero_iff.mp (hgood p).1.1)
    have hlo (p : S) : (2 : ℝ) ^ k p ≤ D p := by
      have hp : 0 < D p := (mul_pos ha (pow_pos (hdepth p) 3)).trans_le (hbounds p).1
      simpa [k] using Int.zpow_log_le_self (by decide : 1 < (2 : ℕ)) hp
    have hhi (p : S) : D p < (2 : ℝ) ^ (k p + 1) := by
      simpa [k] using Int.lt_zpow_succ_log_self (by decide : 1 < (2 : ℕ)) (D p)
    rw [← ENNReal.tsum_fiberwise _ k]
    calc
      _ ≤ ∑' i : ℤ, (N : ℝ≥0∞) * (W i : ℝ≥0∞) := by
        apply ENNReal.tsum_le_tsum
        intro i
        let Bin := radialProfileBin data C c M v i
        have hBin : Bin.encard ≤ (N : ℕ∞) := hN data C hh hC hgap c v hv i
        let j (p : k ⁻¹' {i}) : Bin := by
          have hi : k p.val = i := p.property
          have hl := hlo p.val
          have hu := hhi p.val
          rw [hi] at hl hu
          exact ⟨(p.val.val.val, z p.val), P p.val,
            (profileRepresentative_spec (⟨c,p.val.val⟩ : ProfileIndex data C)).1,
            (profileRepresentative_spec (⟨c,p.val.val⟩ : ProfileIndex data C)).2,
            (hgood p.val).1.1, (hgood p.val).2, (hgood p.val).1.2.1,
            hl, hu⟩
        have hj : Function.Injective j := by
          intro p p' hp
          apply Subtype.ext
          apply Subtype.ext
          apply Subtype.ext
          exact congrArg (fun y : Bin => y.val.1) hp
        let := (finite_of_encard_le_coe hBin).fintype
        let := Fintype.ofInjective j hj
        have hcard : Fintype.card (k ⁻¹' {i} : Set S) ≤ N :=
          (Fintype.card_le_of_injective j hj).trans (by
            exact_mod_cast (show (Fintype.card Bin : ℕ∞) ≤ (N : ℕ∞) by
              rwa [Set.coe_fintypeCard]))
        calc
          _ ≤ ∑' _ : k ⁻¹' {i}, (W i : ℝ≥0∞) := by
            apply ENNReal.tsum_le_tsum
            intro p
            have hi : k p.val = i := p.property
            have hle := hWeight (1 - ‖z p.val‖) (D p.val) (k p.val)
              (hdepth p.val) (hbounds p.val).1 (hbounds p.val).2 (hlo p.val) (hhi p.val)
            rw [hi] at hle
            exact ENNReal.ofReal_le_coe.mpr hle
          _ ≤ _ := by
            rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            exact mul_le_mul_left (show (Fintype.card (k ⁻¹' {i} : Set S) : ℝ≥0∞) ≤ N by
              exact_mod_cast hcard) _
      _ = _ := by
        rw [ENNReal.tsum_mul_left, ← ENNReal.coe_tsum]
        exact NNReal.summable_coe.mp hW
  calc
    _ ≤ ∑' _ : HistoryCriticalPoint f, (N : ℝ≥0∞) * (T : ℝ≥0∞) :=
      ENNReal.tsum_le_tsum hlabel
    _ = _ := by simp [tsum_fintype, nsmul_eq_mul]

private def radialKernel (β : ℝ) (v : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (‖v‖ ^ 2 * radialLogDenominator β ‖v‖))

private def radialCutoffKernel (β : ℝ) (v : ℂ) : ℝ≥0∞ :=
  {v : ℂ | ‖v‖ ∈ Ioo 0 β}.indicator (radialKernel β) v

private def radialDensity (β r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (r * (1 + Real.log (β / r)) ^ 2))

private theorem radialLogDenominator_pos (β r : ℝ) : 0 < radialLogDenominator β r := by
  change 0 < (1 + max 0 (Real.log (β / r))) ^ 2
  positivity

private theorem measurable_radialLogDenominator (β : ℝ) :
    Measurable (radialLogDenominator β) := by
  change Measurable fun r : ℝ => (1 + max 0 (Real.log (β / r))) ^ 2
  fun_prop

private theorem measurable_radialKernel (β : ℝ) : Measurable (radialKernel β) := by
  unfold radialKernel
  exact (measurable_const.div (continuous_norm.measurable.pow_const 2 |>.mul
    ((measurable_radialLogDenominator β).comp continuous_norm.measurable))).ennreal_ofReal

private theorem radialDensity_finite {β : ℝ} (hβ : 0 < β) :
    (∫⁻ r in Ioo (0 : ℝ) β, radialDensity β r) < ⊤ := by
  -- The antiderivative maps the entire open interval into a bounded interval.
  let L := fun r : ℝ => (1 + (Real.log β - Real.log r))⁻¹
  have hlog (r : ℝ) (hr : r ∈ Ioo 0 β) : 0 < Real.log β - Real.log r :=
    sub_pos.mpr (Real.log_lt_log hr.1 hr.2)
  have hpos (r : ℝ) (hr : r ∈ Ioo 0 β) : 0 < 1 + (Real.log β - Real.log r) := by
    linarith [hlog r hr]
  have hder (r : ℝ) (hr : r ∈ Ioo 0 β) :
      HasDerivAt L (1 / (r * (1 + Real.log (β / r)) ^ 2)) r := by
    have H := (((Real.hasDerivAt_log hr.1.ne').const_sub (Real.log β)).const_add 1).inv
      (hpos r hr).ne'
    rw [Real.log_div hβ.ne' hr.1.ne']
    convert H using 1
    field_simp [hr.1.ne', (hpos r hr).ne']
  have hmono : StrictMonoOn L (Ioo 0 β) := by
    intro x hx y hy hxy
    dsimp [L]
    have hxy' := Real.log_lt_log hx.1 hxy
    exact (inv_lt_inv₀ (hpos x hx) (hpos y hy)).2 (by linarith)
  have himage : L '' Ioo 0 β ⊆ Icc 0 1 := by
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨inv_nonneg.mpr (hpos r hr).le, inv_le_one_of_one_le₀ (by linarith [hlog r hr])⟩
  have hj := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun r hr => (hder r hr).hasDerivWithinAt) hmono.injOn (fun _ => (1 : ℝ≥0∞))
  have hEq : (∫⁻ r in Ioo (0 : ℝ) β, radialDensity β r) = volume (L '' Ioo 0 β) := by
    rw [← setLIntegral_one, hj]
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro r hr
    have hp : 0 < Real.log (β / r) := by
      rw [Real.log_div hβ.ne' hr.1.ne']
      exact hlog r hr
    simp only [radialDensity, mul_one]
    rw [abs_of_nonneg (by have := hr.1; positivity)]
  exact hEq.trans_le (measure_mono himage) |>.trans_lt (by simp [Real.volume_Icc])

private theorem radialKernel_polar (β : ℝ) :
    (∫⁻ v, radialCutoffKernel β v) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Ioo (0 : ℝ) β, radialDensity β r := by
  let A := Ioo (-Real.pi) Real.pi
  let R := Ioo (0 : ℝ) β
  have hrMeas : Measurable (radialDensity β) := by unfold radialDensity; fun_prop
  rw [← Complex.lintegral_comp_polarCoord_symm, polarCoord_target]
  calc
    _ = ∫⁻ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ A,
        (R ×ˢ A).indicator (fun t : ℝ × ℝ => radialDensity β t.1) p ∂volume.prod volume := by
      apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      have hp₀ : 0 < p.1 := hp.1
      dsimp only
      rw [smul_eq_mul]
      unfold radialCutoffKernel
      by_cases hpr : p.1 ∈ R
      · rw [indicator_of_mem (show Complex.polarCoord.symm p ∈ {v : ℂ | ‖v‖ ∈ Ioo 0 β} by
          simpa only [mem_ofPred_eq, Complex.norm_polarCoord_symm, abs_of_pos hp₀] using hpr), indicator_of_mem (show p ∈ R ×ˢ A from ⟨hpr,hp.2⟩)]
        have hl : 0 ≤ Real.log (β / p.1) :=
          Real.log_nonneg ((le_div_iff₀ hp₀).mpr (by simpa only [one_mul] using hpr.2.le))
        have hn : 0 < 1 + Real.log (β / p.1) := by linarith
        rw [radialKernel, Complex.norm_polarCoord_symm, abs_of_pos hp₀,
          show radialLogDenominator β p.1 = _ from
          congrArg (fun t : ℝ => (1 + t) ^ 2) (max_eq_right hl), radialDensity,
          ← ENNReal.ofReal_mul hp₀.le]
        congr 1
        field_simp
      · rw [indicator_of_notMem (show Complex.polarCoord.symm p ∉ {v : ℂ | ‖v‖ ∈ Ioo 0 β} by
          simpa only [mem_ofPred_eq, Complex.norm_polarCoord_symm, abs_of_pos hp₀] using hpr),
          indicator_of_notMem (show p ∉ R ×ˢ A from fun he => hpr he.1), mul_zero]
    _ = ∫⁻ p : ℝ × ℝ in R ×ˢ A, radialDensity β p.1 ∂volume.prod volume := by
      rw [lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
        Measure.restrict_restrict (measurableSet_Ioo.prod measurableSet_Ioo)]
      have heq : (R ×ˢ A) ∩ (Ioi (0 : ℝ) ×ˢ A) = R ×ˢ A :=
        inter_eq_left.mpr (fun p hp => ⟨hp.1.1, hp.2⟩)
      rw [heq]
    _ = _ := by
      rw [setLIntegral_prod (fun p : ℝ × ℝ => radialDensity β p.1)
        (hrMeas.comp measurable_fst).aemeasurable]
      simp only [lintegral_const, Measure.restrict_apply_univ, A]
      rw [lintegral_mul_const _ hrMeas, mul_comm, Real.volume_Ioo]
      rw [show Real.pi - -Real.pi = 2 * Real.pi by ring]

private theorem goodSet_measurable {U P : ℂ → ℂ} {M β : ℝ}
    (hU : UnivalentOn unitDisk U) (hP : UnivalentOn unitDisk P)
    (hnz : ∀ z ∈ unitDisk, P z ≠ 0) :
    MeasurableSet (radialProfileGoodSet U P M β) := by
  have hUc : ContinuousOn U unitDisk := fun z hz => (hU.1.2 z hz).continuousAt.continuousWithinAt
  have hPc : ContinuousOn P unitDisk := fun z hz => (hP.1.2 z hz).continuousAt.continuousWithinAt
  have hPd : DifferentiableOn ℂ P unitDisk := fun z hz => (hP.1.2 z hz).differentiableWithinAt
  have hd : ContinuousOn (deriv P) unitDisk := (hPd.deriv isOpen_ball).continuousOn
  have hlog : ContinuousOn (fun z => ‖deriv P z / P z‖) unitDisk := (hd.div hPc hnz).norm
  have hs : MeasurableSet (unitDisk : Set ℂ) := isOpen_ball.measurableSet
  let E := {z : unitDisk | ‖U z‖ ≤ M ∧ ‖P z‖ < β ∧ 1 ≤ ‖deriv P z / P z‖}
  have hE : MeasurableSet E := by
    exact (measurableSet_le hUc.norm.domRestrict.measurable measurable_const).inter
      ((measurableSet_lt hPc.norm.domRestrict.measurable measurable_const).inter
        (measurableSet_le measurable_const hlog.domRestrict.measurable))
  have heq : radialProfileGoodSet U P M β = Subtype.val '' E := by
    ext z
    exact ⟨fun hz => ⟨⟨z, hz.1⟩, hz.2, rfl⟩, by rintro ⟨w, hw, rfl⟩; exact ⟨w.2, hw⟩⟩
  rw [heq]
  exact (MeasurableEmbedding.subtype_coe hs).measurableSet_image' hE

private theorem profile_area_term {U P : ℂ → ℂ} {M β : ℝ}
    (hU : UnivalentOn unitDisk U) (hP : UnivalentOn unitDisk P) (hnz : ∀ z ∈ unitDisk, P z ≠ 0) :
    let E := radialProfileGoodSet U P M β
    let en := fun z => E.indicator
      (fun w => ENNReal.ofReal (‖deriv P w / P w‖ ^ 2 / radialLogDenominator β ‖P w‖)) z
    let W := fun v => (P '' E).indicator (fun w => radialBoundaryWeight
      (Function.invFunOn P unitDisk w)) v
    AEMeasurable (fun z => en z * radialBoundaryWeight z) (volume.restrict unitDisk) ∧
    Measurable (fun v => W v * radialCutoffKernel β v) ∧
      (∫⁻ z in unitDisk, en z * radialBoundaryWeight z) = ∫⁻ v, W v * radialCutoffKernel β v := by
  classical
  dsimp only
  let E := radialProfileGoodSet U P M β
  have hE : MeasurableSet E := goodSet_measurable hU hP hnz
  have hsub : E ⊆ unitDisk := fun _ hz => hz.1
  have hdom : IsDomain unitDisk :=
    ⟨⟨0, mem_ball_self zero_lt_one⟩, isOpen_ball, (convex_ball (0 : ℂ) 1).isPreconnected⟩
  obtain ⟨g, hg, _⟩ := D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_inverse
    _ P hdom hP.1 hP.2
  have hgEq : EqOn (Function.invFunOn P unitDisk) g (P '' unitDisk) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hP.2.leftInvOn_invFunOn hz, hg.2.2.2.2.1 hz]
  have hgcont : ContinuousOn g (P '' unitDisk) :=
    fun w hw => (hg.2.1.2 w hw).continuousAt.continuousWithinAt
  have hgc := hgcont.congr hgEq
  have hWeight : Continuous radialBoundaryWeight := by
    change Continuous fun z : ℂ => ENNReal.ofReal (Real.sqrt (1 - ‖z‖))
    exact ENNReal.continuous_ofReal.comp (by fun_prop)
  let F := fun v => radialBoundaryWeight (Function.invFunOn P unitDisk v) * radialKernel β v
  have hF : AEMeasurable F (volume.restrict (P '' unitDisk)) :=
    (hWeight.comp_continuousOn hgc |>.aemeasurable hg.2.1.1.measurableSet).mul
      (measurable_radialKernel β).aemeasurable
  have himage : MeasurableSet (P '' E) :=
    measurable_image_of_fderivWithin hE
      (fun x hx => ((hP.1.2 x (hsub hx)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt)
      (hP.2.mono hsub)
  have hPc : ContinuousOn P unitDisk := fun z hz => (hP.1.2 z hz).continuousAt.continuousWithinAt
  have hPd : DifferentiableOn ℂ P unitDisk := fun z hz => (hP.1.2 z hz).differentiableWithinAt
  have hd : ContinuousOn (deriv P) unitDisk := (hPd.deriv isOpen_ball).continuousOn
  have hlog := (hd.div hPc hnz).norm.pow 2
  have hdm := ((measurable_radialLogDenominator β).comp hPc.norm.domRestrict.measurable)
  have hmeasW : Measurable (fun v => (P '' E).indicator
      (fun w => radialBoundaryWeight (Function.invFunOn P unitDisk w)) v) := by
    rw [← piecewise_eq_indicator]
    exact ContinuousOn.measurable_piecewise (hWeight.comp_continuousOn (hgc.mono (image_mono hsub)))
      continuous_zero.continuousOn himage
  have hmeasK : Measurable (radialCutoffKernel β) :=
    (measurable_radialKernel β).indicator (continuous_norm.measurable measurableSet_Ioo)
  refine ⟨?_, hmeasW.mul hmeasK, ?_⟩
  · have hm : AEMeasurable (fun z => ENNReal.ofReal
        (‖deriv P z / P z‖ ^ 2 / radialLogDenominator β ‖P z‖)) (volume.restrict unitDisk) := by
      apply aemeasurable_restrict_of_measurable_subtype isOpen_ball.measurableSet
      exact (hlog.domRestrict.measurable.div hdm).ennreal_ofReal
    exact (hm.indicator hE).mul hWeight.measurable.aemeasurable
  · change (∫⁻ z in unitDisk, E.indicator _ z * radialBoundaryWeight z) =
      ∫⁻ v, (P '' E).indicator _ v * radialCutoffKernel β v
    simp_rw [← indicator_mul_left]
    rw [lintegral_indicator hE, Measure.restrict_restrict hE, inter_eq_left.mpr hsub,
      lintegral_indicator himage]
    calc
      _ = ∫⁻ z in E, F (P z) * ENNReal.ofReal (‖deriv P z‖ ^ 2) := by
        apply setLIntegral_congr_fun hE
        intro z hz
        have hz₀ := hnz z hz.1
        have hn := norm_pos_iff.mpr hz₀
        have hdpos := radialLogDenominator_pos β ‖P z‖
        simp only [F, hP.2.leftInvOn_invFunOn hz.1, radialKernel,
          radialBoundaryWeight, HiProfileAreaSpec.radialBoundaryWeight, norm_div]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) (by positivity))]
        congr 1
        field_simp
      _ = ∫⁻ v in P '' E, F v :=
        (D12Complex.ConformalArea.lintegral_changeOfVariables
          unitDisk E P hP.1 hP.2 hE.nullMeasurableSet hsub F hF).symm
      _ = _ := by
        apply setLIntegral_congr_fun himage
        rintro _ ⟨z, hz, rfl⟩
        change F (P z) = radialBoundaryWeight (Function.invFunOn P unitDisk (P z)) *
          radialCutoffKernel β (P z)
        have hm : P z ∈ {v : ℂ | ‖v‖ ∈ Ioo 0 β} :=
          ⟨norm_pos_iff.mpr (hnz z hz.1), hz.2.2.1⟩
        simp only [F, radialCutoffKernel, indicator_of_mem hm]

theorem radialProfileArea_bound : radialProfileArea_bound_type := by
  classical
  intro d f u h data C hh hC M σ hM hσ hgap
  obtain ⟨K, hK⟩ := radialProfileMultiplicity_bound data C hh hC M σ hM hσ hgap
  let (c : HistoryCriticalPoint f) : Countable (radialProfiles data C c) :=
    radialProfiles_countable data C hh hC ⟨data.subset_kernel, σ, hσ, hgap⟩ c
  let := finite_history_labels h
  refine ⟨K * Real.toNNReal (2 * Real.pi), ?_⟩
  intro β hβ
  dsimp only
  refine ⟨?_, radialDensity_finite hβ⟩
  have he (p : ProfileIndex data C) :=
    profile_area_term data.parametrization_univalent
      (radial_profile_univalent data hh hC (profileRepresentative_spec p).1)
      (fun _ hz => radial_profile_nonzero data hh hC (profileRepresentative_spec p).1 hz)
      (M := M) (β := β)
  unfold HiProfileAreaSpec.radialProfileEnergy DiskSpec.planeArea
  simp_rw [← ENNReal.tsum_mul_right]
  rw [lintegral_tsum (fun p => (he p).1)]
  simp_rw [fun p => (he p).2.2]
  rw [← lintegral_tsum (fun p => (he p).2.1.aemeasurable)]
  simp_rw [ENNReal.tsum_mul_right]
  change (∫⁻ v, radialProfileMultiplicity data C M β v * radialCutoffKernel β v) ≤ _
  calc
    _ ≤ ∫⁻ v, (K : ℝ≥0∞) * radialCutoffKernel β v := by
      apply lintegral_mono
      intro v
      by_cases hv : v = 0
      · have hz : radialCutoffKernel β v = 0 := by
          subst v
          simp [radialCutoffKernel]
        simp [hz]
      exact mul_le_mul_left (hK β v hv) _
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, radialKernel_polar β]
      rw [← mul_assoc]
      rfl

end YeChenII
