import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CCrossing
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CWidthLoss
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHeight
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace YeChenExp

open Specs.YeChenExp.CCrossing

open private B_bounds from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CWidthLoss
open private H_strictMono H_zero H_pos from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLoss

private theorem B_eq_exp_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    B u = Real.exp (-H u) := by
  change B u = Real.exp (-(-Real.log (B u)))
  rw [neg_neg, Real.exp_log (B_bounds hu).1]

private theorem B_antitone_nonneg {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : B v ≤ B u := by
  rw [B_eq_exp_of_nonneg hu, B_eq_exp_of_nonneg (hu.trans huv)]
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  rcases eq_or_lt_of_le huv with heq | hlt
  · rw [heq]
  rcases eq_or_lt_of_le hu with hzero | hpos
  · rw [← hzero, H_zero]
    exact (H_pos (hzero.trans_lt hlt)).le
  · exact (H_strictMono hpos (hpos.trans hlt) hlt).le

private theorem B_close_to_one (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, 0 ≤ u → u ≤ δ → |B u - 1| < ε := by
  obtain ⟨k, K, hk, hK, hquad⟩ := H_quadratic_on 1 zero_le_one
  obtain ⟨η, hη, hexp⟩ := (Metric.continuousAt_iff.mp
    (Real.continuous_exp.continuousAt : ContinuousAt Real.exp (0 : ℝ))) ε hε
  let δ := min 1 (η / (2 * K))
  refine ⟨δ, lt_min zero_lt_one (div_pos hη (by positivity)), fun u hu hud => ?_⟩
  have hu1 : u ≤ 1 := hud.trans (min_le_left _ _)
  have hHu := hquad u ⟨hu, hu1⟩
  have hH0 : 0 ≤ H u := (mul_nonneg hk.le (sq_nonneg u)).trans hHu.1
  have hHuδ : H u ≤ K * δ := hHu.2.trans <| mul_le_mul_of_nonneg_left
    ((by simpa [pow_two] using mul_le_mul_of_nonneg_left hu1 hu : u ^ 2 ≤ u).trans hud) hK.le
  have hδη : K * δ ≤ η / 2 := by
    have h := (le_div_iff₀ (show 0 < 2 * K by positivity)).mp (min_le_right 1 (η / (2 * K)))
    linarith only [h, show δ * (2 * K) = 2 * (K * δ) by ring]
  have hnear : dist (-H u) 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_nonneg hH0]
    linarith
  simpa only [Real.dist_eq, ← B_eq_exp_of_nonneg hu, Real.exp_zero] using hexp hnear

private theorem crossing_width_steps (s : CrossingFamily) (n : ℕ) (h : s.AdmissibleAt n) :
    (∀ i, s.first ≤ i → i ≤ s.q n → 0 < s.width n i) ∧
    (∀ i j, s.first ≤ i → i ≤ j → j ≤ s.q n → s.width n j ≤ s.width n i) ∧
    (∀ i, s.first ≤ i → i < s.q n →
      s.width n (i + 1) / s.width n i = B (s.height n i)) :=
  width_steps s.relative (s.c n) (s.Γ n) (s.x n) (s.q n) (s.m n) h.1 h.2.1 h.2.2

theorem width_preceding_le : width_preceding_le_type := by
  intro s n a M e c₂ hadm ha hfirst hq hM hwidth
  obtain ⟨hpos, _, hstep⟩ := crossing_width_steps s n hadm
  have hwa := hpos (a - 1) hfirst (by omega)
  have hu : 0 ≤ s.height n (a - 1) := ENNReal.toReal_nonneg
  have hB := (B_bounds (hu.trans hM)).1
  have hEq := (div_eq_iff hwa.ne').mp (hstep (a - 1) hfirst (by omega))
  rw [show a - 1 + 1 = a by omega] at hEq
  have hle : s.width n (a - 1) ≤ s.width n a / B M := by
    apply (le_div_iff₀ hB).mpr
    rw [hEq, mul_comm (B _)]
    exact mul_le_mul_of_nonneg_left (B_antitone_nonneg hu hM) hwa.le
  refine ⟨hle, hle.trans ?_⟩
  calc
    s.width n a / B M ≤ (c₂ * e) / B M := div_le_div_of_nonneg_right hwidth hB.le
    _ = (c₂ / B M) * e := mul_div_right_comm _ _ _

/-- The first lags at or below the upper threshold and strictly below
the lower threshold, together with their bracketing inequalities. -/
private theorem crossing_thresholds (s : CrossingFamily) (n p b : ℕ) (e c₁ c₂ : ℝ)
    (hc : c₁ < c₂) (hbr : s.Brackets n p b e c₁ c₂) :
    ∃ a k : ℕ, p < a ∧ a ≤ k ∧ k ≤ b ∧
      s.width n a ≤ c₂ * e ∧ c₂ * e < s.width n (a - 1) ∧
      s.width n k < c₁ * e ∧ c₁ * e ≤ s.width n (k - 1) := by
  classical
  obtain ⟨he, _, _, _, hp, hb⟩ := hbr
  have h12 : c₁ * e < c₂ * e := mul_lt_mul_of_pos_right hc he
  have ha : ∃ i, p ≤ i ∧ i ≤ b ∧ s.width n i ≤ c₂ * e :=
    ⟨b, by omega, le_rfl, hb.le.trans h12.le⟩
  have hk : ∃ i, p ≤ i ∧ i ≤ b ∧ s.width n i < c₁ * e :=
    ⟨b, by omega, le_rfl, hb⟩
  have hqa := Nat.find_spec ha
  have hqk := Nat.find_spec hk
  have hpa : p < Nat.find ha := by
    apply lt_of_le_of_ne hqa.1
    intro heq
    exact (not_le_of_gt hp) (heq ▸ hqa.2.2)
  have hak : Nat.find ha ≤ Nat.find hk :=
    Nat.find_min' ha ⟨hqk.1, hqk.2.1, hqk.2.2.le.trans h12.le⟩
  refine ⟨Nat.find ha, Nat.find hk, hpa, hak, hqk.2.1, hqa.2.2, ?_, hqk.2.2, ?_⟩
  · exact lt_of_not_ge fun h => Nat.find_min ha (by omega) ⟨by omega, by omega, h⟩
  · exact le_of_not_gt fun h => Nat.find_min hk (by omega) ⟨by omega, by omega, h⟩

/-- Control the sum of Taylor errors by a small multiple of the total
logarithmic loss. This estimate is independent of the number of steps. -/
private theorem energy_of_log_loss {F : Filter ℕ} {u : ℕ → ℕ → ℝ} {I : ℕ → Finset ℕ}
    {L : ℕ → ℝ} {A : ℝ}
    (hu : ∀ n i, 0 ≤ u n i)
    (hsum : ∀ᶠ n in F, L n = ∑ i ∈ I n, H (u n i))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in F, ∀ i ∈ I n, u n i ≤ ε)
    (hL : Tendsto L F (𝓝 A)) :
    Tendsto (fun n => ∑ i ∈ I n, u n i ^ 2) F (𝓝 (6 * A)) := by
  obtain ⟨k, _, hk, _, hquad⟩ := H_quadratic_on 1 zero_le_one
  obtain ⟨C, δ, hC, hδ, htaylor⟩ := loss_taylor_uniform
  let K := C / k
  let D := |A| + 1
  have hK : 0 < K := div_pos hC hk
  have hD : 0 < D := by dsimp [D]; positivity
  have hLbound : ∀ᶠ n in F, L n < D :=
    hL.eventually (gt_mem_nhds (by dsimp [D]; linarith [le_abs_self A]))
  let E := fun n => ∑ i ∈ I n, u n i ^ 2
  have herr : Tendsto (fun n => E n / 6 - L n) F (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let d := min δ (min 1 (ε / (2 * K * D)))
    have hdpos : 0 < d := lt_min hδ (lt_min zero_lt_one (div_pos hε (by positivity)))
    have hdd : d ≤ δ := min_le_left _ _
    have hd1 : d ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hde : d ≤ ε / (2 * K * D) := (min_le_right _ _).trans (min_le_right _ _)
    filter_upwards [hsum, hLbound, hsmall d hdpos] with n hEq hLn hn
    rw [Real.dist_eq, sub_zero]
    have hpoint (i : ℕ) (hi : i ∈ I n) :
        |u n i ^ 2 / 6 - H (u n i)| ≤ (K * d) * H (u n i) := by
      let t := u n i
      have ht : 0 ≤ t := hu n i
      have htd : t ≤ d := hn i hi
      have ht1 : t ≤ 1 := htd.trans hd1
      have hsq : t ^ 2 ≤ d := by
        simpa only [pow_two, mul_one] using mul_le_mul htd ht1 ht hdpos.le
      have htloss : t ^ 2 ≤ H t / k := by
        rw [le_div_iff₀ hk, mul_comm]
        exact (hquad t ⟨ht, ht1⟩).1
      change |t ^ 2 / 6 - H t| ≤ (K * d) * H t
      calc
        |t ^ 2 / 6 - H t| ≤ C * t ^ 4 := by
          rw [abs_sub_comm]
          exact (htaylor t (by rw [abs_of_nonneg ht]; exact htd.trans hdd)).1
        _ ≤ C * (d * (H t / k)) := by
          rw [show t ^ 4 = t ^ 2 * t ^ 2 by ring]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hsq htloss (sq_nonneg t) hdpos.le) hC.le
        _ = (K * d) * H t := by dsimp [K]; ring
    calc
      |E n / 6 - L n| = |∑ i ∈ I n, (u n i ^ 2 / 6 - H (u n i))| := by
        rw [Finset.sum_sub_distrib, Finset.sum_div, ← hEq]
      _ ≤ ∑ i ∈ I n, |u n i ^ 2 / 6 - H (u n i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ I n, (K * d) * H (u n i) := Finset.sum_le_sum hpoint
      _ = K * d * L n := by rw [← Finset.mul_sum, hEq]
      _ ≤ K * d * D := mul_le_mul_of_nonneg_left hLn.le (by positivity)
      _ < ε := by
        have hle := (le_div_iff₀ (show 0 < 2 * K * D by positivity)).mp hde
        linarith only [show d * (2 * K * D) = 2 * (K * d * D) by ring, hle, hε]
  have hlim : Tendsto (fun n => 6 * (E n / 6 - L n + L n)) F (𝓝 (6 * A)) := by
    simpa only [zero_add] using (tendsto_const_nhds (x := (6 : ℝ))).mul (herr.add hL)
  convert hlim using 1
  funext n
  change E n = _
  ring

private theorem scaled_width_lower {w v e c δ : ℝ} (hw : 0 < w) (he : 0 < e)
    (hpos : 0 < v) (hc : 0 < c) (hbefore : c * e ≤ w)
    (hstep : |v / w - 1| < δ) : (1 - δ) * c < v / e := by
  have hratio : 1 - δ < v / w := by linarith [(abs_lt.mp hstep).1]
  calc
    (1 - δ) * c < (v / w) * c := mul_lt_mul_of_pos_right hratio hc
    _ ≤ (v / w) * (w / e) :=
      mul_le_mul_of_nonneg_left ((le_div_iff₀ he).mpr hbefore) (div_nonneg hpos.le hw.le)
    _ = v / e := by field_simp

theorem width_crossing_of_small_heights : width_crossing_of_small_heights_type := by
  classical
  intro F s p b e c₁ c₂ hc₁ hc hvalid hsmall
  have hc₂ := hc₁.trans hc
  have hratios : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in F, ∀ i ∈ Finset.Ico (p n) (b n),
      |s.width n (i + 1) / s.width n i - 1| < ε := by
    intro ε hε
    obtain ⟨δ, hδ, hB⟩ := B_close_to_one ε hε
    filter_upwards [hvalid, hsmall δ hδ] with n hn hs i hi
    obtain ⟨_, hfirst, _, hbq, _, _⟩ := hn.2
    obtain ⟨hip, hib⟩ := Finset.mem_Ico.mp hi
    rw [(crossing_width_steps s n hn.1).2.2 i (hfirst.trans hip) (hib.trans_le hbq)]
    exact hB _ ENNReal.toReal_nonneg (hs i hi)
  refine ⟨hratios, ?_⟩
  have hex : ∀ n, ∃ a k : ℕ,
      (s.AdmissibleAt n ∧ s.Brackets n (p n) (b n) (e n) c₁ c₂) →
        p n < a ∧ a ≤ k ∧ k ≤ b n ∧
        s.width n a ≤ c₂ * e n ∧ c₂ * e n < s.width n (a - 1) ∧
        s.width n k < c₁ * e n ∧ c₁ * e n ≤ s.width n (k - 1) := by
    intro n
    by_cases hn : s.AdmissibleAt n ∧ s.Brackets n (p n) (b n) (e n) c₁ c₂
    · obtain ⟨a, k, h⟩ := crossing_thresholds s n (p n) (b n) (e n) c₁ c₂ hc hn.2
      exact ⟨a, k, fun _ => h⟩
    · exact ⟨0, 0, fun h => (hn h).elim⟩
  choose a k hcuts using hex
  let l := fun n => k n - 1
  have hδ : 0 < 1 - c₁ / c₂ := sub_pos.mpr ((div_lt_one hc₂).mpr hc)
  have hinterval : ∀ᶠ n in F, p n < a n ∧ a n ≤ l n ∧ l n < b n ∧
      ∀ i, (s.first ≤ i ∧ i < s.q n ∧ c₁ * e n ≤ s.width n i ∧
        s.width n i ≤ c₂ * e n) ↔ i ∈ Finset.Icc (a n) (l n) := by
    filter_upwards [hvalid, hratios _ hδ] with n hn hr
    obtain ⟨ha, hak, hkb, hau, hap, hkl, hkp⟩ := hcuts n hn
    obtain ⟨he, hfirst, _, hb, _, _⟩ := hn.2
    obtain ⟨hpos, hmono, _⟩ := crossing_width_steps s n hn.1
    have hstep := hr (a n - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    rw [show a n - 1 + 1 = a n by omega] at hstep
    have halower := scaled_width_lower (hpos (a n - 1) (by omega) (by omega)) he
      (hpos (a n) (by omega) (by omega)) hc₂ hap.le hstep
    have halower' : c₁ * e n < s.width n (a n) := by
      apply (lt_div_iff₀ he).mp
      simpa only [sub_sub_cancel, div_mul_cancel₀ _ hc₂.ne'] using halower
    have halt : a n < k n := by
      by_contra! hka
      exact (not_lt_of_ge ((hmono _ _ (by omega) hka (by omega)).trans hkl.le)) halower'
    have hl : l n = k n - 1 := rfl
    refine ⟨ha, by omega, by omega, fun i => ?_⟩
    rw [Finset.mem_Icc]
    constructor
    · rintro ⟨hif, hiq, hil, hiu⟩
      have hai : a n ≤ i := by
        by_contra! hia
        exact (not_lt_of_ge ((hmono i (a n - 1) hif (by omega) (by omega)).trans hiu)) hap
      have hik : i < k n := by
        by_contra! hki
        exact (not_lt_of_ge hil) ((hmono (k n) i (by omega) hki hiq.le).trans_lt hkl)
      exact ⟨hai, by omega⟩
    · rintro ⟨hai, hik⟩
      exact ⟨by omega, by omega, hkp.trans (hmono i (k n - 1) (by omega) hik (by omega)),
        (hmono (a n) i (by omega) hai (by omega)).trans hau⟩
  have endpoint_limit (j : ℕ → ℕ) (c : ℝ) (hpc : 0 < c)
      (hj : ∀ᶠ n in F, p n < j n ∧ j n ≤ b n ∧
        s.width n (j n - 1) ≥ c * e n ∧ s.width n (j n) ≤ c * e n) :
      Tendsto (fun n => s.width n (j n) / e n) F (𝓝 c) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hvalid, hj, hratios (ε / c) (div_pos hε hpc)] with n hn hjn hr
    obtain ⟨hpj, hjb, hpre, hpost⟩ := hjn
    obtain ⟨he, hf, _, hb, _, _⟩ := hn.2
    have hpos := (crossing_width_steps s n hn.1).1
    have hstep := hr (j n - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    rw [show j n - 1 + 1 = j n by omega] at hstep
    have hlower := scaled_width_lower (hpos (j n - 1) (by omega) (by omega)) he
      (hpos (j n) (by omega) (by omega)) hpc hpre hstep
    have hupper := (div_le_iff₀ he).mpr hpost
    rw [Real.dist_eq, abs_lt]
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hpc.ne'] at hlower
    constructor <;> linarith
  have ha_lim := endpoint_limit a c₂ hc₂ (by
    filter_upwards [hvalid] with n hn
    obtain ⟨ha, hak, hkb, hau, hap, _, _⟩ := hcuts n hn
    exact ⟨ha, hak.trans hkb, hap.le, hau⟩)
  have hk_lim := endpoint_limit k c₁ hc₁ (by
    filter_upwards [hvalid] with n hn
    obtain ⟨ha, hak, hkb, _, _, hkl, hkp⟩ := hcuts n hn
    exact ⟨ha.trans_le hak, hkb, hkp, hkl.le⟩)
  have hl_lim : Tendsto (fun n => s.width n (l n + 1) / e n) F (𝓝 c₁) := by
    apply hk_lim.congr'
    filter_upwards [hvalid] with n hn
    obtain ⟨ha, hak, _, _, _, _, _⟩ := hcuts n hn
    rw [show l n + 1 = k n by dsimp [l]; omega]
  refine ⟨a, l, hinterval, ha_lim, hl_lim, ?_⟩
  have hratio : Tendsto (fun n => s.width n (a n) / s.width n (l n + 1))
      F (𝓝 (c₂ / c₁)) := by
    apply (ha_lim.div hl_lim hc₁.ne').congr'
    filter_upwards [hvalid] with n hn
    exact div_div_div_cancel_right₀ hn.2.1.ne' _ _
  have hlog := (Real.continuousAt_log (div_pos hc₂ hc₁).ne').tendsto.comp hratio
  apply energy_of_log_loss (L := fun n => Real.log (s.width n (a n) / s.width n (l n + 1)))
    (fun _ _ => ENNReal.toReal_nonneg) ?_ ?_ hlog
  · filter_upwards [hvalid, hinterval] with n hn hi
    exact width_log_ratio s.relative (s.c n) (s.Γ n) (s.x n) (s.q n) (s.m n) (a n) (l n)
      hn.1.1 hn.1.2.1 hn.1.2.2 (by omega) hi.2.1 (hi.2.2.1.trans_le hn.2.2.2.2.1)
  · intro ε hε
    filter_upwards [hsmall ε hε, hinterval] with n hs hi i hmem
    obtain ⟨hai, hil⟩ := Finset.mem_Icc.mp hmem
    exact hs i (Finset.mem_Ico.mpr ⟨hi.1.le.trans hai, hil.trans_lt hi.2.2.1⟩)

theorem width_crossing_of_small_radii : width_crossing_of_small_radii_type := by
  intro F s p b e r c₁ c₂ hc₁ hc hvalid hsmall
  apply width_crossing_of_small_heights F s p b e c₁ c₂ hc₁ hc
    (hvalid.mono fun _ hn => ⟨hn.1, hn.2.1⟩)
  intro ε hε
  filter_upwards [hvalid, hsmall (ε ^ 2) (sq_pos_of_pos hε)] with n hn hs i hi
  obtain ⟨hadm, hbr, hr, hpoints⟩ := hn
  obtain ⟨hdef, hy⟩ := hpoints i hi
  have hypos := hr.trans_le hy
  have hne : lagPoint (s.c n) (s.x n) (s.q n) i ≠ 0 := norm_pos_iff.mp hypos
  have hiq := (Finset.mem_Ico.mp hi).2.le.trans hbr.2.2.2.1
  have hheight := lagHeight_le_sqrt hadm.1 hadm.2.1 hiq hne hdef
  refine hheight.trans (Real.sqrt_le_iff.mpr ⟨hε.le, ?_⟩)
  by_cases hR : 0 ≤ centralRadius (s.c n) (s.Γ n) (s.m n + i)
  · exact (div_le_div_of_nonneg_left hR hr hy).trans (hs i hi)
  · exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hR) hypos.le).trans (sq_nonneg ε)

end YeChenExp
