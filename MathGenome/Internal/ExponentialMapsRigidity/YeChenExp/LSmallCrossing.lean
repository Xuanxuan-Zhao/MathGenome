import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LSmallCrossing
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LCutoffWidth
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M141
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LEntrySupport
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CCrossing
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CShift
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LCutoffWidth
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M141
noncomputable section

open Filter Function Set Metric D12Complex
open scoped BigOperators ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp
open Specs.YeChenExp.LSmallCrossing Specs.YeChenExp.LCutoffWidth Specs.YeChenExp.M141
open Specs.YeChenExp.CCrossing
open Specs.YeChenExp.CEnergyDef (EnergyInterval intervalEnergy)
open Specs.YeChenExp.Limits (freeFilter jointFilter)

open private B_bounds from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CWidthLoss

private theorem historyInner_tendsto (U : Specs.YeChenExp.Limits.FreeUltrafilter)
    (outer : Option Specs.YeChenExp.Limits.FreeUltrafilter) :
    Tendsto (innerIndex outer) (historyFilter U outer) (freeFilter U) := by
  cases outer with
  | none => exact tendsto_id
  | some V =>
    intro s hs
    change ∀ᶠ z in jointFilter (freeFilter V) (freeFilter U),
      (Nat.unpair (Nat.pairEquiv z)).2 ∈ s
    apply eventually_curry_iff.mpr
    apply Eventually.of_forall
    intro z
    have hs' : ∀ᶠ n in freeFilter U, n ∈ s := hs
    simpa only [show ∀ t, Nat.unpair (Nat.pairEquiv t) = t from Nat.pairEquiv.left_inv] using hs'

private theorem historyFilter_le_atTop (U : Specs.YeChenExp.Limits.FreeUltrafilter)
    (outer : Option Specs.YeChenExp.Limits.FreeUltrafilter) :
    historyFilter U outer ≤ atTop := by
  have h := (historyInner_tendsto U outer).mono_right U.2
  have hle (n : ℕ) : innerIndex outer n ≤ n := by
    cases outer
    · exact le_rfl
    · exact Nat.unpair_right_le n
  exact tendsto_atTop_mono hle h

private theorem lagPoint_truncate (c x : ℂ) {q j i : ℕ} (hj : j ≤ q) (hi : i ≤ j) :
    CPuzzleDef.lagPoint c (CPuzzleDef.lagPoint c x q j) j i = CPuzzleDef.lagPoint c x q i := by
  change (Specs.YeChenExp.Exp.f c)^[j - i] ((Specs.YeChenExp.Exp.f c)^[q - j] x) =
    (Specs.YeChenExp.Exp.f c)^[q - i] x
  rw [← iterate_add_apply, show j - i + (q - j) = q - i by omega]

private theorem relativeWidth_truncate (c : ℂ) (Γ : Set ℂ) (x : ℂ) {q j m : ℕ}
    (hj : j ≤ q) : CWidthDef.relativeWidth c Γ (CPuzzleDef.lagPoint c x q j) j m j =
        CWidthDef.relativeWidth c Γ x q m j := by
  have heq (i : ℕ) (hi : i ≤ j) :
      CHeightDef.lagHeight c Γ (CPuzzleDef.lagPoint c x q j) j m i = CHeightDef.lagHeight c Γ x q m i := by
    simp only [CHeightDef.lagHeight, CPuzzleDef.lagPiece,
      lagPoint_truncate c x hj hi]
  unfold CWidthDef.relativeWidth
  rw [heq 0 (Nat.zero_le _)]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by rw [heq i (Finset.mem_Ico.mp hi).2.le]

private theorem terminal_green_atTop {F : Filter ℕ} {c : ℂ} {Γ : Set ℂ}
    {x : ℕ → ℂ} {q : ℕ → ℕ} {m : ℕ} (hΓ : PuzzleBoundary c Γ)
    (hcentral : PuzzlePieceDefined c Γ m 0)
    (hy : Tendsto (fun n => CPuzzleDef.lagPoint c (x n) (q n) 0) F (𝓝 0))
    (hne : ∀ᶠ n in F, CPuzzleDef.lagPoint c (x n) (q n) 0 ≠ 0) :
    (∀ᶠ n in F, 0 ∈ lagPiece c Γ (x n) (q n) m 0 ∧ CPuzzleDef.lagPoint c (x n) (q n) 0 ≠ 0) ∧
    Tendsto (fun n => (CHeightDef.lagHeight c Γ (x n) (q n) m 0).toReal) F atTop := by
  let V := Specs.YeChenExp.CPuzzleDef.puzzlePiece c Γ m 0
  obtain ⟨hdom, hsc, hproper⟩ := puzzlePiece_domain hΓ hcentral
  have hzero : 0 ∈ V := mem_connectedComponentIn hcentral
  have hV : V ∈ 𝓝 (0 : ℂ) := hdom.2.1.mem_nhds hzero
  have heq : ∀ᶠ n in F, lagPiece c Γ (x n) (q n) m 0 = V := by
    filter_upwards [hy.eventually_mem hV] with n hn
    change puzzlePiece c Γ (m + 0) (CPuzzleDef.lagPoint c (x n) (q n) 0) = V
    rw [Nat.add_zero]
    exact (connectedComponentIn_eq hn).symm
  refine ⟨?_, ?_⟩
  · filter_upwards [heq, hne] with n hn hnz
    exact ⟨hn ▸ hzero, hnz⟩
  have hreg := planeGreen_regular_limit
    (isRiemannComponent_of_domain hdom.2.1 hsc hproper hzero)
  have hy' : Tendsto (fun n => CPuzzleDef.lagPoint c (x n) (q n) 0) F (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hy, hne⟩
  have hnorm : Tendsto (fun n => ‖CPuzzleDef.lagPoint c (x n) (q n) 0‖) F (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hy.norm, ?_⟩
    exact hne.mono fun n hn => norm_ne_zero_iff.mpr hn
  rw [Filter.tendsto_atTop]
  intro B
  have hreg' := hreg.comp hy'
  simp only [Function.comp_def, sub_zero] at hreg'
  have hsum := Tendsto.eventually_const_lt
    (sub_lt_self (Real.log (Geometry.conformalRadius V 0)) zero_lt_one) hreg'
  have hlog := (tendsto_atBot.mp (Real.tendsto_log_nhdsNE_zero.comp hnorm))
    (Real.log (Geometry.conformalRadius V 0) - 1 - B)
  filter_upwards [heq, hsum, hlog] with n hn hs hl
  change Real.log (Geometry.conformalRadius V 0) - 1 <
    Green.planeGreen V 0 (CPuzzleDef.lagPoint c (x n) (q n) 0) + Real.log ‖CPuzzleDef.lagPoint c (x n) (q n) 0‖ at hs
  change Real.log ‖CPuzzleDef.lagPoint c (x n) (q n) 0‖ ≤ Real.log (Geometry.conformalRadius V 0) - 1 - B at hl
  change B ≤ (Specs.YeChenExp.Geometry.green (lagPiece c Γ (x n) (q n) m 0) 0
    (CPuzzleDef.lagPoint c (x n) (q n) 0)).toReal
  rw [hn]
  change B ≤ Green.planeGreen V 0 (CPuzzleDef.lagPoint c (x n) (q n) 0)
  linarith

private theorem rescale_crossing_maps {F : Filter ℕ} {d κ : ℝ} {v : ℕ → ℝ}
    {G : ℕ → ℂ → ℂ} (hκ : 0 < κ) (hv : ∀ᶠ n in F, 0 < v n)
    (h : TendstoUniformlyOn (fun n z => G n ((v n : ℂ) * z) / (v n : ℂ))
      id F (closedBall (0 : ℂ) d)) :
    TendstoUniformlyOn
      (fun n z => G n (((κ * v n : ℝ) : ℂ) * z) / ((κ * v n : ℝ) : ℂ))
      id F (closedBall (0 : ℂ) (d / max 1 κ)) := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [hv, h (κ * ε) (mul_pos hκ hε)] with n hvn hn
  intro z hz
  have hz' : (κ : ℂ) * z ∈ closedBall (0 : ℂ) d := by
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ]
    have hM : 0 < max 1 κ := zero_lt_one.trans_le (le_max_left _ _)
    calc
      κ * ‖z‖ ≤ max 1 κ * ‖z‖ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
      _ ≤ d := by simpa [mul_comm] using (le_div_iff₀ hM).mp hz
  have hh := hn _ hz'
  rw [dist_comm, dist_eq_norm] at hh ⊢
  change ‖G n (((κ * v n : ℝ) : ℂ) * z) / ((κ * v n : ℝ) : ℂ) - z‖ < ε
  change ‖G n ((v n : ℂ) * ((κ : ℂ) * z)) / (v n : ℂ) - (κ : ℂ) * z‖ < κ * ε at hh
  have hκC : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  have hvC : (v n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hvn.ne'
  have heq : (κ : ℂ) * (G n (((κ * v n : ℝ) : ℂ) * z) /
      ((κ * v n : ℝ) : ℂ) - z) =
      G n ((v n : ℂ) * ((κ : ℂ) * z)) / (v n : ℂ) - (κ : ℂ) * z := by
    push_cast
    rw [show ((κ : ℂ) * (v n : ℂ)) * z = (v n : ℂ) * ((κ : ℂ) * z) by ring]
    field_simp
  rw [← heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ] at hh
  exact (mul_lt_mul_iff_right₀ hκ).mp hh

theorem smallCrossing_conditional (cutoff : cutoffWidth_spec)
    (scale : singular_orbit_scale_type) : smallCrossing_type := by
  classical
  intro c μ Γ E U r α ν hreg hΓ hr hE hα hν w hw outer m k x q v hk
  dsimp only
  intro hdata hterminal hv
  let F := historyFilter U outer
  let R := fun n => r (innerIndex outer n)
  let y := fun n => CPuzzleDef.lagPoint c (x n) (q n)
  let u := fun n j => (CHeightDef.lagHeight c Γ (x n) (q n) m j).toReal
  let W := fun n => CWidthDef.relativeWidth c Γ (x n) (q n) m
  change Tendsto (fun n => y n 0 / (R n : ℂ)) F (𝓝 w) at hterminal
  have hinner := historyInner_tendsto U outer
  have hR (n : ℕ) : 0 < R n := hr.1 _
  have hRlim : Tendsto R F (𝓝 0) := hr.2.comp hinner
  have hRcomplex : Tendsto (fun n => (R n : ℂ)) F (𝓝 (0 : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp hRlim
  have hyzero : Tendsto (fun n => y n 0) F (𝓝 0) := by
    have hprod := hterminal.mul hRcomplex
    rw [mul_zero] at hprod
    exact hprod.congr (fun n => div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hR n).ne'))
  have hwabs : ‖w‖ = α := (entrySupportCircle hΓ.1 hE hr hα hν).2.2.2 hw
  have hwne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hwabs]; exact (zero_lt_one.trans hα.1.1).ne')
  have hyne : ∀ᶠ n in F, y n 0 ≠ 0 := by
    filter_upwards [hterminal.eventually_ne hwne] with n hn hy
    exact hn (by rw [hy, zero_div])
  have hcentral (j : ℕ) : PuzzlePieceDefined c Γ j 0 :=
    recurs_centralOrbitAvoids hΓ hreg.2 j
  obtain ⟨hterm, hu₀⟩ := terminal_green_atTop hΓ (hcentral m) hyzero hyne
  have hW₁ : Tendsto (fun n => W n 1) F atTop := by
    simpa [W, CWidthDef.relativeWidth] using hu₀
  let s : CrossingFamily := ⟨true, fun _ => c, fun _ => Γ, x, q, fun _ => m⟩
  have hsw (n j : ℕ) : s.width n j = W n j := rfl
  have hsu (n j : ℕ) : s.height n j = u n j := rfl
  have hadm : ∀ᶠ n in F, s.AdmissibleAt n := by
    filter_upwards [hdata, hterm] with n hn ht
    exact ⟨hΓ, hn.2.1, fun _ => ht⟩
  obtain ⟨δ, C, β, hδ, hC, hβ, hscale, hheight⟩ := scale c μ Γ hreg hΓ
  have hsmallb (K ε : ℝ) (hK : 0 < K) (hε : 0 < ε) :
      ∀ᶠ n in F, ∀ j, 1 ≤ j → j ≤ q n → W n j ≤ K * v n →
        (Specs.YeChenExp.Exp.b c j).toReal / R n < ε := by
    obtain ⟨η, hη, hcut⟩ := cutoff hreg hΓ hr hE hα hν w hw m k ε hk hε
    have hvsmall := hv.eventually_lt_const (div_pos hη hK)
    have hynear := hterminal.eventually (Metric.ball_mem_nhds w hη)
    filter_upwards [hinner.eventually hcut, hvsmall, hynear, hdata] with n hcn hvn hyn hn
    intro j hj hjq hwj
    by_contra! hlarge
    have hlarge' := (le_div_iff₀ (hR n)).mp hlarge
    have hcutoff : ENNReal.ofReal (ε * R n) ≤ Specs.YeChenExp.Exp.b c j := by
      have hfin : Specs.YeChenExp.Exp.b c j ≠ ⊤ := (b_finite c hj).ne
      simpa only [ENNReal.ofReal_toReal hfin] using ENNReal.ofReal_le_ofReal hlarge'
    -- Truncation preserves every mark and width needed by the cutoff estimate.
    have htr (i : ℕ) (hi : i ≤ j) := lagPoint_truncate c (x n) hjq hi
    have htadm : PuzzleAdmissible c Γ (y n j) j m := by
      intro i hi
      rw [show CPuzzleDef.lagPoint c (y n j) j i = y n i from htr i hi]
      exact hn.2.1 _ (hi.trans hjq)
    have htnorm : ‖CPuzzleDef.lagPoint c (y n j) j 0 / (R n : ℂ) - w‖ < η := by
      rw [show CPuzzleDef.lagPoint c (y n j) j 0 = y n 0 from htr 0 (Nat.zero_le _)]
      simpa only [dist_eq_norm] using hyn
    have hwide := hcn (y n j) j hj htadm htnorm
      (fun i hi hij => by
        rw [show CPuzzleDef.lagPoint c (y n j) j i = y n i from htr i hij.le]
        exact hn.2.2.2.2 i hi (hij.le.trans hjq)) hcutoff
    rw [relativeWidth_truncate c Γ (x n) hjq] at hwide
    have hvn' : K * v n < η := by simpa only [mul_comm] using (lt_div_iff₀ hK).mp hvn
    exact hvn'.not_ge (hwide.trans hwj)
  have hcentral_le (j : ℕ) (hj : 1 ≤ j) :
      centralRadius c Γ (m + j) ≤ C * (Specs.YeChenExp.Exp.b c j).toReal := by
    have hle := (hscale (m + j) (by omega)).2.2.2.2.2.2.1
    refine hle.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    exact ENNReal.toReal_mono (b_finite c hj).ne (b_antitone c (Nat.le_add_left j m))
  have hsmall (K ε : ℝ) (hK : 0 < K) (hε : 0 < ε) :
      ∀ᶠ n in F, ∀ j, 1 ≤ j → j ≤ q n → W n j ≤ K * v n →
        (Specs.YeChenExp.Exp.b c j).toReal / R n < ε ∧
        centralRadius c Γ (m + j) / R n < ε ∧ u n j < ε := by
    let η := min ε (k * ε ^ 2)
    have hη : 0 < η := lt_min hε (mul_pos hk (sq_pos_of_pos hε))
    filter_upwards [hsmallb K ε hK hε, hsmallb K (η / C) hK (div_pos hη hC),
      hdata] with n hb hb' hn
    intro j hj hjq hwj
    have hrad : centralRadius c Γ (m + j) / R n < η := by
      calc
        _ ≤ C * ((Specs.YeChenExp.Exp.b c j).toReal / R n) := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (hcentral_le j hj) (hR n).le
        _ < η := by
          have hh := (lt_div_iff₀ hC).mp (hb' j hj hjq hwj)
          rwa [mul_comm] at hh
    have hmark := hn.2.2.2.2 j hj hjq
    have hmarkpos := (mul_pos hk (hR n)).trans_le hmark
    have hheight' := lagHeight_le_sqrt hΓ hn.2.1 hjq
      (norm_pos_iff.mp hmarkpos) (hcentral (m + j))
    refine ⟨hb j hj hjq hwj, hrad.trans_le (min_le_left _ _), hheight'.trans_lt ?_⟩
    apply (Real.sqrt_lt' hε).mpr
    apply (div_lt_iff₀ hmarkpos).mpr
    calc
      _ < η * R n := (div_lt_iff₀ (hR n)).mp hrad
      _ ≤ (k * ε ^ 2) * R n := mul_le_mul_of_nonneg_right (min_le_right _ _) (hR n).le
      _ = ε ^ 2 * (k * R n) := by ring
      _ ≤ ε ^ 2 * ‖y n j‖ := mul_le_mul_of_nonneg_left hmark (sq_nonneg _)
  refine ⟨hW₁, hsmall, ?_⟩
  let L := max 1 ((‖w‖ + 1) / k)
  have hL : 1 ≤ L := le_max_left _ _
  have hLk : ‖w‖ + 1 ≤ L * k :=
    (div_le_iff₀ hk).mp (le_max_right _ _)
  obtain ⟨M, hM, hbounded⟩ := hheight L hL
  have hheights : ∀ᶠ n in F, ∀ j, 1 ≤ j → j ≤ q n →
      CHeightDef.lagHeight c Γ (x n) (q n) m j ≤ ENNReal.ofReal M := by
    filter_upwards [hdata, hterminal.norm.eventually_lt_const (lt_add_one ‖w‖)] with n hn htn
    intro j hj hjq
    have hmod := hn.2.2.2.2 j hj hjq
    have hxn : x n ≠ 0 := by
      have hx := hn.2.2.2.2 (q n) hn.1 le_rfl
      apply norm_pos_iff.mp
      simpa [y, Specs.YeChenExp.CPuzzleDef.lagPoint] using (mul_pos hk (hR n)).trans_le hx
    change ‖y n 0 / (R n : ℂ)‖ < ‖w‖ + 1 at htn
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hR n)] at htn
    have htbound : ‖y n 0‖ ≤ L * ‖y n j‖ :=
      calc
        _ ≤ (‖w‖ + 1) * R n := (div_lt_iff₀ (hR n)).mp htn |>.le
        _ ≤ (L * k) * R n := mul_le_mul_of_nonneg_right hLk (hR n).le
        _ = L * (k * R n) := mul_assoc _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hmod (zero_le_one.trans hL)
    exact (hbounded (x n) (q n) m j hn.2.1 hj hjq (Or.inl hxn) htbound).2
  have hmono : ∀ᶠ n in F, ∀ i j, 1 ≤ i → i ≤ j → j ≤ q n → W n j ≤ W n i := by
    filter_upwards [hdata, hterm] with n hn ht
    exact (width_steps true c Γ (x n) (q n) m hΓ hn.2.1 (fun _ => ht)).2.1
  have hfirst : ∀ᶠ n in F, 2 * v n < W n 1 := by
    filter_upwards [(Filter.tendsto_atTop.mp hW₁) 2, hv.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)]
      with n hn hvn
    linarith
  -- Choose the last lag above the band, so the small-height estimate covers entry.
  let p := fun n =>
    if H : ∃ j, 1 ≤ j ∧ j ≤ q n ∧ W n j ≤ 2 * v n then Nat.find H - 1 else 0
  have hp : ∀ᶠ n in F, 1 ≤ p n ∧ p n < q n ∧
      2 * v n < W n (p n) ∧ W n (p n + 1) ≤ 2 * v n ∧
      ∀ j, p n < j → j ≤ q n → W n j ≤ 2 * v n := by
    filter_upwards [hfirst, hdata, hmono] with n hn hd hm
    have hex : ∃ j, 1 ≤ j ∧ j ≤ q n ∧ W n j ≤ 2 * v n := by
      refine ⟨q n, hd.1, le_rfl, ?_⟩
      have hq : W n (q n) < v n := hd.2.2.2.1
      linarith [hd.2.2.1]
    have hf := Nat.find_spec hex
    have hf2 : 2 ≤ Nat.find hex := by
      by_contra! H
      have heq : Nat.find hex = 1 := by omega
      have hw := hf.2.2
      rw [heq] at hw
      exact hn.not_ge hw
    dsimp only [p]
    rw [dite_eq_left hex]
    have hprev : Nat.find hex - 1 < Nat.find hex := by omega
    have hsucc : Nat.find hex - 1 + 1 = Nat.find hex := by omega
    refine ⟨by omega, by omega, ?_, ?_, ?_⟩
    · by_contra! hh
      exact (Nat.find_min hex hprev) ⟨by omega, by omega, hh⟩
    · simpa only [hsucc] using hf.2.2
    · intro j hj hjq
      exact (hm _ _ hf.1 (by omega) hjq).trans hf.2.2
  let K := 2 / B M
  have hBM := B_bounds hM.le
  have hK : 0 < K := div_pos (by norm_num) hBM.1
  have hK₂ : 2 ≤ K := (le_div_iff₀ hBM.1).mpr (by linarith [hBM.2])
  have hp_bound : ∀ᶠ n in F, W n (p n) ≤ K * v n := by
    filter_upwards [hp, hadm, hheights] with n hpn han hhn
    have hu : s.height n (p n) ≤ M := by
      rw [hsu]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (hhn (p n) hpn.1 hpn.2.1.le)).trans_eq (ENNReal.toReal_ofReal hM.le)
    have ht := width_preceding_le s n (p n + 1) M (v n) 2 han (by omega)
      (by change 1 ≤ p n + 1 - 1; simpa using hpn.1) (by change p n + 1 ≤ q n; omega)
      (by simpa using hu) (by simpa only [hsw] using hpn.2.2.2.1)
    simpa [K, hsw] using ht.2
  have hbracket : ∀ᶠ n in F, s.AdmissibleAt n ∧ s.Brackets n (p n) (q n) (v n) 1 2 := by
    filter_upwards [hdata, hp, hadm] with n hn hpn han
    exact ⟨han, hn.2.2.1, hpn.1, hpn.2.1, le_rfl, hpn.2.2.1,
      by simpa only [one_mul, hsw] using hn.2.2.2.1⟩
  have hsmallp (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in F, ∀ j ∈ Finset.Ico (p n) (q n), s.height n j ≤ ε := by
    filter_upwards [hdata, hp, hp_bound, hsmall K ε hK hε] with n hn hpn hpb hs
    intro j hj
    obtain ⟨hjp, hjq⟩ := Finset.mem_Ico.mp hj
    have hwj : W n j ≤ K * v n := by
      rcases eq_or_lt_of_le hjp with heq | hlt
      · exact heq ▸ hpb
      · exact (hpn.2.2.2.2 j hlt hjq.le).trans
          (mul_le_mul_of_nonneg_right hK₂ hn.2.2.1.le)
    exact (hs j (hpn.1.trans hjp) hjq.le hwj).2.2.le
  obtain ⟨hstep, a, l, hband, ha_limit, hl_limit, henergy⟩ :=
    width_crossing_of_small_heights F s p q v 1 2 zero_lt_one (by norm_num)
      hbracket hsmallp
  have hband' : ∀ᶠ n in F,
      p n < a n ∧ a n ≤ l n ∧ l n < q n ∧
      ∀ j, (1 ≤ j ∧ j < q n ∧ v n ≤ W n j ∧ W n j ≤ 2 * v n) ↔
        j ∈ Finset.Icc (a n) (l n) := by
    simpa only [show s.first = 1 from rfl, hsw, one_mul] using hband
  have ha_eq : ∀ᶠ n in F, a n = p n + 1 := by
    filter_upwards [hband', hp, hmono] with n hb hp' hm
    have hav := (hb.2.2.2 _).mpr (Finset.mem_Icc.mpr ⟨le_rfl, hb.2.1⟩)
    have hpa : p n + 1 ≤ a n := by omega
    have hmem := (hb.2.2.2 (p n + 1)).mp
      ⟨by omega, by omega,
       hav.2.2.1.trans (hm _ _ (by omega) hpa (by omega)), hp'.2.2.2.1⟩
    exact le_antisymm (Finset.mem_Icc.mp hmem).1 hpa
  have henergy' : Tendsto (fun n => intervalEnergy c Γ (x n) (q n) m (a n) (l n))
      F (𝓝 (6 * Real.log 2)) := by
    change Tendsto (fun n => ∑ j ∈ Finset.Icc (a n) (l n), u n j ^ 2) F _
    simpa only [div_one, hsu] using henergy
  have hinterval : ∀ᶠ n in F, EnergyInterval c Γ (x n) (q n) m (a n) (l n) (k * R n) := by
    filter_upwards [hdata, hband'] with n hn hb
    refine ⟨hΓ, hn.2.1, by omega, hb.2.1, hb.2.2.1.le, mul_pos hk (hR n), ?_⟩
    intro j hj
    obtain ⟨haj, hjl⟩ := Finset.mem_Icc.mp hj
    exact hn.2.2.2.2 j (by omega) (hjl.trans hb.2.2.1.le)
  have hrad : Tendsto (fun n => centralRadius c Γ (m + a n) / (k * R n)) F (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro t ht
      exact Eventually.of_forall fun n => ht.trans_le
        (div_nonneg (norm_nonneg _) (mul_pos hk (hR n)).le)
    · intro t ht
      filter_upwards [hband', hsmall 2 (t * k) (by norm_num) (mul_pos ht hk)] with n hb hs
      have ha := (hb.2.2.2 _).mpr (Finset.mem_Icc.mpr ⟨le_rfl, hb.2.1⟩)
      have hh := (hs (a n) ha.1 ha.2.1.le ha.2.2.2).2.1
      rw [mul_comm k (R n), ← div_div]
      exact (div_lt_iff₀ hk).mpr hh
  obtain ⟨d, hd, hshift⟩ := shortShift true M 1 2 (3 * Real.log 2) 1
    hM.le zero_lt_one (by norm_num) (mul_pos (by norm_num) (Real.log_pos (by norm_num))) zero_lt_one
  have hshiftData : ∀ᶠ n in F,
      EnergyInterval c Γ (x n) (q n) m (a n) (l n) (k * R n) ∧
      PuzzlePieceDefined c Γ (m + a n) 0 ∧
      (∀ j ∈ Finset.Ico 1 (q n), CHeightDef.lagHeight c Γ (x n) (q n) m j ≤ ENNReal.ofReal M) ∧
      0 < v n ∧ v n ≤ 1 ∧
      (∀ j ∈ Finset.Icc (a n) (l n), 1 * v n ≤ W n j ∧ W n j ≤ 2 * v n) ∧
      3 * Real.log 2 ≤ intervalEnergy c Γ (x n) (q n) m (a n) (l n) := by
    have hen : 3 * Real.log 2 < 6 * Real.log 2 := by
      have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
      linarith
    filter_upwards [hinterval, hheights, hdata, hband', hv.eventually_lt_const zero_lt_one,
      Tendsto.eventually_const_lt hen henergy'] with n hi hh hn hb hvn hen'
    refine ⟨hi, hcentral _, ?_, hn.2.2.1, hvn.le, ?_, hen'.le⟩
    · intro j hj
      obtain ⟨hj₁, hjq⟩ := Finset.mem_Ico.mp hj
      exact hh j hj₁ hjq.le
    · intro j hj
      simpa using ((hb.2.2.2 j).mpr hj).2.2
  obtain ⟨h, I, D, hexact, hD, hH, hA⟩ :=
    hshift F (historyFilter_le_atTop U outer) c Γ x q (fun _ => m) a l v
      (fun n => k * R n) hshiftData hu₀ hrad
  refine ⟨p, a, l, K, d, hK, hd, ?_, ?_, ha_limit, hl_limit, henergy', hinterval, hrad,
    h, I, D, hexact, hD, ?_⟩
  · filter_upwards [hp, hp_bound, hband', ha_eq] with n hn hpb hb ha
    exact ⟨hn.1, ha, hb.2.1, hb.2.2.1, hn.2.2.1, hpb, hn.2.2.2.2, hb.2.2.2⟩
  · simpa only [hsw] using hstep
  · intro κ hκ
    exact ⟨rescale_crossing_maps hκ (hdata.mono fun _ hn => hn.2.2.1) hH,
      rescale_crossing_maps hκ (hdata.mono fun _ hn => hn.2.2.1) hA⟩

end YeChenExp

theorem _root_.«YeChenExp».«smallCrossing» : _root_.«Specs».«YeChenExp».«LSmallCrossing».«smallCrossing_type» :=
  @_root_.«YeChenExp».«smallCrossing_conditional» (@_root_.«YeChenExp».«cutoffWidth») (@_root_.«YeChenExp».«singular_orbit_scale»)
