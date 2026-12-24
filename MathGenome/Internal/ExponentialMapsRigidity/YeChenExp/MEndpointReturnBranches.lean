import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MEndpointReturnBranches
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MEndpointReturnMultiplicity
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRadiusStep
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzle
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHeight
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CInverse
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CShrink
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CCrossing
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CCount
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CRepeat
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ExpLaws
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MEndpointReturnMultiplicity
open Set Function Filter Metric
open scoped Topology ENNReal

namespace YeChenExp

open Specs.YeChenExp.MAwayWidth

private theorem awaySegment_admissible {lam : ℂ} {Γ : Set ℂ} {δ : ℝ}
    {z : ℂ} {n : ℕ} (hseg : AwaySegment lam Γ δ z n) :
    PuzzleAdmissible lam Γ z n 0 :=
  (puzzleAdmissible_iff lam Γ z n 0).2 (by
    simpa [Specs.YeChenExp.CPuzzleDef.PuzzlePieceDefined,
      Specs.YeChenExp.CPuzzleDef.puzzleBoundaryAt, Specs.YeChenExp.CPuzzleDef.lagPoint]
      using hseg.1)

private theorem awaySegment_height_le {lam : ℂ} {Γ : Set ℂ} {δ : ℝ}
    (hΓ : PuzzleBoundary lam Γ) (hΓa : CentralOrbitAvoids lam Γ) (hδ : 0 < δ)
    {z : ℂ} {n i : ℕ} (hseg : AwaySegment lam Γ δ z n) (hi : i ≤ n) :
    lagHeight lam Γ z n 0 i ≤ ENNReal.ofReal (Real.sqrt (centralRadius lam Γ i / δ)) := by
  have hadm := awaySegment_admissible hseg
  have hy : δ ≤ ‖lagPoint lam z n i‖ := hseg.2 _ (Nat.sub_le _ _)
  have hypos := hδ.trans_le hy
  have hne : lagPoint lam z n i ≠ 0 := norm_pos_iff.mp hypos
  have hcentral : PuzzlePieceDefined lam Γ (0 + i) 0 := hΓa (0 + i)
  have hfinite : lagHeight lam Γ z n 0 i ≠ ⊤ :=
    fun h => hne ((lagHeight_eq_top_iff lam Γ z n 0 i hadm hi).mp h)
  rw [← ENNReal.ofReal_toReal hfinite, ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)]
  apply (lagHeight_le_sqrt hΓ hadm hi hne hcentral).trans
  rw [zero_add]
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (norm_nonneg _) hδ hy)

/-- A segment at base depth zero that stays away from zero has bounded heights.
The additive inverse disk then bounds its capped inverse radius from below. -/
private theorem inverseRadius_lower_bound_of_awaySegment {lam : ℂ} {Γ : Set ℂ} {δ : ℝ}
    (hΓ : PuzzleBoundary lam Γ) (hΓa : CentralOrbitAvoids lam Γ)
    (hJulia : 0 ∈ Specs.YeChenExp.Julia.J lam) (hδ : 0 < δ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (z : ℂ) (n : ℕ), AwaySegment lam Γ δ z n →
      ENNReal.ofReal (min 1 (κ * Specs.YeChenExp.CWidthDef.additiveWidth lam Γ z n 0 n)) ≤
        truncatedInverseRadius lam n z := by
  let M := Real.sqrt (centralRadius lam Γ 0 / δ)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  obtain ⟨κ, a, b, hκ, _, _, hdisks⟩ := additiveInverseDisks M hM
  have hmono := (centralRadius_tendsto_zero hΓ hJulia hΓa).1
  refine ⟨κ, hκ, fun z n hseg => ?_⟩
  have hadm := awaySegment_admissible hseg
  have hheight (i : ℕ) (hi : i ≤ n) : lagHeight lam Γ z n 0 i ≤ ENNReal.ofReal M :=
    (awaySegment_height_le hΓ hΓa hδ hseg hi).trans (ENNReal.ofReal_le_ofReal
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hmono (Nat.zero_le _)) hδ.le)))
  obtain ⟨h, _, _, hinv⟩ := hdisks hΓ hadm n le_rfl (hheight 0 (Nat.zero_le _))
    (fun j hj => hheight j (Finset.mem_Ico.mp hj).2.le)
  obtain ⟨hr, hmark, huni, _, hright⟩ := (hinv n le_rfl).1
  let ξ := (f lam)^[n] z
  let R := κ * Specs.YeChenExp.CWidthDef.additiveWidth lam Γ z n 0 n
  let g := fun v : ℂ => h n (v - ξ)
  have hshift (v : ℂ) (hv : v ∈ ball ξ R) : v - ξ ∈ ball 0 R := by
    simpa [Metric.mem_ball, dist_eq_norm] using hv
  have hg : IsMarkedInverseBranch lam n z R g := by
    refine ⟨⟨⟨isOpen_ball, fun v hv => ?_⟩, ?_⟩, ?_, ?_⟩
    · exact (huni.1.2 _ (hshift v hv)).comp v (differentiableAt_id.sub_const ξ)
    · intro v hv u hu heq
      exact sub_left_inj.mp (huni.2 (hshift v hv) (hshift u hu) heq)
    · intro v hv
      have hv' := hright (hshift v hv)
      exact hv'.trans (add_sub_cancel _ _)
    · simpa [g, ξ, Specs.YeChenExp.CPuzzleDef.lagPoint] using hmark
  have hR : ENNReal.ofReal R ≤ inverseRadius lam n z :=
    le_sSup ⟨R, ⟨hr, g, hg⟩, rfl⟩
  refine le_min ?_ ((ENNReal.ofReal_le_ofReal (min_le_right 1 R)).trans hR)
  simp

open Specs.YeChenExp.CCrossing
open private crossing_width_steps B_antitone_nonneg from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CCrossing
open private B_bounds from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CWidthLoss

/-- The width band is crossed after a lag tending to infinity, so the
crossing energy tends to the logarithmic width loss times six. -/
private theorem widthCrossing_of_awaySegments : awayWidthCrossing_type := by
  classical
  intro lam Γ δ C hΓ hΓa hJulia hδ hC z n e
  dsimp only
  intro hseg hlarge
  let S : CrossingFamily := ⟨false, fun _ => lam, fun _ => Γ, z, n, fun _ => 0⟩
  change Tendsto (fun k => S.width k 0 / e k) atTop atTop at hlarge
  let M := Real.sqrt (centralRadius lam Γ 0 / δ)
  let β := Specs.YeChenExp.CLossDef.B M
  obtain ⟨hβ, hβ1⟩ := B_bounds (Real.sqrt_nonneg (centralRadius lam Γ 0 / δ))
  have hadm (k : ℕ) (hk : AwaySegment lam Γ δ (z k) (n k)) : S.AdmissibleAt k :=
    ⟨hΓ, awaySegment_admissible hk, by simp [S]⟩
  have hR := centralRadius_tendsto_zero hΓ hJulia hΓa
  have hlower (k : ℕ) (hk : AwaySegment lam Γ δ (z k) (n k)) (j : ℕ) :
      β ^ j * S.width k 0 ≤ S.width k (min j (n k)) := by
    obtain ⟨hpos, _, hstep⟩ := crossing_width_steps S k (hadm k hk)
    change (∀ i, 0 ≤ i → i ≤ n k → 0 < S.width k i) at hpos
    induction j with
    | zero => simp
    | succ j ih =>
      by_cases hj : j < n k
      · have hu : S.height k j ≤ M := by
          have hh := (awaySegment_height_le hΓ hΓa hδ hk hj.le).trans
            (ENNReal.ofReal_le_ofReal
              (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hR.1 (Nat.zero_le j)) hδ.le)))
          change (lagHeight lam Γ (z k) (n k) 0 j).toReal ≤ M
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq
            (ENNReal.toReal_ofReal (Real.sqrt_nonneg _))
        have hstep' := (div_eq_iff (hpos j (Nat.zero_le _) hj.le).ne').mp
          (hstep j (Nat.zero_le _) hj)
        rw [Nat.min_eq_left hj.le] at ih
        rw [Nat.min_eq_left (Nat.succ_le_of_lt hj), hstep', pow_succ]
        calc
          β ^ j * β * S.width k 0 = β * (β ^ j * S.width k 0) := by ring
          _ ≤ β * S.width k j := mul_le_mul_of_nonneg_left ih hβ.le
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (B_antitone_nonneg ENNReal.toReal_nonneg hu) (hpos j (Nat.zero_le _) hj.le).le
      · have hj' := le_of_not_gt hj
        rw [Nat.min_eq_right hj'] at ih
        rw [Nat.min_eq_right (hj'.trans (Nat.le_succ j)), pow_succ, mul_assoc]
        exact (mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (hpos 0 le_rfl (Nat.zero_le _)).le hβ1)
          (pow_nonneg hβ.le j)).trans ih
  let entry : ℕ → ℕ := fun k =>
    if h : ∃ i, i ≤ n k ∧ S.width k i ≤ 4 * C * e k then Nat.find h else 0
  have hentry : ∀ᶠ k in atTop, entry k ≤ n k ∧ S.width k (entry k) ≤ 4 * C * e k := by
    filter_upwards [hseg] with k hk
    have h : ∃ i, i ≤ n k ∧ S.width k i ≤ 4 * C * e k :=
      ⟨n k, le_rfl, hk.2.2.2.trans (by
        change C * e k ≤ 4 * C * e k
        nlinarith [mul_pos hC hk.2.1])⟩
    simpa [entry, h] using Nat.find_spec h
  have hentry_tendsto : Tendsto entry atTop atTop := by
    refine tendsto_atTop.mpr fun N => ?_
    filter_upwards [hentry, hseg, hlarge.eventually_gt_atTop (4 * C / β ^ N)] with k hidx hk hbig
    have hbig' : 4 * C * e k < β ^ N * S.width k 0 := by
      have h := (div_lt_iff₀ (pow_pos hβ N)).mp hbig
      have hh := mul_lt_mul_of_pos_right h hk.2.1
      calc
        4 * C * e k < ((S.width k 0 / e k) * β ^ N) * e k := hh
        _ = β ^ N * S.width k 0 := by field_simp [hk.2.1.ne']
    by_contra! hlt
    obtain ⟨_, hanti, _⟩ := crossing_width_steps S k (hadm k hk.1)
    have hh := hanti (entry k) (min N (n k)) (Nat.zero_le _) (le_min hlt.le hidx.1)
      (min_le_right _ _)
    exact (not_lt_of_ge hidx.2) (hbig'.trans_le ((hlower k hk.1 N).trans hh))
  let p : ℕ → ℕ := fun k => entry k - 1
  have hp : Tendsto p atTop atTop := by
    refine tendsto_atTop.mpr fun N => ?_
    exact ((tendsto_atTop.mp hentry_tendsto) (N + 1)).mono fun _ h => by
      dsimp [p]
      omega
  have hbracket : ∀ᶠ k in atTop,
      S.AdmissibleAt k ∧ S.Brackets k (p k) (n k) (e k) (2 * C) (4 * C) ∧
      0 < δ ∧ ∀ i ∈ Finset.Ico (p k) (n k),
        PuzzlePieceDefined lam Γ (0 + i) 0 ∧ δ ≤ ‖lagPoint lam (z k) (n k) i‖ := by
    filter_upwards [hseg, hentry, hentry_tendsto.eventually_gt_atTop 0] with k hk hidx hpos
    have h : ∃ i, i ≤ n k ∧ S.width k i ≤ 4 * C * e k := ⟨entry k, hidx⟩
    have hcut : 4 * C * e k < S.width k (p k) := by
      apply lt_of_not_ge
      intro hle
      have hp' : p k < entry k := Nat.sub_lt hpos zero_lt_one
      have hmin : entry k ≤ p k := by
        simpa [entry, h] using
          (Nat.find_min' h ⟨hp'.le.trans hidx.1, hle⟩)
      omega
    have hlast : S.width k (n k) < 2 * C * e k :=
      hk.2.2.2.trans_lt (by nlinarith [mul_pos hC hk.2.1])
    refine ⟨hadm k hk.1, ⟨hk.2.1, Nat.zero_le _, ?_, le_rfl, hcut, hlast⟩, hδ, ?_⟩
    · change entry k - 1 < n k
      omega
    · intro i _
      exact ⟨hΓa (0 + i), hk.1.2 _ (Nat.sub_le _ _)⟩
  have hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ i ∈ Finset.Ico (p k) (n k),
      centralRadius lam Γ (0 + i) / δ ≤ ε := by
    intro ε hε
    have hsmallR := hR.2.eventually_lt_const (mul_pos hε hδ)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hsmallR
    filter_upwards [(tendsto_atTop.mp hp) N] with k hk i hi
    rw [zero_add]
    exact ((div_lt_iff₀ hδ).mpr (hN i (hk.trans (Finset.mem_Ico.mp hi).1))).le
  obtain ⟨_, a, b, hband, _, _, henergy⟩ :=
    width_crossing_of_small_radii atTop S p n e (fun _ => δ) (2 * C) (4 * C)
      (by positivity) (by linarith) hbracket hsmall
  have ha : ∀ᶠ k in atTop, p k < a k := hband.mono fun _ hk => hk.1
  refine ⟨a, b, ?_, tendsto_atTop_mono' atTop
    (ha.mono fun k hk => show p k ≤ a k - 1 from by omega) hp, ?_⟩
  · filter_upwards [hband, hbracket] with k hk hbr
    obtain ⟨hpa, hab, hbn, hiff⟩ := hk
    have hamem : a k ∈ Finset.Icc (a k) (b k) := Finset.mem_Icc.mpr ⟨le_rfl, hab⟩
    have hwa := (hiff (a k)).mpr hamem
    obtain ⟨_, hanti, _⟩ := crossing_width_steps S k hbr.1
    have hprev : 4 * C * e k < S.width k (a k - 1) := by
      apply lt_of_not_ge
      intro hle
      have hlow := hwa.2.2.1.trans (hanti (a k - 1) (a k) (Nat.zero_le _)
        (Nat.sub_le _ _) (hab.trans hbn.le))
      have hmem := (hiff (a k - 1)).mp ⟨Nat.zero_le _, by omega, hlow, hle⟩
      have hge := (Finset.mem_Icc.mp hmem).1
      omega
    refine ⟨by omega, hab, hbn, hprev, fun i => ?_⟩
    change (i ≤ n k ∧ 2 * C * e k ≤ S.width k i ∧ S.width k i ≤ 4 * C * e k) ↔ _
    constructor
    · intro hi
      have hil : i < n k := by
        by_contra! hil
        have heq := le_antisymm hi.1 hil
        exact hbr.2.1.2.2.2.2.2.not_ge (heq ▸ hi.2.1)
      exact (hiff i).mp ⟨Nat.zero_le _, hil, hi.2⟩
    · intro hi
      have hi' := (hiff i).mpr hi
      exact ⟨hi'.2.1.le, hi'.2.2⟩
  · have hquot : 4 * C / (2 * C) = 2 := by field_simp [hC.ne']; ring
    simpa [S, CrossingFamily.height, Specs.YeChenExp.CEnergyDef.intervalEnergy, hquot] using henergy

open Specs.YeChenExp.CCount (activeIntervalLags)
open Specs.YeChenExp.CHistoryDef (shortIntervalMultiplicity)
open Specs.YeChenExp.CEnergyDef (EnergyInterval intervalEnergy)
open Specs.YeChenExp.CInverse (IsLagInverse)
open Specs.YeChenExp.CWidthDef (additiveTerminal)

private def ReturnOnWidthBand : Prop :=
  ∀ (lam : ℂ) (Γ : Set ℂ) (M c₁ c₂ c₃ C δ : ℝ),
    0 ≤ M → 0 < c₁ → 0 < c₂ → 0 < c₃ → 0 < C → 0 < δ →
    ∃ R : ℝ, 0 < R ∧
      ∀ (z : ℕ → ℂ) (n a b : ℕ → ℕ) (e : ℕ → ℝ),
        (∀ᶠ k in atTop, EnergyInterval lam Γ (z k) (n k) 0 (a k) (b k) δ ∧
          PuzzlePieceDefined lam Γ (a k) 0 ∧
          (∀ j ≤ n k, lagHeight lam Γ (z k) (n k) 0 j ≤ ENNReal.ofReal M) ∧
          0 < e k ∧ e k ≤ C ∧
          (∀ j ∈ Finset.Icc (a k) (b k),
            c₁ * e k ≤ Specs.YeChenExp.CWidthDef.additiveWidth lam Γ (z k) (n k) 0 j ∧
            Specs.YeChenExp.CWidthDef.additiveWidth lam Γ (z k) (n k) 0 j ≤ c₂ * e k) ∧
          c₃ ≤ intervalEnergy lam Γ (z k) (n k) 0 (a k) (b k)) →
        Tendsto (fun k => centralRadius lam Γ (a k) / δ) atTop (𝓝 0) →
        ∃ (D : ℕ → ℕ) (h : ℕ → ℂ → ℂ),
          (∀ᶠ k in atTop, 1 ≤ D k ∧ D k ≤ n k ∧
            IsLagInverse lam (lagPiece lam Γ (z k) (n k) 0 (D k)) (D k)
              ((f lam)^[n k - D k] (z k)) (additiveTerminal ((f lam)^[n k] (z k)))
              (R * e k) (h k)) ∧
          Tendsto (fun k => (D k : ℝ) / (n k : ℝ)) atTop (𝓝 0) ∧
          TendstoLocallyUniformlyOn
            (fun k v => ((f lam)^[D k] ((f lam)^[n k] (z k) + (e k : ℂ) * v) -
              (f lam)^[n k] (z k)) / (e k : ℂ)) id atTop (disk 0 R) ∧
          TendstoLocallyUniformlyOn
            (fun k v => (h k ((e k : ℂ) * v) - (f lam)^[n k] (z k)) / (e k : ℂ))
            id atTop (disk 0 R)

private theorem awayWidthReturn_of_widthBandReturn (hshift : ReturnOnWidthBand) :
    awayWidthReturn_type := by
  intro lam Γ δ C hΓ hΓa hJulia hδ hC
  let M := Real.sqrt (centralRadius lam Γ 0 / δ)
  have hcent := centralRadius_tendsto_zero hΓ hJulia hΓa
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  obtain ⟨κ, hκ, hRadius⟩ := inverseRadius_lower_bound_of_awaySegment hΓ hΓa hJulia hδ
  let C' := max C (C / κ)
  have hC' : 0 < C' := hC.trans_le (le_max_left _ _)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨R, hR, hshift'⟩ := hshift lam Γ M (2 * C') (4 * C') (3 * Real.log 2) C' δ
    hM (by positivity) (by positivity) (by positivity) hC' hδ
  refine ⟨R, hR, ?_⟩
  intro z n e
  dsimp only
  intro hseg hlarge hend
  let W := fun k => Specs.YeChenExp.CWidthDef.additiveWidth lam Γ (z k) (n k) 0
  have hwidth : ∀ᶠ k in atTop, W k (n k) ≤ C' * e k := by
    rcases hend with hend | ⟨hs, hse⟩
    · filter_upwards [hseg, hend] with k hk hw
      exact hw.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hk.2.1.le)
    · filter_upwards [hseg, hs.eventually_lt_const zero_lt_one, hse] with k hk hsmall hsbound
      have hfinite : truncatedInverseRadius lam (n k) (z k) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
      have hw := ENNReal.toReal_mono hfinite (hRadius (z k) (n k) hk.1)
      rw [ENNReal.toReal_ofReal'] at hw
      have hmin := (le_max_left _ _).trans hw
      have hprod : κ * W k (n k) ≤ (truncatedInverseRadius lam (n k) (z k)).toReal := by
        rcases min_choice (1 : ℝ) (κ * W k (n k)) with h | h
        · exact False.elim (hsmall.not_ge (h ▸ hmin))
        · exact h ▸ hmin
      calc
        W k (n k) ≤ κ⁻¹ * (C * e k) := (le_inv_mul_iff₀ hκ).mpr (hprod.trans hsbound)
        _ = (C / κ) * e k := by rw [div_eq_mul_inv]; ring
        _ ≤ C' * e k := mul_le_mul_of_nonneg_right (le_max_right _ _) hk.2.1.le
  have hseg' : ∀ᶠ k in atTop, AwaySegment lam Γ δ (z k) (n k) ∧ 0 < e k ∧
      e k ≤ C' ∧ W k (n k) ≤ C' * e k := by
    filter_upwards [hseg, hwidth] with k hk hw
    exact ⟨hk.1, hk.2.1, hk.2.2.trans (le_max_left _ _), hw⟩
  obtain ⟨a, b, hab, ha, henergy⟩ :=
    widthCrossing_of_awaySegments lam Γ δ C' hΓ hΓa hJulia hδ hC' z n e hseg' hlarge
  have hheight (k : ℕ) (hk : AwaySegment lam Γ δ (z k) (n k)) (j : ℕ) (hj : j ≤ n k) :
      lagHeight lam Γ (z k) (n k) 0 j ≤ ENNReal.ofReal M :=
    (awaySegment_height_le hΓ hΓa hδ hk hj).trans (ENNReal.ofReal_le_ofReal
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hcent.1 (Nat.zero_le _)) hδ.le)))
  have hrad : Tendsto (fun k => centralRadius lam Γ (a k) / δ) atTop (𝓝 0) := by
    have ha' : Tendsto a atTop atTop :=
      tendsto_atTop_mono (fun k => Nat.sub_le (a k) 1) ha
    simpa using (hcent.2.comp ha').div_const δ
  have hevent : ∀ᶠ k in atTop, 3 * Real.log 2 ≤
      Specs.YeChenExp.CEnergyDef.intervalEnergy lam Γ (z k) (n k) 0 (a k) (b k) :=
    (henergy.eventually (eventually_gt_nhds
      (by linarith : 3 * Real.log 2 < 6 * Real.log 2))).mono
      fun _ hi => hi.le
  apply hshift' z n a b e ?_ hrad
  filter_upwards [hseg', hab, hevent] with k hk hband hE
  exact ⟨⟨hΓ, awaySegment_admissible hk.1, hband.1, hband.2.1, hband.2.2.1.le, hδ,
      fun j _ => hk.1.2 _ (Nat.sub_le _ _)⟩, hΓa (a k), hheight k hk.1,
    hk.2.1, hk.2.2.1, fun j hj => ((hband.2.2.2.2 j).mpr hj).2, hE⟩


open Specs.YeChenExp.CHistoryDef (IsAffineInverseHistory historyMark)
open Specs.YeChenExp.MEndpointReturnMultiplicity

private theorem restrictLagInverse {c : ℂ} {U : Set ℂ} {i : ℕ} {y : ℂ}
    {τ h : ℂ → ℂ} {r s : ℝ} (hs : 0 < s) (hsr : s ≤ r)
    (hinv : IsLagInverse c U i y τ r h) : IsLagInverse c U i y τ s h := by
  have hsub : disk 0 s ⊆ disk 0 r := ball_subset_ball hsr
  obtain ⟨_, hmark, huni, hmap, hright⟩ := hinv
  exact ⟨hs, hmark, ⟨⟨isOpen_ball, fun v hv => huni.1.2 v (hsub hv)⟩, huni.2.mono hsub⟩,
    hmap.mono_left hsub, hright.mono hsub⟩

private theorem rescaleReturn {G : ℕ → ℂ → ℂ} {e : ℕ → ℝ} {s t : ℝ}
    (hs : 0 < s) (he : ∀ᶠ k in atTop, 0 < e k)
    (h : TendstoUniformlyOn
      (fun k v => G k (((s * e k : ℝ) : ℂ) * v) / ((s * e k : ℝ) : ℂ))
      id atTop (closedBall 0 t)) :
    TendstoLocallyUniformlyOn (fun k v => G k ((e k : ℂ) * v) / (e k : ℂ))
      id atTop (disk 0 (s * t)) := by
  apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [he, h (ε / s) (div_pos hε hs)] with k hek hk v hv
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have heC : (e k : ℂ) ≠ 0 := by exact_mod_cast hek.ne'
  have hmem : v / (s : ℂ) ∈ closedBall 0 t := by
    have hv' : ‖v‖ < s * t := by simpa [Specs.YeChenExp.Base.disk, mem_ball, dist_zero_right] using hv
    rw [mem_closedBall, dist_zero_right, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    exact (div_le_iff₀ hs).mpr (by simpa [mul_comm] using hv'.le)
  have hb := hk (v / (s : ℂ)) hmem
  simp only [id, Complex.ofReal_mul, dist_eq_norm] at hb ⊢
  have harg : (s : ℂ) * (e k : ℂ) * (v / (s : ℂ)) = (e k : ℂ) * v := by
    field_simp
  rw [harg] at hb
  have heq : v - G k ((e k : ℂ) * v) / (e k : ℂ) =
      (s : ℂ) * (v / (s : ℂ) - G k ((e k : ℂ) * v) / ((s : ℂ) * (e k : ℂ))) := by
    field_simp
  rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  exact (mul_lt_mul_of_pos_left hb hs).trans_eq (mul_div_cancel₀ ε hs.ne')

private theorem returnOnWidthBand_of_multiplicity
    (hmultiplicity : endpointReturnMultiplicity_type) : ReturnOnWidthBand := by
  classical
  intro lam Γ M c₁ c₂ c₃ C δ hM hc₁ hc₂ hc₃ hC hδ
  obtain ⟨κ, α, β, hκ, hα, hβ, hdisks⟩ := additiveInverseDisks M hM
  let s := κ * c₁
  have hs : 0 < s := mul_pos hκ hc₁
  refine ⟨s * (1 / 8), mul_pos hs (by norm_num), ?_⟩
  intro z n a b e hinput hrad
  let ξ := fun k => (f lam)^[n k] (z k)
  let τ : ℕ → ℂ ≃ᵃ[ℂ] ℂ := fun k => AffineEquiv.vaddConst ℂ (ξ k)
  let y := fun k => lagPoint lam (z k) (n k)
  let W := fun k => Specs.YeChenExp.CWidthDef.additiveWidth lam Γ (z k) (n k) 0
  let ρ := fun k => Specs.YeChenExp.CHeightDef.lagRadius lam Γ (z k) (n k) 0
  let S := fun k => activeIntervalLags lam Γ (z k) (n k) 0 (a k) (b k)
  let r := fun k => s * e k
  have hτ (k : ℕ) (v : ℂ) : τ k v = ξ k + v := add_comm v (ξ k)
  have hτinv (k : ℕ) (v : ℂ) : (τ k).symm v = v - ξ k := rfl
  let Valid (k : ℕ) (h : ℕ → ℂ → ℂ) :=
    IsAffineInverseHistory (f lam) (τ k) (r k) (b k) h ∧
      ∀ j ≤ b k,
        IsLagInverse lam (lagPiece lam Γ (z k) (n k) 0 j) j (y k j)
          (additiveTerminal (ξ k)) (r k) (h j) ∧
        α * (ρ k j / W k j) ≤ ‖deriv (h j) 0‖ ∧
        ‖deriv (h j) 0‖ ≤ β * (ρ k j / W k j)
  have hevent : ∀ᶠ k in atTop, ∃ h, Valid k h := by
    filter_upwards [hinput] with k hk
    obtain ⟨hE, _, hheight, he, _, hband, _⟩ := hk
    obtain ⟨hΓ, hadm, ha, hab, hbn, _, _⟩ := hE
    obtain ⟨h, hcoh, _, hinv⟩ := hdisks hΓ hadm (b k) hbn
      (hheight 0 (Nat.zero_le _)) (fun j hj => hheight j ((Finset.mem_Ico.mp hj).2.le.trans hbn))
    have hξ : y k 0 = ξ k := by
      change (f lam)^[n k - 0] (z k) = (f lam)^[n k] (z k)
      rw [Nat.sub_zero]
    let T : CrossingFamily := ⟨false, fun _ => lam, fun _ => Γ, z, n, fun _ => 0⟩
    obtain ⟨_, hanti, _⟩ := crossing_width_steps T k ⟨hΓ, hadm, by simp [T]⟩
    -- The last width in the band is a lower bound for every earlier width.
    have hradle (j : ℕ) (hj : j ≤ b k) : r k ≤ κ * W k j := by
      have hw : W k (b k) ≤ W k j := hanti j (b k) (Nat.zero_le _) hj hbn
      have hlow := (hband (b k) (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)).1
      exact (mul_assoc κ c₁ (e k)).le.trans (mul_le_mul_of_nonneg_left (hlow.trans hw) hκ.le)
    have hr : 0 < r k := mul_pos hs he
    have hinv' (j : ℕ) (hj : j ≤ b k) :
        IsLagInverse lam (lagPiece lam Γ (z k) (n k) 0 j) j (y k j)
          (additiveTerminal (ξ k)) (r k) (h j) := by
      rw [← hξ]
      exact restrictLagInverse hr (hradle j hj) (hinv j hj).1
    refine ⟨h, ⟨fun v => (hasDerivAt_f lam v).differentiableAt, ?_, hr, ⟨?_, ?_⟩, ?_⟩,
      fun j hj => ⟨hinv' j hj, (hinv j hj).2⟩⟩
    · refine ⟨0, 1, ?_⟩
      change lam * Complex.exp 0 ≠ lam * Complex.exp 1
      intro hEq
      have hEq := (mul_right_inj' hΓ.1).mp hEq
      rw [Complex.exp_zero] at hEq
      have hh : (1 : ℝ) = Real.exp 1 := by
        change (1 : ℂ).re = Real.exp 1
        rw [hEq]
        exact Complex.exp_ofReal_re 1
      exact (Real.one_lt_exp_iff.mpr zero_lt_one).ne hh
    · exact fun j hj => (hinv' j hj).2.2.1
    · intro j hj i hi v hv
      exact lagInverseCoherent_on_common_disk hcoh (fun j hj _ => (hinv j hj).1.2.2.2.2)
        hj hi ⟨ball_subset_ball (hradle j hj) hv, ball_subset_ball (hradle i (hi.trans hj)) hv⟩
    · intro v _
      rw [hcoh.1]
      change additiveTerminal (y k 0) v = τ k v
      rw [hξ, hτ]
      rfl
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  let h : ℕ → ℕ → ℂ → ℂ := fun k =>
    if hk : N ≤ k then (hN k hk).choose else fun _ => id
  have hdata : ∀ᶠ k in atTop, Valid k (h k) :=
    (eventually_ge_atTop N).mono fun k hk => by
      simpa only [h, dite_eq_left hk] using (hN k hk).choose_spec
  have hmem (k j : ℕ) (hj : j ∈ S k) : j ∈ Finset.Icc (a k) (b k) :=
    (Finset.mem_filter.mp hj).1
  have hlags : ∀ᶠ k in atTop, ∀ j ∈ S k, 0 < j ∧ j ≤ b k ∧ 0 < ρ k j := by
    filter_upwards [hinput] with k hk j hj
    have hj' := Finset.mem_Icc.mp (hmem k j hj)
    exact ⟨hk.1.2.2.1.trans hj'.1, hj'.2, lagRadius_pos hk.1.1 hk.1.2.1
      (hj'.2.trans hk.1.2.2.2.2.1)⟩
  have hderiv : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ k in atTop, ∀ j ∈ S k,
      c * ρ k j ≤ r k * ‖deriv (h k j) 0‖ ∧ r k * ‖deriv (h k j) 0‖ ≤ C * ρ k j := by
    refine ⟨s * α / c₂, s * β / c₁, by positivity, by positivity, ?_⟩
    filter_upwards [hdata, hinput, hlags] with k hd hk hl j hj
    obtain ⟨_, hlo, hhi⟩ := hd.2 j (hl j hj).2.1
    obtain ⟨hw₁, hw₂⟩ := hk.2.2.2.2.2.1 j (hmem k j hj)
    have he := hk.2.2.2.1
    have hw := (mul_pos hc₁ he).trans_le hw₁
    have hlow := div_le_div_of_nonneg_left (hl j hj).2.2.le hw hw₂
    have hupp := div_le_div_of_nonneg_left (hl j hj).2.2.le (mul_pos hc₁ he) hw₁
    have hr := mul_pos hs he
    constructor
    · calc
        s * α / c₂ * ρ k j = r k * (α * (ρ k j / (c₂ * e k))) := by
          dsimp [r]
          field_simp
        _ ≤ r k * (α * (ρ k j / W k j)) := by gcongr
        _ ≤ r k * ‖deriv (h k j) 0‖ := mul_le_mul_of_nonneg_left hlo hr.le
    · calc
        r k * ‖deriv (h k j) 0‖ ≤ r k * (β * (ρ k j / W k j)) :=
          mul_le_mul_of_nonneg_left hhi hr.le
        _ ≤ r k * (β * (ρ k j / (c₁ * e k))) := by gcongr
        _ = s * β / c₁ * ρ k j := by
          dsimp [r]
          field_simp
  have hcount := hmultiplicity atTop lam Γ z n a b δ
    (hinput.mono fun _ hk => ⟨hk.1, hk.2.1⟩) hrad
    ⟨c₃, hc₃, hinput.mono fun _ hk => hk.2.2.2.2.2.2⟩
  have hcount' (η : ℝ) (hη : 0 < η) :
      Tendsto (fun k => shortIntervalMultiplicity η 0 (S k) (historyMark (h k)) (ρ k))
        atTop atTop := by
    apply (hcount η hη).congr'
    filter_upwards [hdata] with k hk
    have hcluster (u : ℝ) (w : ℂ) (t : ℝ) :
        Specs.YeChenExp.CHistoryDef.shortIntervalCluster η 0 (S k) (y k) (ρ k) u w t =
        Specs.YeChenExp.CHistoryDef.shortIntervalCluster η 0 (S k) (historyMark (h k)) (ρ k) u w t := by
      unfold Specs.YeChenExp.CHistoryDef.shortIntervalCluster
      apply Finset.filter_congr
      intro j hj
      have hmark := (hk.2 j (Finset.mem_Icc.mp (hmem k j hj)).2).1.2.1
      simp only [Specs.YeChenExp.CHistoryDef.historyMark, hmark]
    change shortIntervalMultiplicity η 0 (S k) (y k) (ρ k) = _
    simp only [Specs.YeChenExp.CHistoryDef.shortIntervalMultiplicity, hcluster]
  obtain ⟨I, D, htimes, hgap, hinv, _, hfwd⟩ :=
    repeatedHistoryBranch atTop le_rfl (f lam) τ r (fun _ => 0) b h S ρ
      (hdata.mono fun _ hk => hk.1) hlags hderiv hcount'
  have htimes' : ∀ᶠ k in atTop, 0 < I k ∧ 0 < D k ∧ D k ≤ b k ∧ I k ≤ n k := by
    filter_upwards [htimes, hlags, hinput] with k ht hl hk
    have hsum := (hl _ ht.2.1).2.1
    exact ⟨(hl _ ht.1).1, ht.2.2, by omega, (hl _ ht.1).2.1.trans hk.1.2.2.2.2.1⟩
  have he : ∀ᶠ k in atTop, 0 < e k := hinput.mono fun _ hk => hk.2.2.2.1
  refine ⟨D, fun k => h k (D k), ?_, ?_, ?_, ?_⟩
  · filter_upwards [hdata, htimes', hinput] with k hd ht hk
    have hek := hk.2.2.2.1
    refine ⟨ht.2.1, ht.2.2.1.trans hk.1.2.2.2.2.1, ?_⟩
    exact restrictLagInverse (mul_pos (mul_pos hs (by norm_num)) hek)
      (by dsimp [r]; nlinarith [mul_pos hs hek]) (hd.2 _ ht.2.2.1).1
  · simp only [Nat.cast_zero, sub_zero] at hgap
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hgap
    filter_upwards [htimes'] with k ht
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast ht.1)
      (by exact_mod_cast ht.2.2.2)
  · have hfwd' : TendstoUniformlyOn
        (fun k v => ((f lam)^[D k] (ξ k + (r k : ℂ) * v) - ξ k) / (r k : ℂ))
        id atTop (closedBall 0 (1 / 8)) := by simpa only [hτ, hτinv] using hfwd
    exact rescaleReturn (G := fun k v => (f lam)^[D k] (ξ k + v) - ξ k) hs he hfwd'
  · have hinv' : TendstoUniformlyOn
        (fun k v => (h k (D k) ((r k : ℂ) * v) - ξ k) / (r k : ℂ))
        id atTop (closedBall 0 (1 / 8)) := by
      have hsub : closedBall (0 : ℂ) (1 / 8) ⊆ closedBall 0 (1 / 2) :=
        closedBall_subset_closedBall (by norm_num)
      simpa only [Specs.YeChenExp.CHistoryDef.normalizedBranch, comp_apply, hτinv] using hinv.mono hsub
    exact rescaleReturn (G := fun k v => h k (D k) v - ξ k) hs he hinv'

/-- The marked additive return, conditional on multiplicity divergence for the
positive-energy crossing intervals. -/
theorem endpointMarkedReturn_conditional (hmultiplicity : endpointReturnMultiplicity_type) :
    Specs.YeChenExp.MEndpointReturnBranches.endpointMarkedReturn_type :=
  awayWidthReturn_of_widthBandReturn (returnOnWidthBand_of_multiplicity hmultiplicity)

end YeChenExp

theorem _root_.«YeChenExp».«endpointMarkedReturn» : _root_.«Specs».«YeChenExp».«MEndpointReturnBranches».«endpointMarkedReturn_type» :=
  @_root_.«YeChenExp».«endpointMarkedReturn_conditional» (@_root_.«YeChenExp».«endpointReturnMultiplicity»)
