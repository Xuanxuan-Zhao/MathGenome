import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MAwayWidth
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CCrossing
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CInverse
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CShrink
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CShift
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRadiusStep
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter Function Set
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp.MAwayWidth
open Specs.YeChenExp.CCrossing (CrossingFamily)
open Specs.YeChenExp.CInverse (IsLagInverse)
open Specs.YeChenExp.CLossDef (B)
open Specs.YeChenExp.CEnergyDef (EnergyInterval intervalEnergy)

open private B_bounds from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CWidthLoss
open private ofReal_le_inverseRadius from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRadiusStep

private theorem awayAdmissible {c : ℂ} {Γ : Set ℂ} {δ : ℝ} {z : ℂ} {n : ℕ}
    (h : AwaySegment c Γ δ z n) : PuzzleAdmissible c Γ z n 0 := by
  apply (puzzleAdmissible_iff c Γ z n 0).2
  simpa [Specs.YeChenExp.CPuzzleDef.PuzzlePieceDefined,
    Specs.YeChenExp.CPuzzleDef.puzzleBoundaryAt, Specs.YeChenExp.CPuzzleDef.lagPoint] using h.1

private theorem awayMark {c : ℂ} {Γ : Set ℂ} {δ : ℝ} {z : ℂ} {n : ℕ}
    (h : AwaySegment c Γ δ z n) (i : ℕ) : δ ≤ ‖lagPoint c z n i‖ :=
  h.2 _ (Nat.sub_le _ _)

private theorem awayHeight_le {c : ℂ} {Γ : Set ℂ} {δ : ℝ} {z : ℂ} {n i : ℕ}
    (hΓ : PuzzleBoundary c Γ) (hOrbit : CentralOrbitAvoids c Γ)
    (hδ : 0 < δ) (h : AwaySegment c Γ δ z n) (hi : i ≤ n) :
    lagHeight c Γ z n 0 i ≤ ENNReal.ofReal (Real.sqrt (centralRadius c Γ i / δ)) := by
  have hy := awayMark h i
  have hne : lagPoint c z n i ≠ 0 := norm_pos_iff.mp (hδ.trans_le hy)
  have hfinite : lagHeight c Γ z n 0 i ≠ ⊤ := fun heq =>
    hne ((lagHeight_eq_top_iff c Γ z n 0 i (awayAdmissible h) hi).mp heq)
  have hpiece : PuzzlePieceDefined c Γ (0 + i) 0 := by
    simpa [Specs.YeChenExp.CPuzzleDef.PuzzlePieceDefined,
      Specs.YeChenExp.CPuzzleDef.puzzleBoundaryAt, Specs.YeChenExp.Exp.a] using hOrbit i
  have hs := lagHeight_le_sqrt hΓ (awayAdmissible h) hi hne hpiece
  rw [← ENNReal.ofReal_toReal hfinite]
  apply ENNReal.ofReal_le_ofReal
  exact hs.trans (Real.sqrt_le_sqrt (by
    rw [Nat.zero_add]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hδ hy))

theorem awayWidthBounds : awayWidthBounds_type := by
  intro c Γ δ hΓ hOrbit hJ hδ
  obtain ⟨hanti, hR⟩ := centralRadius_tendsto_zero hΓ hJ hOrbit
  let M := Real.sqrt (centralRadius c Γ 0 / δ)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  obtain ⟨κ, A, B₁, hκ, _, _, hInv⟩ := additiveInverseDisks M hM
  have hheight (z : ℂ) (n : ℕ) (hz : AwaySegment c Γ δ z n) (i : ℕ) (hi : i ≤ n) :
      lagHeight c Γ z n 0 i ≤ ENNReal.ofReal M :=
    (awayHeight_le hΓ hOrbit hδ hz hi).trans (ENNReal.ofReal_le_ofReal
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hanti (Nat.zero_le i)) hδ.le)))
  refine ⟨M, κ, hM, hκ, ?_, ?_⟩
  · intro z n hz
    refine ⟨fun i hi => hheight z n hz i hi, ?_⟩
    obtain ⟨branches, _, _, hbranches⟩ := hInv hΓ (awayAdmissible hz) n le_rfl
      (hheight z n hz 0 (Nat.zero_le n))
      (fun j hj => hheight z n hz j (Finset.mem_Ico.mp hj).2.le)
    obtain ⟨hr, hzero, hhol, _, hinv⟩ := (hbranches n le_rfl).1
    let y := (f c)^[n] z
    let r := κ * additiveWidth c Γ z n 0 n
    let g : ℂ → ℂ := fun w => branches n (w - y)
    have hshift : MapsTo (fun w : ℂ => w - y) (disk y r) (disk 0 r) := by
      intro w hw
      simpa [Specs.YeChenExp.Base.disk, Metric.mem_ball, dist_eq_norm] using hw
    have ha : lagPoint c z n 0 = y := rfl
    have hb : lagPoint c z n n = z := by simp [Specs.YeChenExp.CPuzzleDef.lagPoint]
    have hg : IsMarkedInverseBranch c n z r g := by
      refine ⟨⟨⟨Metric.isOpen_ball, ?_⟩, ?_⟩, ?_, ?_⟩
      · intro w hw
        exact (hhol.1.2 _ (hshift hw)).comp w ((differentiableAt_id (x := w)).sub_const y)
      · intro w hw v hv heq
        exact sub_left_injective (hhol.2 (hshift hw) (hshift hv) heq)
      · intro w hw
        have heq := hinv (hshift hw)
        change (f c)^[n] (g w) = w
        change (f c)^[n] (branches n (w - y)) =
          additiveTerminal (lagPoint c z n 0) (w - y) at heq
        rw [ha] at heq
        simpa [g, Specs.YeChenExp.CWidthDef.additiveTerminal, add_comm y] using heq
      · simpa [g, y, hb] using hzero
    change ENNReal.ofReal (min 1 r) ≤ min 1 (inverseRadius c n z)
    rw [ENNReal.ofReal_min, ENNReal.ofReal_one]
    exact min_le_min_left _ (ofReal_le_inverseRadius hr hg)
  · intro ε hε
    have hev := hR.eventually (gt_mem_nhds (show 0 < δ * ε ^ 2 by positivity))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    refine ⟨N, fun z n hz i hNi hin => (awayHeight_le hΓ hOrbit hδ hz hin).trans ?_⟩
    apply ENNReal.ofReal_le_ofReal
    apply (Real.sqrt_le_iff).mpr
    exact ⟨hε.le, (div_le_iff₀ hδ).mpr (by simpa [mul_comm] using (hN i hNi).le)⟩


private theorem precedingThreshold (W : ℕ → ℝ) (q : ℕ) (t : ℝ)
    (h₀ : t < W 0) (hq : W q ≤ t) :
    ∃ p, p < q ∧ t < W p ∧ W (p + 1) ≤ t := by
  let hex : ∃ i, W i ≤ t := ⟨q, hq⟩
  have hi := Nat.find_spec hex
  have hle := Nat.find_min' hex hq
  have hpos : 0 < Nat.find hex := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at hi
    exact h₀.not_ge hi
  refine ⟨Nat.find hex - 1, by omega, lt_of_not_ge (Nat.find_min hex (by omega)), ?_⟩
  rwa [show Nat.find hex - 1 + 1 = Nat.find hex by omega]

theorem awayWidthCrossingAlong : awayWidthCrossingAlong_type := by
  intro F c Γ δ C hΓ hOrbit hJ hδ hC z n e
  dsimp only
  intro hseg hinit
  let W := fun k => Specs.YeChenExp.CWidthDef.additiveWidth c Γ (z k) (n k) 0
  let S : CrossingFamily := ⟨false, fun _ => c, fun _ => Γ, z, n, fun _ => 0⟩
  have hadm (k : ℕ) (hk : AwaySegment c Γ δ (z k) (n k)) : S.AdmissibleAt k :=
    ⟨hΓ, awayAdmissible hk, by simp [S]⟩
  obtain ⟨M, κ, hM, _, hbounds, hsmall⟩ := awayWidthBounds c Γ δ hΓ hOrbit hJ hδ
  have hβ := B_bounds hM
  have hbracket : ∀ᶠ k in F, ∃ p, p < n k ∧
      4 * C * e k < W k p ∧ W k (p + 1) ≤ 4 * C * e k := by
    filter_upwards [hseg, (tendsto_atTop.1 hinit) (4 * C + 1)] with k hk hbig
    have ht : 4 * C * e k < W k 0 := (lt_div_iff₀ hk.2.1).mp (by linarith)
    exact precedingThreshold (W k) (n k) (4 * C * e k) ht
      (hk.2.2.2.trans (mul_le_mul_of_nonneg_right (by linarith) hk.2.1.le))
  classical
  have hpExist (k : ℕ) : ∃ p, (∃ p, p < n k ∧
      4 * C * e k < W k p ∧ W k (p + 1) ≤ 4 * C * e k) →
        p < n k ∧ 4 * C * e k < W k p ∧ W k (p + 1) ≤ 4 * C * e k := by
    by_cases h : ∃ p, p < n k ∧ 4 * C * e k < W k p ∧ W k (p + 1) ≤ 4 * C * e k
    · obtain ⟨p, hp⟩ := h
      exact ⟨p, fun _ => hp⟩
    · exact ⟨0, fun he => (h he).elim⟩
  choose p hp using hpExist
  have hpEvent : ∀ᶠ k in F, p k < n k ∧
      4 * C * e k < W k (p k) ∧ W k (p k + 1) ≤ 4 * C * e k :=
    hbracket.mono fun k hk => hp k hk
  have hheight (k i : ℕ) (hk : AwaySegment c Γ δ (z k) (n k)) (hi : i ≤ n k) :
      S.height k i ≤ M := by
    simpa [CrossingFamily.height, S, ENNReal.toReal_ofReal hM] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top ((hbounds (z k) (n k) hk).1 i hi)
  have hlower (k : ℕ) (hk : AwaySegment c Γ δ (z k) (n k)) (i : ℕ) (hi : i ≤ n k) :
      B M ^ i * W k 0 ≤ W k i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hprev := (width_preceding_le S k (i + 1) M 1 (W k (i + 1))
        (hadm k hk) (by omega) (by simp [CrossingFamily.first, S]) hi
        (by simpa using hheight k i hk (by omega)) (by
          change W k (i + 1) ≤ W k (i + 1) * 1
          rw [mul_one])).1
      change W k (i + 1 - 1) ≤ W k (i + 1) / B M at hprev
      have hstep := (le_div_iff₀ hβ.1).mp (by simpa using hprev)
      rw [pow_succ, mul_right_comm]
      exact (mul_le_mul_of_nonneg_right (ih (by omega)) hβ.1.le).trans hstep
  have hpLim : Tendsto p F atTop := by
    apply tendsto_atTop.mpr
    intro j
    let β := B M ^ j
    have hβj : 0 < β := pow_pos hβ.1 _
    filter_upwards [hseg, hpEvent, (tendsto_atTop.1 hinit) (4 * C / β + 1)] with k hk hpₖ hbig
    by_contra! hlt
    have hj : p k + 1 ≤ j := by omega
    have hpow : β ≤ B M ^ (p k + 1) :=
      pow_right_anti₀ hβ.1.le hβ.2 hj
    have hpositive : 0 ≤ W k 0 := by
      have ht : 0 < 4 * C / β := by positivity
      have hpos := (lt_div_iff₀ hk.2.1).mp (show 0 < W k 0 / e k by linarith)
      simpa only [zero_mul] using hpos.le
    have hbound : β * W k 0 ≤ 4 * C * e k :=
      ((mul_le_mul_of_nonneg_right hpow hpositive).trans
        (hlower k hk.1 _ (by omega))).trans hpₖ.2.2
    have hb : W k 0 / e k ≤ 4 * C / β := by
      apply (div_le_iff₀ hk.2.1).mpr
      have he : 4 * C / β * e k = (4 * C * e k) / β := by ring
      rw [he]
      exact (le_div_iff₀ hβj).mpr (by rwa [mul_comm])
    linarith
  have hcrossBrackets : ∀ᶠ k in F, S.AdmissibleAt k ∧
      S.Brackets k (p k) (n k) (e k) (2 * C) (4 * C) := by
    filter_upwards [hseg, hpEvent] with k hk hpₖ
    exact ⟨hadm k hk.1, hk.2.1, Nat.zero_le _, hpₖ.1, le_rfl, hpₖ.2.1,
      hk.2.2.2.trans_lt (mul_lt_mul_of_pos_right (by linarith) hk.2.1)⟩
  have hcrossSmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in F,
      ∀ i ∈ Finset.Ico (p k) (n k), S.height k i ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hsmall ε hε
    filter_upwards [hseg, (tendsto_atTop.1 hpLim) N] with k hk hpₖ i hi
    obtain ⟨hpi, hin⟩ := Finset.mem_Ico.mp hi
    simpa [CrossingFamily.height, S, ENNReal.toReal_ofReal hε.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hN _ _ hk.1 i (hpₖ.trans hpi) hin.le)
  obtain ⟨_, a, b, hab, _, _, henergy⟩ :=
    width_crossing_of_small_heights F S p n e (2 * C) (4 * C)
      (by positivity) (by linarith) hcrossBrackets hcrossSmall
  refine ⟨a, b, ?_, ?_, ?_⟩
  · filter_upwards [hseg, hpEvent, hab] with k hk hpₖ ha
    obtain ⟨hpa, hab, hbn, hband⟩ := ha
    have hwidth (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n k) : W k j ≤ W k i :=
      (width_steps false c Γ (z k) (n k) 0 hΓ (awayAdmissible hk.1) (by simp)).2.1
        i j (Nat.zero_le _) hij hj
    have hmem := (hband (a k)).2 (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)
    change 0 ≤ a k ∧ a k < n k ∧ 2 * C * e k ≤ W k (a k) ∧ _ at hmem
    have hae : a k = p k + 1 := by
      by_contra! hne
      have hLag : p k + 1 < n k := by omega
      have hm : p k + 1 ∈ Finset.Icc (a k) (b k) := (hband (p k + 1)).1
        ⟨Nat.zero_le _, hLag,
          hmem.2.2.1.trans (hwidth _ _ (by omega) hmem.2.1.le), hpₖ.2.2⟩
      have := (Finset.mem_Icc.mp hm).1
      omega
    refine ⟨by omega, hab, hbn, by simpa [hae] using hpₖ.2.1, fun i => ?_⟩
    constructor
    · rintro ⟨hi, hlo, hhi⟩
      have hin : i < n k := by
        by_contra! heq
        obtain rfl := le_antisymm hi heq
        have hlt : C * e k < 2 * C * e k := mul_lt_mul_of_pos_right (by linarith) hk.2.1
        exact (hlt.trans_le hlo).not_ge hk.2.2.2
      exact (hband i).1 ⟨Nat.zero_le _, hin, hlo, hhi⟩
    · intro hi
      obtain ⟨_, hlt, hlo, hhi⟩ := (hband i).2 hi
      exact ⟨hlt.le, hlo, hhi⟩
  · exact tendsto_atTop.mpr fun j => by
      filter_upwards [hab, (tendsto_atTop.1 hpLim) j] with k hk hj
      exact hj.trans (by have := hk.1; omega)
  · have hratio : (4 * C) / (2 * C) = 2 := by
      apply (div_eq_iff (show 2 * C ≠ 0 by positivity)).mpr
      ring
    simpa only [CrossingFamily.height, S, Specs.YeChenExp.CEnergyDef.intervalEnergy, hratio]
      using henergy

theorem awayWidthReturnAlong : awayWidthReturnAlong_type := by
  intro c Γ δ C hΓ hOrbit hJ hδ hC
  obtain ⟨M, κ, hM, hκ, hbounds, _⟩ := awayWidthBounds c Γ δ hΓ hOrbit hJ hδ
  let K := max C (C / κ)
  have hK : 0 < K := hC.trans_le (le_max_left _ _)
  let E := 6 * Real.log 2
  have hE : 0 < E := by dsimp [E]; positivity
  obtain ⟨r, hr, hshift⟩ := shortShift false M (2 * K) (4 * K) (E / 2) C
    hM (by positivity) (by positivity) (by positivity) hC
  refine ⟨r, hr, ?_⟩
  intro F hF z n e
  dsimp only
  intro hseg hinit hend
  let W := fun k => Specs.YeChenExp.CWidthDef.additiveWidth c Γ (z k) (n k) 0
  let s := fun k => (truncatedInverseRadius c (n k) (z k)).toReal
  have hterminal : ∀ᶠ k in F, W k (n k) ≤ K * e k := by
    rcases hend with hW | ⟨hs, hsbound⟩
    · filter_upwards [hseg, hW] with k hk hb
      exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hk.2.1.le)
    · filter_upwards [hseg, hsbound, hs.eventually (gt_mem_nhds zero_lt_one)] with k hk hb hsₖ
      have hbd := (hbounds (z k) (n k) hk.1).2
      change ENNReal.ofReal (min 1 (κ * W k (n k))) ≤ truncatedInverseRadius c (n k) (z k) at hbd
      have hne : truncatedInverseRadius c (n k) (z k) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
      have hWpos : 0 < W k (n k) :=
        (width_steps false c Γ (z k) (n k) 0 hΓ (awayAdmissible hk.1) (by simp)).1 _ (Nat.zero_le _) le_rfl
      have hmin := ENNReal.toReal_mono hne hbd
      rw [ENNReal.toReal_ofReal (le_min zero_le_one (mul_pos hκ hWpos).le)] at hmin
      change min 1 (κ * W k (n k)) ≤ s k at hmin
      have hlt : κ * W k (n k) < 1 := by
        by_contra! hh
        rw [min_eq_left hh] at hmin
        exact (hmin.trans_lt hsₖ).false
      rw [min_eq_right hlt.le] at hmin
      calc
        W k (n k) ≤ (C * e k) / κ := (le_div_iff₀ hκ).2 (by
          rw [mul_comm]
          exact hmin.trans hb)
        _ = (C / κ) * e k := by ring
        _ ≤ K * e k := mul_le_mul_of_nonneg_right (le_max_right _ _) hk.2.1.le
  have hcrossInput : ∀ᶠ k in F, AwaySegment c Γ δ (z k) (n k) ∧ 0 < e k ∧
      e k ≤ K ∧ W k (n k) ≤ K * e k := by
    filter_upwards [hseg, hterminal] with k hk ht
    exact ⟨hk.1, hk.2.1, hk.2.2.trans (le_max_left _ _), ht⟩
  obtain ⟨a, b, hab, haLim, henergy⟩ :=
    awayWidthCrossingAlong F c Γ δ K hΓ hOrbit hJ hδ hK z n e hcrossInput hinit
  have hpiece (i : ℕ) : PuzzlePieceDefined c Γ i 0 := hOrbit i
  have hheight : ∀ᶠ k in F, ∀ i ≤ n k, lagHeight c Γ (z k) (n k) 0 i ≤ ENNReal.ofReal M :=
    hseg.mono fun k hk => (hbounds (z k) (n k) hk.1).1
  have hband (k : ℕ) (hk : ∀ i, (i ≤ n k ∧ 2 * K * e k ≤ W k i ∧ W k i ≤ 4 * K * e k) ↔
      i ∈ Finset.Icc (a k) (b k)) :
      ∀ i ∈ Finset.Icc (a k) (b k), 2 * K * e k ≤ W k i ∧ W k i ≤ 4 * K * e k :=
    fun i hi => ((hk i).2 hi).2
  have hR := (centralRadius_tendsto_zero hΓ hJ hOrbit).2
  have ha : Tendsto a F atTop := tendsto_atTop.mpr fun j =>
    ((tendsto_atTop.1 haLim) j).mono fun k hk => hk.trans (Nat.sub_le _ _)
  have hRa : Tendsto (fun k => centralRadius c Γ (0 + a k) / δ) F (𝓝 0) := by
    simpa only [Nat.zero_add, zero_div, Function.comp_apply] using (hR.comp ha).div_const δ
  have hinput : ∀ᶠ k in F, EnergyInterval c Γ (z k) (n k) 0 (a k) (b k) δ ∧
      PuzzlePieceDefined c Γ (0 + a k) 0 ∧
      (∀ j ∈ Finset.Ico 1 (n k), lagHeight c Γ (z k) (n k) 0 j ≤ ENNReal.ofReal M) ∧
      0 < e k ∧ e k ≤ C ∧
      (∀ i ∈ Finset.Icc (a k) (b k), 2 * K * e k ≤ W k i ∧ W k i ≤ 4 * K * e k) ∧
      E / 2 ≤ intervalEnergy c Γ (z k) (n k) 0 (a k) (b k) := by
    filter_upwards [hseg, hab, hheight,
      henergy.eventually (lt_mem_nhds (show E / 2 < E by linarith))] with k hk haₖ hh he
    exact ⟨⟨hΓ, awayAdmissible hk.1, haₖ.1, haₖ.2.1, haₖ.2.2.1.le, hδ,
      fun i _ => awayMark hk.1 i⟩, hpiece _, fun j hj => hh j (Finset.mem_Ico.mp hj).2.le,
      hk.2.1, hk.2.2, hband k haₖ.2.2.2.2, he.le⟩
  obtain ⟨h, I, D, hbranch, hratio, hinverse, hforward⟩ :=
    hshift F hF c Γ z n (fun _ => 0) a b e (fun _ => δ) hinput
      (hheight.mono fun k hk => hk 0 (Nat.zero_le _)) hRa
  have hDbound : ∀ᶠ k in F, 0 < D k ∧ D k ≤ b k ∧ 0 < I k ∧ I k ≤ n k ∧ b k < n k := by
    filter_upwards [hbranch, hab] with k hb haₖ
    obtain ⟨_, _, _, hI, hID, _, _, hD, _, _⟩ := hb
    have hI' := Finset.mem_Icc.mp hI
    have hID' := (Finset.mem_Icc.mp hID).2
    exact ⟨hD, by omega, haₖ.1.trans hI'.1, hI'.2.trans haₖ.2.2.1.le, haₖ.2.2.1⟩
  refine ⟨D, fun k => h k (D k), ?_, ?_, ?_, ?_⟩
  · filter_upwards [hseg, hbranch, hDbound] with k hk hb hd
    refine ⟨hd.1, hd.2.1.trans hd.2.2.2.2.le, ?_⟩
    have hre : 0 < r * e k := mul_pos hr hk.2.1
    have hsub : disk 0 (r * e k) ⊆ disk 0 ((2 * r) * e k) :=
      Metric.ball_subset_ball (by rw [mul_assoc]; linarith)
    obtain ⟨_, hzero, ⟨⟨_, hdiff⟩, hinj⟩, hmaps, heq⟩ := hb.2.1 _ hd.2.1
    exact ⟨hre, hzero, ⟨⟨Metric.isOpen_ball, fun v hv => hdiff v (hsub hv)⟩,
      hinj.mono hsub⟩, hmaps.mono_left hsub, heq.mono hsub⟩
  · apply squeeze_zero' (Eventually.of_forall fun k => by positivity) _ hratio
    filter_upwards [hDbound] with k hd
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hd.2.2.1)
      (by exact_mod_cast hd.2.2.2.1)
  · simpa only [Specs.YeChenExp.Base.disk, Specs.YeChenExp.CWidthDef.affineForwardIterate,
      Specs.YeChenExp.CWidthDef.additiveTerminal, Specs.YeChenExp.CWidthDef.additiveTerminalInv,
      Specs.YeChenExp.CPuzzleDef.lagPoint, Nat.sub_zero, Function.comp_apply, Bool.false_eq_true, ite_false] using
      (hforward.mono Metric.ball_subset_closedBall).tendstoLocallyUniformlyOn
  · simpa only [Specs.YeChenExp.Base.disk, Specs.YeChenExp.CWidthDef.affineInverseBranch,
      Specs.YeChenExp.CWidthDef.additiveTerminalInv, Specs.YeChenExp.CPuzzleDef.lagPoint,
      Nat.sub_zero, Function.comp_apply, Bool.false_eq_true, ite_false] using
      (hinverse.mono Metric.ball_subset_closedBall).tendstoLocallyUniformlyOn

theorem awayWidthCrossing : awayWidthCrossing_type :=
  awayWidthCrossingAlong atTop

theorem awayWidthReturn : awayWidthReturn_type := by
  intro c Γ δ C hΓ hOrbit hJ hδ hC
  obtain ⟨r, hr, h⟩ := awayWidthReturnAlong c Γ δ C hΓ hOrbit hJ hδ hC
  exact ⟨r, hr, h atTop le_rfl⟩

end YeChenExp
