import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.Bands
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiSecondContacts
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiFirstCount
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiShiftWidth
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiBandRange
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiSecondContacts
noncomputable section
open Set Filter
open scoped Topology

namespace YeChenII

open DiskSpec CoverdefsSpec RatdefsSpec HistorySpec HiBandSpec BandsSpec
open HiFirstCountSpec HiSecondContactsSpec HiShiftSpec HiShiftWidthSpec HiEnergySpec

local notation "historyWidth" => HistorySpec.historyWidth
local notation "historyDistance" => HistorySpec.historyDistance
local notation "sphericalDist" => DiskSpec.sphericalDist

open private radius_positive thick_hyperbolic thick_compl_nonempty from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRatios
open private bandFirstCrossing shiftedTerminalCap from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiShiftWidth
open private history_width_antitone from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiShift
open private sphericalDist_le_half_pi sphericalDist_nonneg sphericalDist_comm sphericalDist_triangle
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private boundary_le_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness

private theorem bandRadiusBound {𝒰 : Set (Set S)} (h𝒰 : IsUniformlyThick 𝒰)
    {L : ℝ} (hL : 0 < L)
    (hgeom : ∀ U ∈ 𝒰, ∀ x ∈ U, L * coveringRadius U x ≤ boundaryDistance U x)
    {U : Set S} (hU : U ∈ 𝒰) {x : S} (hx : x ∈ U) :
    coveringRadius U x ≤ (Real.pi / 2) / L := by
  obtain ⟨z, hz⟩ := thick_compl_nonempty h𝒰 hU
  exact (le_div_iff₀ hL).mpr (by
    rw [mul_comm]
    exact (hgeom U hU x hx).trans
      ((boundary_le_dist (x := x) hz).trans (sphericalDist_le_half_pi _ _)))

private theorem bandCard {P n : ℕ} {c γ : ℝ} (hγ : 0 < γ)
    (hsmall : γ < c / ((n : ℝ) + 1)) (hP : c / γ - 1 ≤ (P : ℝ)) : n ≤ P := by
  have hn := (lt_div_iff₀ hγ).mpr (by
    linarith [(lt_div_iff₀ (show 0 < (n : ℝ) + 1 by positivity)).mp hsmall] :
      ((n : ℝ) + 1) * γ < c)
  exact_mod_cast (show (n : ℝ) ≤ (P : ℝ) by linarith)

private theorem pairedRadius {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    (h : BackwardHistory f U N) {i j : Fin (N + 1)} (hij : i ≤ j) :
    historyRadius h j ≤ coveringRadius (U i.val) (h.mark j) :=
  coveringRadius_mono (M := .sphere)
    (thick_hyperbolic h.system.2.2 (mem_range_self j.val))
    (thick_hyperbolic h.system.2.2 (mem_range_self i.val)) (h.system.1 hij) _

set_option maxHeartbeats 2000000 in
theorem historyBandMultiplicity_conditional
    (secondContacts : historyBandSecondContacts_type) : historyBandMultiplicity_type := by
  classical
  intro d f 𝒰 hd h𝒰 η ε hη hε
  obtain ⟨β₁, _, _, _, _, _, L, hβ₁, _, _, _, _, _, hL, local₁⟩ :=
    historyLocalEstimates f 𝒰 h𝒰 η ε hη hε
  obtain ⟨β₂, κ, _, c, C, M, _, hβ₂, hκ, _, _, _, hM, _, local₂⟩ :=
    historyLocalEstimates f 𝒰 h𝒰 (η / 2) ε (by positivity) hε
  obtain ⟨δRet, hδRet, _, _, shiftClear⟩ := shiftedHistory_clearance f h𝒰 η ε hη hε
  obtain ⟨ξ₁, hξ₁, firstCount⟩ := historyBandFirstCount f 𝒰 h𝒰 η ε hη hε
  obtain ⟨ξ₂, hξ₂, secondCount⟩ := secondContacts f 𝒰 hd h𝒰
  let ξ₀ := min ξ₁ (min ξ₂ (κ / 4))
  refine ⟨ξ₀, lt_min hξ₁ (lt_min hξ₂ (div_pos hκ.1 (by norm_num))), ?_⟩
  intro ξ hξ
  have hξ1 : ξ ≤ ξ₁ := hξ.2.trans (min_le_left _ _)
  have hξ2 : ξ ≤ ξ₂ := hξ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hξκ : 2 * ξ < κ := by
    have hh : ξ ≤ κ / 4 := hξ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith only [hh, hκ.1]
  obtain ⟨βF, σF, c₀, hβF, hσF, hc₀, firstLoss⟩ :=
    historyBandFirstLoss f 𝒰 h𝒰 η ε ξ hη hε hξ.1
  -- Use a new disk factor at the shifted crossing, with the distortion margin.
  let σ := min ξ κ / (2 * M)
  have hσpos : 0 < σ := div_pos (lt_min hξ.1 hκ.1) (by positivity)
  have hσκ : σ ≤ κ := by
    exact (div_le_self (lt_min hξ.1 hκ.1).le (by linarith only [hM])).trans (min_le_right _ _)
  have hMσ : M * σ ≤ min ξ κ := by
    calc
      M * σ = min ξ κ / 2 := by dsimp [σ]; field_simp
      _ ≤ _ := div_le_self (lt_min hξ.1 hκ.1).le (by norm_num)
  have hσ : σ ∈ Ioo (0 : ℝ) 1 := ⟨hσpos, hσκ.trans_lt hκ.2⟩
  let bF := βF * σF / 8
  let bS := β₂ * σ / 8
  have hbF : 0 < bF := div_pos (mul_pos hβF.1 hσF.1) (by norm_num)
  have hbS : 0 < bS := div_pos (mul_pos hβ₂.1 hσpos) (by norm_num)
  let C₀ := 2 / κ
  have hC₀ : 1 ≤ C₀ := (le_div_iff₀ hκ.1).mpr (by linarith only [hκ.2])
  -- The terminal cap must be smaller than both crossing scales.
  let A := 3 + 2 * C₀ / min bF bS
  have hA : 2 < A := by dsimp [A]; linarith only [div_pos (show 0 < 2 * C₀ by positivity) (lt_min hbF hbS)]
  have hApos : 0 < A := by linarith only [hA]
  have hAmin : C₀ / A < min bF bS / 2 := by
    apply (div_lt_iff₀ hApos).mpr
    dsimp [A]
    have hp := lt_min hbF hbS
    field_simp [hp.ne']
    linarith only [hp]
  have hAF : 1 / A < bF := calc
    _ ≤ C₀ / A := div_le_div_of_nonneg_right hC₀ hApos.le
    _ < min bF bS / 2 := hAmin
    _ ≤ bF := (div_le_self (lt_min hbF hbS).le (by norm_num)).trans (min_le_left _ _)
  have hAS : C₀ / A < bS / 2 :=
    hAmin.trans_le (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  let cStar := β₁ ^ 2 / A
  have hcStar : cStar ∈ Ioc (0 : ℝ) 1 := ⟨div_pos (pow_pos hβ₁.1 _) hApos, (div_le_iff₀ hApos).mpr (by
    nlinarith only [hA, hβ₁.2, mul_nonneg hβ₁.1.le (sub_nonneg.mpr hβ₁.2.le)])⟩
  obtain ⟨δF, _, αF, _, KF, hKF, K₀, hK₀, c₁, hc₁, first⟩ :=
    firstCount ξ ⟨hξ.1, hξ1⟩ c₀ hc₀
  obtain ⟨KS, C₄, αS, T, hKS, hC₄, _, hT, second⟩ :=
    secondCount η ε ξ κ M β₂ σ cStar hη hε ⟨hξ.1, hξ2⟩ hκ hξκ hM hβ₂ hσ hσκ hMσ hcStar
  have hTpos : 0 < T := by linarith only [hT]
  let C₃ := 2 + 2 * C₄ * T
  have hC₃ : 1 ≤ C₃ := by dsimp [C₃]; nlinarith only [mul_nonneg hC₄.le hTpos.le]
  have hC₃' : 2 * C₄ * T < C₃ := by dsimp [C₃]; linarith only
  let B₀ := L * (K₀ / bF + 1)
  let B := K₀ + C₃ * B₀
  have hB : 0 < B := by dsimp [B, B₀]; positivity
  obtain ⟨c₂, hc₂, second⟩ := second T le_rfl
  obtain ⟨δS, hδS, second⟩ := second B hB
  let H := max 2 (2 * KS * M)
  let K := max 1 (max KF (max KS (max (KF * (2 * T) / bF) (KS * H * T / cStar))))
  have hK : 1 ≤ K := le_max_left _ _
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hKf : KF ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKs : KS ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hKf' : KF * (2 * T) / bF ≤ K :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hKs' : KS * H * T / cStar ≤ K :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  obtain ⟨Lr, _, hLr, _, geom⟩ := h𝒰.2
  let R := (Real.pi / 2) / Lr
  refine ⟨A, K, R, hA, hK, by dsimp [R]; positivity, ?_⟩
  intro F bands hlevels hseq n
  obtain ⟨_, _, hbands, hsmallE, hsmallG⟩ := hseq
  have heventE := hsmallE.eventually
    (Iio_mem_nhds (lt_min hδS (div_pos hδRet hB)))
  have heventG := hsmallG.eventually (Iio_mem_nhds
    (lt_min zero_lt_one (lt_min (div_pos hc₁ (by positivity : 0 < (n : ℝ) + 1))
      (div_pos hc₂ (by positivity : 0 < (n : ℝ) + 1)))))
  filter_upwards [heventE, heventG] with i hiE hiG
  let b := bands i
  let h := b.history
  let U := b.levels
  let a := b.a
  let l := b.l
  let E := historyWidth h a
  let γ := historyBandGreenHeight h b.cutoffs a l
  have hhU : range U ⊆ 𝒰 := hlevels i
  obtain ⟨hclear, hband, ha, hstatus⟩ := hbands i
  obtain ⟨hw, _, hstep, _, _, _, _, hreturn⟩ :=
    local₁ h hhU b.cutoffs b.units hclear
  have hρ (j : Fin (b.N + 1)) : 0 < historyRadius h j :=
    radius_positive (thick_hyperbolic h𝒰 (hhU (mem_range_self j.val))) (h.mem_level j)
  have hℓ (j : Fin (b.N + 1)) : 0 < historyInverseScale h j := div_pos (hρ j) (hw j)
  have hE : 0 < E := hw a
  have hES : E < δS * historyRadius h 0 :=
    (div_lt_iff₀ (hρ 0)).mp ((show E / historyRadius h 0 < _ from hiE).trans_le (min_le_left _ _))
  have hER : E < (δRet / B) * historyRadius h 0 :=
    (div_lt_iff₀ (hρ 0)).mp ((show E / historyRadius h 0 < _ from hiE).trans_le (min_le_right _ _))
  have hγ1 : γ < 1 := (show γ < _ from hiG).trans_le (min_le_left _ _)
  have hγF : γ < c₁ / ((n : ℝ) + 1) :=
    (show γ < _ from hiG).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hγS : γ < c₂ / ((n : ℝ) + 1) :=
    (show γ < _ from hiG).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨a', l', _, huniq, _, _, _, hlow, hupp⟩ :=
    historyBandRange h hβ₁ hw hstep hA hband.2.1 hband.2.2.1 hband.2.2.2.1
  obtain ⟨ha', hl'⟩ := huniq a l hband
  subst a'
  subst l'
  have hwRange (j : Fin (b.N + 1)) (haj : a ≤ j) (hjl : j ≤ l) :
      cStar * E ≤ historyWidth h j ∧ historyWidth h j ≤ E :=
    ⟨hlow.trans (history_width_antitone h hjl), history_width_antitone h haj⟩
  obtain ⟨m, r, I₀, hm, hml, hmW, hr, hrπ, hregular, hI₀, hmap, hDa,
    _, _, _, _, _, pole, hpole, hpoleU, _, hsum, hγ⟩ :=
    firstLoss A hA hAF h hhU b.cutoffs b.units hclear b.initialScale b.gridIndex a l hband ha hstatus
  have ham : a < m := hm.1.1
  have hrpos : 0 < r := (mul_pos (half_pos hσF.1) hE).trans hr.1
  have hrmono : sphericalDisk (h.mark 0) r ⊆ sphericalDisk (h.mark 0) (σF * E) :=
    fun _ hz => lt_trans hz hr.2
  let D := firstCountData h a m r δF
  have hDa' : D.D a.val ⊆ sphericalDisk (h.mark a) (ξ * historyRadius h a) := by
    change HiPullLossSpec.historyBallPullback f (h.mark 0) r a.val
      (h.mark (Fin.ofNat (b.N + 1) a.val)) ⊆ _
    change HiPullLossSpec.historyBallPullback f (h.mark 0) r a.val (h.mark a) =
      Set.image I₀ (sphericalDisk (h.mark 0) r) at hDa
    rw [show Fin.ofNat (b.N + 1) a.val = a by
      apply Fin.ext; exact Nat.mod_eq_of_lt a.isLt, hDa]
    exact image_subset_iff.mpr (hmap.mono_left hrmono)
  have hsum' : c₀ ≤ ∑ j ∈ Finset.Ioc a m, GreenSpec.sphereGreen (D.D j.val) (h.mark j) pole.val ^ 2 := by
    convert hsum using 1
    apply Finset.sum_congr rfl
    intro j _
    have hj : Fin.ofNat (b.N + 1) j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
    change GreenSpec.sphereGreen
      (HiPullLossSpec.historyBallPullback f (h.mark 0) r j.val
        (h.mark (Fin.ofNat (b.N + 1) j.val))) (h.mark j) pole.val ^ 2 = _
    rw [hj]
  let eligible := historyWideShifts h a m T
  by_cases hwide : ∃ q ∈ eligible, historyDistance h q ≤ K₀ * E
  · let cost := fun j => historyDistance h j + C₃ * historyInverseScale h j * E
    obtain ⟨q₀, hq₀, hd₀⟩ := hwide
    obtain ⟨q, hq, hmin⟩ := exists_min_image eligible cost (toFinite eligible) ⟨q₀, hq₀⟩
    have scaleBound (j : Fin (b.N + 1)) (hj : j ∈ eligible) :
        bF * E ≤ historyWidth h j := by
      obtain ⟨_, hja, _⟩ := hj
      exact hmW.trans (history_width_antitone h (show j ≤ m by change j.val ≤ m.val; omega))
    have hℓ₀ : historyInverseScale h q₀ ≤ B₀ := by
      apply (div_le_iff₀ (hw q₀)).mpr
      have hKey : K₀ * E ≤ K₀ / bF * historyWidth h q₀ := calc
        _ = K₀ / bF * (bF * E) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (scaleBound q₀ hq₀) (by positivity)
      calc
        _ ≤ L * (historyDistance h q₀ + historyWidth h q₀) := hreturn q₀
        _ ≤ L * (K₀ / bF * historyWidth h q₀ + historyWidth h q₀) :=
          mul_le_mul_of_nonneg_left (add_le_add_left (hd₀.trans hKey) _) hL.le
        _ = _ := by dsimp [B₀]; ring
    let ℓ := historyInverseScale h q
    have hℓpos := hℓ q
    have hcost : cost q ≤ B * E := calc
      _ ≤ cost q₀ := hmin q₀ hq₀
      _ ≤ K₀ * E + C₃ * B₀ * E := add_le_add hd₀
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hℓ₀ (by positivity)) hE.le)
      _ = _ := by dsimp [B]; ring
    have hd : historyDistance h q ≤ B * E :=
      (le_add_of_nonneg_right (show 0 ≤ C₃ * ℓ * E by positivity)).trans hcost
    have hℓB : ℓ ≤ B := by
      apply (mul_le_mul_iff_left₀ hE).mp
      calc
        ℓ * E ≤ C₃ * ℓ * E :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hℓpos.le hC₃) hE.le
        _ ≤ cost q := le_add_of_nonneg_left (sphericalDist_nonneg _ _)
        _ ≤ _ := hcost
    have hdRet : historyDistance h q < δRet * historyRadius h 0 := calc
      _ ≤ B * E := hd
      _ < B * (δRet / B * historyRadius h 0) := mul_lt_mul_of_pos_left hER hB
      _ = _ := by field_simp
    have hqElig := hq
    obtain ⟨hqpos, hqam, hwideQ⟩ := hq
    have hmval : m.val < l.val := hml
    have hqN := Nat.le_of_lt_succ q.isLt
    let aq : Fin (b.N - q.val + 1) := ⟨a.val, by omega⟩
    let lq : Fin (b.N - q.val + 1) := ⟨l.val - q.val, by
      have := l.isLt
      omega⟩
    have hlq : lq.val + q.val = l.val := by dsimp [lq]; omega
    have halq : aq ≤ lq := by change a.val ≤ l.val - q.val; omega
    obtain ⟨g, hg⟩ := shiftedHistory_exists h q.val hqN
    obtain ⟨hgClear, _, _⟩ :=
      shiftClear h b.cutoffs b.units hhU hclear q.val hqN g hg hdRet
    obtain ⟨hW, _, hwStep, Ig, hsegments, _, _, _⟩ :=
      local₂ g hhU b.cutoffs b.units hgClear
    let W := historyWidth g
    have hWa : 2 * T * ℓ * E < W aq := by
      change _ < historyWidth g aq
      rw [(shiftedHistoryWidth_eq h q.val hqN g hg (hw q).ne' aq).2]
      calc
        _ = ℓ * (2 * T * E) := by ring
        _ < _ := mul_lt_mul_of_pos_left hwideQ hℓpos
    have hRed : HasHistoryClearance h (η / 2) ε b.cutoffs b.units := by
      refine ⟨by positivity, hε, fun j hj cr => ⟨fun he => ?_, (hclear.2.2 j hj cr).2⟩⟩
      exact (mul_le_mul_of_nonneg_right (half_le_self hη.le) (hρ 0).le).trans
        ((hclear.2.2 j hj cr).1 he)
    obtain ⟨_, _, _, _, hredSegments, _, _, _⟩ := local₂ h hhU b.cutoffs b.units hRed
    have hballQ := (hredSegments q q le_rfl).2.2.1
    have hinv := (hsegments lq 0 (Fin.zero_le _)).2.2.2.2.2.2.1
    have hcap := shiftedTerminalCap h q l g hg lq hlq hκ.1 (hW lq) (hρ q) (hw q) hballQ hinv
    have hMin : min (W lq) (historyRadius h q) ≤ C₀ * ℓ * historyWidth h l := by
      apply (mul_le_mul_iff_right₀ (half_pos hκ.1)).mp
      calc
        _ = κ / 2 * min (W lq) (historyRadius h q) := by ring
        _ ≤ _ := hcap
        _ = _ := by dsimp [C₀, ℓ]; field_simp [hκ.1.ne']
    have hCapE : C₀ * ℓ * historyWidth h l ≤ C₀ / A * (ℓ * E) := calc
      _ ≤ C₀ * ℓ * (E / A) := mul_le_mul_of_nonneg_left hupp (by positivity)
      _ = _ := by ring
    -- The cap cannot be attained by the original radius at the shift.
    have hCapF : C₀ * ℓ * historyWidth h l < historyRadius h q := calc
      _ ≤ C₀ / A * (ℓ * E) := hCapE
      _ < bF * (ℓ * E) := mul_lt_mul_of_pos_right (hAmin.trans_le
        ((div_le_self (lt_min hbF hbS).le (by norm_num)).trans (min_le_left _ _))) (by positivity)
      _ = ℓ * (bF * E) := by ring
      _ ≤ ℓ * historyWidth h q := mul_le_mul_of_nonneg_left (scaleBound q hqElig) hℓpos.le
      _ = _ := div_mul_cancel₀ _ (hw q).ne'
    have hWend : W lq < bS / 2 * (ℓ * E) :=
      ((min_le_iff.mp hMin).resolve_right hCapF.not_ge).trans_lt
        (hCapE.trans_lt (mul_lt_mul_of_pos_right hAS (by positivity)))
    have hbST : bS / 2 ≤ T := by
      have hb := mul_le_mul hβ₂.2.le hσ.2.le hσpos.le (by norm_num : (0 : ℝ) ≤ 1)
      dsimp [bS]
      linarith only [hb, hT]
    have hEnd₁ : W lq ≤ T * ℓ * E := calc
      _ ≤ bS / 2 * (ℓ * E) := hWend.le
      _ ≤ T * (ℓ * E) := mul_le_mul_of_nonneg_right hbST (by positivity)
      _ = _ := by ring
    obtain ⟨s, hs, has, hsl, hsLower⟩ := bandFirstCrossing hβ₂.1 hW
      (fun j => (hwStep j).1) halq (show T * ℓ * E < W aq by
        linarith only [hWa, show 0 < T * ℓ * E by positivity]) hEnd₁
    have hsLo : β₂ * T * ℓ * E ≤ W s := by
      simpa only [mul_assoc] using hsLower
    have hEnd₂ : W lq ≤ σ * W s / 8 := calc
      _ ≤ bS / 2 * (ℓ * E) := hWend.le
      _ ≤ (bS * T) * (ℓ * E) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith only [mul_nonneg hbS.le (show 0 ≤ T - 1 / 2 by linarith only [hT])]
      _ = σ * (β₂ * T * ℓ * E) / 8 := by dsimp [bS]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsLo hσpos.le) (by norm_num)
    have hStart₂ : σ * W s / 8 < W s := by
      linarith only [mul_lt_mul_of_pos_right hσ.2 (hW s), hW s]
    obtain ⟨t, ht, hst, htl, htLower⟩ := bandFirstCrossing hβ₂.1 hW
      (fun j => (hwStep j).1) hsl hStart₂ hEnd₂
    have htLo : bS * W s ≤ W t := by
      calc
        bS * W s = β₂ * (σ * W s / 8) := by dsimp [bS]; ring
        _ ≤ W t := htLower
    have has' : a.val < s.val := has
    have htl' : t.val + q.val ≤ l.val := by
      have ht' : t.val ≤ lq.val := htl
      omega
    obtain ⟨rS, _, _, _, _, hγSpos, hcard, contacts⟩ := second h hhU b.cutoffs b.units
      hclear a l q ha hqpos hstatus hγ1.le hE hES (hw q) hℓpos hℓB hd hwRange
      g hg hgClear ⟨c, C, Ig, hsegments⟩ (history_width_antitone g)
      s t has' hst htl' hsLo hs.1.2 htLo ht.1.2
    let data := secondContactData g a q s t rS
    let G := data.contactGaps αS q.val
    let ρ := historyRadius g s
    have hρS : 0 < ρ := (hsegments s s le_rfl).1
    have marked : ∀ k : ↥G, ∃ p : Fin (b.N + 1),
        p.val = s.val + (q.val - k.val.toNat) ∧ a < p ∧ p ≤ l ∧
        sphericalDist (h.mark p) (g.mark s) ≤ 2 * ξ * ρ ∧
        ρ / K ≤ historyRadius h p ∧ historyRadius h p ≤ K * ρ := by
      intro k
      have hmem := Finset.mem_filter.mp k.property
      have hk := Finset.mem_Ioo.mp hmem.1
      obtain ⟨i, hi, j, hj, he, hcontact⟩ := hmem.2
      have hk₀ : 0 < k.val := hk.1
      have hk₁ : k.val < (q.val : ℤ) := hk.2
      obtain ⟨hu₀, huq, hpU, hnear, hRS, hSR, hdist, hJ, _, hder⟩ :=
        contacts i hi j hj (he ▸ hk₀) (he ▸ hk₁) hcontact
      let u := q.val - k.val.toNat
      let p : Fin (b.N + 1) := ⟨s.val + u, by have := l.isLt; dsimp [u]; omega⟩
      let v : Fin (b.N + 1) := ⟨u, by have := q.isLt; dsimp [u]; omega⟩
      let p₀ : Fin (b.N + 1) := ⟨s.val + (q.val - (j - i).toNat), by
        have := s.isLt
        have := q.isLt
        omega⟩
      let v₀ : Fin (b.N + 1) := ⟨q.val - (j - i).toNat, by have := q.isLt; omega⟩
      have ep : p₀ = p := Fin.ext (by dsimp [p₀, p, u]; rw [he])
      have ev : v₀ = v := Fin.ext (by dsimp [v₀, v, u]; rw [he])
      rw [he] at hu₀ huq
      change 0 < u at hu₀
      change u < q.val at huq
      change h.mark p₀ ∈ U s.val at hpU
      change sphericalDist (g.mark s) (h.mark p₀) ≤ 2 * ξ * ρ at hnear
      change coveringRadius (U s.val) (h.mark p₀) ≤ KS * ρ at hRS
      change ρ ≤ KS * coveringRadius (U s.val) (h.mark p₀) at hSR
      change sphericalDist (h.mark v₀) (h.mark q) ≤ C₄ * T * ℓ * E at hdist
      change sphereSphericalDeriv (RatdefsSpec.ratIterate f s.val) (h.mark p₀) ≤ M * (W s / ρ) at hJ
      change historyInverseScale h v₀ * historyWidth h p₀ / historyRadius h p₀ =
        sphereSphericalDeriv (RatdefsSpec.ratIterate f s.val) (h.mark p₀) at hder
      rw [ep] at hpU hnear hRS hSR hJ hder
      rw [ev] at hdist hder
      let Rp := coveringRadius (U s.val) (h.mark p)
      have hpR : 0 < Rp :=
        radius_positive (thick_hyperbolic h𝒰 (hhU (mem_range_self s.val))) hpU
      let J := sphereSphericalDeriv (RatdefsSpec.ratIterate f s.val) (h.mark p)
      change historyInverseScale h v * historyWidth h p / historyRadius h p = J at hder
      have hap : a < p := by change a.val < s.val + u; omega
      have hpl : p ≤ l := by change s.val + u ≤ l.val; have hh : s.val < t.val := hst; omega
      let av : Fin (b.N - u + 1) := ⟨a.val, by dsimp [u]; omega⟩
      let sv : Fin (b.N - u + 1) := ⟨s.val, by
        have hh : s.val < t.val := hst
        have := l.isLt
        omega⟩
      have huN : u ≤ b.N := by have := q.isLt; omega
      let Λ := shiftedHistoryWidth h u huN
      have hΛ : Λ sv = Rp / historyRadius h p * historyWidth h p := rfl
      -- Only shifts that fail the width test can compete with q.
      have hΛB : Λ sv ≤ H * T * E := by
        by_cases htest : Λ av ≤ 2 * T * E
        · exact ((shiftedHistoryWidth_antitone h u huN (show av ≤ sv from has'.le)).trans htest).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
              (by positivity)) hE.le)
        · have hv : v ∈ eligible := ⟨hu₀, ⟨show a.val + u ≤ m.val by omega, lt_of_not_ge htest⟩⟩
          have hdist' : historyDistance h v ≤ historyDistance h q + C₄ * T * ℓ * E := by
            have hb := (sphericalDist_triangle (h.mark v) (h.mark q) (h.mark 0)).trans
              (add_le_add_left hdist (historyDistance h q))
            exact hb.trans_eq (add_comm _ _)
          have hmin' : historyDistance h q + C₃ * ℓ * E ≤
              historyDistance h v + C₃ * historyInverseScale h v * E := hmin v hv
          have hℓlo : ℓ / 2 ≤ historyInverseScale h v := by
            by_contra! hb
            have hdiff := mul_lt_mul_of_pos_right hC₃'
              (show 0 < ℓ * E / 2 by positivity)
            have hh := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hb
              (show 0 < C₃ by linarith only [hC₃])) hE
            linarith only [hdist', hmin', hdiff, hh]
          have hprod : historyInverseScale h v * Λ sv = Rp * J := by
            rw [hΛ, ← hder]
            ring
          have hprodB : Rp * J ≤ (KS * M) * (T * ℓ * E) := calc
            _ ≤ Rp * (M * (W s / ρ)) := mul_le_mul_of_nonneg_left hJ
              hpR.le
            _ ≤ (KS * ρ) * (M * (W s / ρ)) :=
              mul_le_mul_of_nonneg_right hRS (mul_nonneg (zero_le_one.trans hM)
                (div_nonneg (hW s).le hρS.le))
            _ = KS * M * W s := by field_simp [hρS.ne']
            _ ≤ _ := mul_le_mul_of_nonneg_left hs.1.2 (by positivity)
          have hΛnonneg : 0 ≤ Λ sv := by
            rw [hΛ]
            exact mul_nonneg (div_nonneg hpR.le (hρ p).le) (hw p).le
          apply (mul_le_mul_iff_right₀ (half_pos hℓpos)).mp
          calc
            ℓ / 2 * Λ sv ≤ historyInverseScale h v * Λ sv :=
              mul_le_mul_of_nonneg_right hℓlo hΛnonneg
            _ = Rp * J := hprod
            _ ≤ KS * M * (T * ℓ * E) := hprodB
            _ = ℓ / 2 * ((2 * KS * M) * T * E) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
                hTpos.le) hE.le) (half_pos hℓpos).le
      have hwρ : cStar * E * Rp ≤ H * T * E * historyRadius h p := calc
        _ ≤ historyWidth h p * Rp :=
          mul_le_mul_of_nonneg_right (hwRange p hap.le hpl).1
            hpR.le
        _ = Λ sv * historyRadius h p := by rw [hΛ]; field_simp [(hρ p).ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right hΛB (hρ p).le
      have hsρ : ρ ≤ K * historyRadius h p := calc
        _ ≤ KS * Rp := hSR
        _ ≤ (KS * H * T / cStar) * historyRadius h p := by
          apply (mul_le_mul_iff_right₀ (mul_pos hcStar.1 hE)).mp
          calc
            _ = KS * (cStar * E * Rp) := by ring
            _ ≤ KS * (H * T * E * historyRadius h p) := mul_le_mul_of_nonneg_left hwρ hKS.le
            _ = _ := by field_simp [hcStar.1.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right hKs' (hρ p).le
      refine ⟨p, rfl, hap, hpl, by rwa [sphericalDist_comm],
        (div_le_iff₀ hKpos).mpr (by simpa only [mul_comm K] using hsρ), ?_⟩
      exact (pairedRadius h (i := ⟨s.val, by have := p.isLt; dsimp [p] at *; omega⟩)
        (show s.val ≤ p.val by dsimp [p]; omega)).trans
          (hRS.trans (mul_le_mul_of_nonneg_right hKs hρS.le))
    choose p hp hpA hpL hnear hlowR hhighR using marked
    have hinj : Function.Injective p := by
      intro k k' he
      apply Subtype.ext
      have hk := Finset.mem_Ioo.mp (Finset.mem_filter.mp k.property).1
      have hk' := Finset.mem_Ioo.mp (Finset.mem_filter.mp k'.property).1
      have h₁ := hp k
      have h₂ := hp k'
      rw [he] at h₁
      omega
    refine ⟨g.mark s, ρ, G.attach.image p, hρS,
      bandRadiusBound h𝒰 hLr (fun V hV x hx => (geom V hV).2 x hx |>.1)
        (hhU (mem_range_self s.val)) (g.mem_level s), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
      exact bandCard hγSpos hγS hcard
    · intro j hj
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
      exact ⟨hpA k, hpL k, hnear k, hlowR k, hhighR k⟩
  · have htest : ∀ Q : ℕ, 1 ≤ Q → (haQ : a.val + Q ≤ m.val) →
        historyDistance h ⟨Q, by have := m.isLt; omega⟩ ≤ K₀ * E →
        shiftedHistoryWidth h Q (by have := m.isLt; omega)
          ⟨a.val, by have := m.isLt; omega⟩ ≤ 2 * T * E := by
      intro Q hQ hQa hdQ
      by_contra! hf
      exact hwide ⟨⟨Q, by have := m.isLt; omega⟩, ⟨show 0 < Q by omega, hQa, hf⟩, hdQ⟩
    obtain ⟨hcard, hmarks⟩ := first h hhU b.cutoffs b.units hclear a m l ham hml.le
      r bF hrpos hrπ hbF (hrmono.trans hI₀.2.2.1) hregular hDa' hmW
      hγ hγ1.le pole hpole hpoleU hsum' T hT htest
    let G := D.contactGaps αF ((m.val : ℤ) - a.val)
    have hmarked : ∀ k : ↥G, ∃ j : Fin (b.N + 1),
        (j.val : ℤ) = (a.val : ℤ) + k.val ∧
        sphericalDist (h.mark j) (h.mark a) ≤ 2 * ξ * historyRadius h a ∧
        historyRadius h a / K ≤ historyRadius h j ∧ historyRadius h j ≤ K * historyRadius h a := by
      intro k
      obtain ⟨j, hj, hnear, hupper, hlower, _, hrRatio⟩ := hmarks k.val k.property
      have haj : a ≤ j := by
        change a.val ≤ j.val
        have hk := (Finset.mem_Ioo.mp (Finset.mem_filter.mp k.property).1).1
        change 0 < k.val at hk
        omega
      have Rj : 0 < coveringRadius (U a.val) (h.mark j) :=
        (hρ j).trans_le (pairedRadius h haj)
      have hu : historyRadius h j ≤ K * historyRadius h a := calc
        _ ≤ coveringRadius (U a.val) (h.mark j) := pairedRadius h haj
        _ ≤ KF * historyRadius h a := hupper
        _ ≤ _ := mul_le_mul_of_nonneg_right hKf (hρ a).le
      have hh := (le_div_iff₀ Rj).mp hrRatio
      have hprod : historyRadius h a ≤ K * historyRadius h j := calc
        _ ≤ KF * coveringRadius (U a.val) (h.mark j) := hlower
        _ = (KF * (2 * T) / bF) *
              ((bF / (2 * T)) * coveringRadius (U a.val) (h.mark j)) := by
                field_simp [hbF.ne', hTpos.ne']
        _ ≤ (KF * (2 * T) / bF) * historyRadius h j := mul_le_mul_of_nonneg_left hh (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right hKf' (hρ j).le
      exact ⟨j, hj, by rwa [sphericalDist_comm], (div_le_iff₀ hKpos).mpr (by simpa only [mul_comm K] using hprod), hu⟩
    choose j hj hnear hjlo hjhi using hmarked
    have hinj : Function.Injective j := by
      intro k k' he
      apply Subtype.ext
      have h₁ := hj k
      have h₂ := hj k'
      rw [he] at h₁
      omega
    refine ⟨h.mark a, historyRadius h a, G.attach.image j, hρ a,
      bandRadiusBound h𝒰 hLr (fun V hV x hx => (geom V hV).2 x hx |>.1)
        (hhU (mem_range_self a.val)) (h.mem_level a), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
      exact bandCard hγ hγF hcard
    · intro p hp
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp
      have hk := Finset.mem_Ioo.mp (Finset.mem_filter.mp k.property).1
      have he := hj k
      refine ⟨?_, ?_, hnear k, hjlo k, hjhi k⟩
      · change a.val < (j k).val
        omega
      · change (j k).val ≤ l.val
        have : m.val ≤ l.val := hml.le
        omega

end YeChenII

theorem _root_.«YeChenII».«historyBandMultiplicity» : _root_.«YeChenII».«BandsSpec».«historyBandMultiplicity_type» :=
  @_root_.«YeChenII».«historyBandMultiplicity_conditional» (@_root_.«YeChenII».«historyBandSecondContacts»)
