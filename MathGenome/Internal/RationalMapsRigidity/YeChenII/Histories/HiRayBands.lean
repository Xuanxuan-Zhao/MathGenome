import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiRayBands
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRayWidth
import Mathlib.Analysis.Complex.Liouville
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.RbBands
open Filter Set
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate finiteCoordinate)
open D12Complex.Mobius

noncomputable section

namespace YeChenII
namespace RayBands

open HiRescaledSpec HiRadialDataSpec HiRayHistoriesSpec HiRayWidthSpec HiBandSpec HistorySpec
open HiRayBandsSpec RbBandsSpec
open LimitSpec (FreeUltrafilter freeFilter chartInverse ScaleIsLittleO)

local notation "𝓕" => freeFilter

variable {d : ℕ} {f : RatdefsSpec.Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u}

open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
attribute [local instance] sphericalSpace

open private sphericalDisk_open from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private terminal_data from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRayWidth
open private radial_mem moving_prefix from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRayHistories

private theorem rayTime_nonneg (m : ℕ) : 0 ≤ rayTime m := by
  unfold rayTime
  have hh : ((2 : ℝ)⁻¹) ^ m ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  linarith

private theorem rayTime_lt_one (m : ℕ) : rayTime m < 1 := by
  unfold rayTime
  exact sub_lt_self _ (by positivity)

private theorem rayTime_mono : Monotone rayTime := by
  intro a b hab
  exact sub_le_sub_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hab) _

private theorem small_tails (data : RadialData h) (θ C c upper : ℝ)
    (hlim : Tendsto (tailScale data θ) atTop (𝓝 0))
    (hgood : ∀ b : ℕ, ∃ m ≥ b, goodTail data θ C c m) (hu : 0 < upper) (b : ℕ) :
    ∃ m : ℕ → ℕ, b ≤ m 0 ∧ StrictMono m ∧
      (∀ i, goodTail data θ C c (m i)) ∧ (∀ i, tailScale data θ (m i) < upper) ∧
      ∀ i j, i < j → 4 * tailScale data θ (m j) < tailScale data θ (m i) := by
  have pick (b' : ℕ) (v : ℝ) (hv : 0 < v) :
      ∃ k ≥ b', goodTail data θ C c k ∧ tailScale data θ k < v := by
    obtain ⟨l, hl⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hv))
    obtain ⟨k, hk, hg⟩ := hgood (max l b')
    exact ⟨k, (le_max_right ..).trans hk, hg, hl k ((le_max_left ..).trans hk)⟩
  obtain ⟨m₀, hm₀, hg₀, hu₀⟩ := pick b upper hu
  let step (k : {k : ℕ // goodTail data θ C c k}) :=
    (pick (k.val + 1) (tailScale data θ k.val / 4) (by
      have hp := k.property.1
      change 0 < tailScale data θ k.val at hp
      positivity)).choose
  have step_spec (k : {k : ℕ // goodTail data θ C c k}) :
      k.val + 1 ≤ step k ∧ goodTail data θ C c (step k) ∧
        tailScale data θ (step k) < tailScale data θ k.val / 4 :=
    Exists.choose_spec (pick (k.val + 1) (tailScale data θ k.val / 4) (by
      have hp := k.property.1
      change 0 < tailScale data θ k.val at hp
      positivity))
  let seq : ℕ → {k : ℕ // goodTail data θ C c k} :=
    Nat.rec ⟨m₀, hg₀⟩ (fun _ k => ⟨step k, (step_spec k).2.1⟩)
  let m : ℕ → ℕ := fun i => (seq i).val
  have hstep (i : ℕ) : 4 * tailScale data θ (m (i + 1)) < tailScale data θ (m i) := by
    have hh := (step_spec (seq i)).2.2
    change tailScale data θ (m (i + 1)) < tailScale data θ (m i) / 4 at hh
    linarith
  have hanti : Antitone (fun i => tailScale data θ (m i)) :=
    antitone_nat_of_succ_le fun i => by
      have hp : 0 < tailScale data θ (m (i + 1)) := (seq (i + 1)).property.1
      linarith [hstep i]
  refine ⟨m, hm₀, strictMono_nat_of_lt_succ (fun i => (step_spec (seq i)).1),
    fun i => (seq i).property, fun i => (hanti (Nat.zero_le i)).trans_lt hu₀, ?_⟩
  intro i j hij
  exact (mul_le_mul_of_nonneg_left (hanti (Nat.succ_le_of_lt hij)) (by norm_num)).trans_lt
    (hstep i)

private theorem dyadic_top {r s x : ℝ} (hs : 0 < s) (hx : 0 < x) (hr : x ≤ r / s) :
    ∃ k : ℕ, x ≤ historyBandScale r k / s ∧ historyBandScale r k / s < 2 * x := by
  have hxs := mul_pos hx hs
  obtain ⟨k, hlo, hhi⟩ := exists_nat_pow_near
    ((one_le_div hxs).mpr ((le_div_iff₀ hs).mp hr)) (show (1 : ℝ) < 2 by norm_num)
  have hk : 0 < (2 : ℝ) ^ k := by positivity
  refine ⟨k, ?_, ?_⟩
  · apply (le_div_iff₀ hs).mpr
    apply (le_div_iff₀ hk).mpr
    simpa [mul_comm, mul_left_comm, mul_assoc] using (le_div_iff₀ hxs).mp hlo
  · apply (div_lt_iff₀ hs).mpr
    apply (div_lt_iff₀ hk).mpr
    rw [pow_succ] at hhi
    simpa [mul_comm, mul_left_comm, mul_assoc] using (div_lt_iff₀ hxs).mp hhi

private theorem complete_band {N : ℕ} {U : ℕ → Set DiskSpec.S} (H : BackwardHistory f U N)
    {aFactor : ℝ} (hA : 2 < aFactor) {k : ℕ}
    (hR : 0 < historyRadius H 0)
    (hw : historyWidth H (Fin.last N) ≤ historyBandScale (historyRadius H 0) k / aFactor) :
    0 < N ∧ ∃ a l, IsCompleteHistoryBand H aFactor (historyRadius H 0) k a l := by
  let e := historyBandScale (historyRadius H 0) k
  have he : 0 < e := div_pos hR (by positivity)
  have heR : e ≤ historyWidth H 0 := by
    exact (div_le_self hR.le (one_le_pow₀ (by norm_num))).trans_eq (historyWidth_zero H).symm
  have hw' : historyWidth H (Fin.last N) < e :=
    hw.trans_lt (div_lt_self he (by linarith))
  let upper : Set (Fin (N + 1)) := {i | e ≤ historyWidth H i}
  obtain ⟨a, ha, hmax⟩ := Set.exists_max_image upper id (Set.toFinite _) ⟨0, heR⟩
  have hlast : a < Fin.last N := by
    refine lt_of_le_of_ne (Fin.le_last _) ?_
    intro h
    exact hw'.not_ge (h ▸ ha)
  let lower : Set (Fin (N + 1)) := {i | a < i ∧ historyWidth H i ≤ e / aFactor}
  obtain ⟨l, hl, hmin⟩ :=
    Set.exists_min_image lower id (Set.toFinite _) ⟨Fin.last N, hlast, hw⟩
  exact ⟨by have hh := Fin.mk_lt_mk.mp hlast; omega,
    a, l, hA, by linarith, le_rfl, hw, ⟨ha, hmax⟩, ⟨hl, hmin⟩⟩

private theorem choose_good_band {N B : ℕ} {U : ℕ → Set DiskSpec.S}
    (H : BackwardHistory f U N) {aFactor κ κ₀ ξ : ℝ}
    (hA : 2 < aFactor) (hR : 0 < historyRadius H 0)
    (hbound : (historyBandFailureIndices H aFactor (historyRadius H 0) κ κ₀ ξ).encard ≤
      (B : ℕ∞))
    (grid : Fin (B + 1) → ℕ) (hgrid : Function.Injective grid)
    (hw : ∀ i, historyWidth H (Fin.last N) ≤
      historyBandScale (historyRadius H 0) (grid i) / aFactor) :
    ∃ i : Fin (B + 1), ∃ a l,
      IsCompleteHistoryBand H aFactor (historyRadius H 0) (grid i) a l ∧
      HasHistoryBandRepetition H a l (historyBandScale (historyRadius H 0) (grid i)) κ κ₀ ξ := by
  classical
  by_contra! hno
  have hsub : range grid ⊆ historyBandFailureIndices H aFactor (historyRadius H 0) κ κ₀ ξ := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨_, a, l, hband⟩ := complete_band H hA hR (hw i)
    exact ⟨a, l, hband, hno i a l hband⟩
  have hc := (encard_le_encard hsub).trans hbound
  rw [hgrid.encard_range] at hc
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, ENat.natCast_le_natCast,
    Nat.not_succ_le_self] at hc


private theorem terminal_le_reference
    (hs : IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h) :
    ∀ᶠ n in 𝓕 u, terminalScale h n ≤ h.r n := by
  rcases hs with hp | hs
  · simp [terminalScale, hp.2.1]
  · cases he : h.terminal with
    | positiveScale => simp [terminalScale, he]
    | smallerScale co phase y s h₀ =>
      have hh := hs.2
      rw [he] at hh
      have hl := hh.2.2.1
      have hbound := hl.2.def (show (0 : ℝ) < 1 by norm_num)
      filter_upwards [hl.1, hbound] with n hr hn
      simpa [terminalScale, he, Real.norm_eq_abs, abs_of_pos hr] using
        (le_abs_self (s n)).trans (by simpa only [Real.norm_eq_abs, abs_of_pos hr, one_mul] using hn)

private theorem eventual_terminal_chart
    (hs : IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h) :
    ∀ᶠ n in 𝓕 u, ∃ co phase y, y ∈ (sphereCoordinate co).source ∧
      0 < terminalScale h n ∧ h.terminalChart n = DiskSpec.A co phase y (terminalScale h n) := by
  rcases hs with hp | hs
  · obtain ⟨l, b, ht⟩ := hp.1.2.2.2.2.2.1
    filter_upwards [ht] with n hn
    exact ⟨h.targetCoord, h.targetPhase, h.q, hn.2.2.1,
      by simpa [terminalScale, hp.2.1] using hn.2.2.2.1,
      by simp [RescaledHistory.terminalChart, RescaledHistory.referenceChart, terminalScale, hp.2.1]⟩
  · cases he : h.terminal with
    | positiveScale =>
      have hh := hs.2
      rw [he] at hh
      exact hh.elim
    | smallerScale co phase y s h₀ =>
      have hh := hs.2
      rw [he] at hh
      filter_upwards [hh.2.1] with n hn
      exact ⟨co, phase, y n, hn.1, by simpa [terminalScale, he] using hn.2.2,
        by simp [RescaledHistory.terminalChart, terminalScale, he]⟩

private def PhysicalRayReturn (h : RescaledHistory f u)
    (x κ₀ ξ : ℝ) (Z : ℕ → ℂ) (n : ℕ) : Prop :=
  let N := (h.levels.history n).length
  let s := terminalScale h n
  let Y := h.physicalPrefix 0 n (Z n)
  ∃ (k j : ℕ) (e₀ : ℝ) (I : DiskSpec.S → DiskSpec.S),
    0 < j ∧ j ≤ N - h.startTime ∧
    let e := historyBandScale e₀ k
    let D := DiskSpec.sphericalDisk Y (κ₀ * e)
    x ≤ e / s ∧ e / s < 2 * x ∧ DiskSpec.SphereUnivalentOn D I ∧
    I Y = RatdefsSpec.ratIterate f (N - j) (h.sourceChart n (Z n)) ∧
    EqOn (RatdefsSpec.ratIterate f j ∘ I) id D ∧
    ∀ y ∈ D, DiskSpec.sphericalDist (I y) y + DiskSpec.sphericalDist (RatdefsSpec.ratIterate f j y) y ≤ ξ * e

private theorem select_returns (bands : historyBands_type)
    (data : RadialData h) (α θ : ℝ)
    (hs : IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h)
    (hα : h.terminal = .positiveScale → α < h.α₀)
    (hbad : IsBadRadialDirection data α θ)
    (M : DiskSpec.S → DiskSpec.S → DiskSpec.S)
    (hM : ∀ c : HistoryCriticalPoint f,
      IsMobiusTransformation (M c.val) ∧ M c.val c.val = DiskSpec.sphereFinite 0)
    (hclear : HasMovingRadialClearance data θ M)
    (C c : ℝ) (hC : 0 < C)
    (hd : Tendsto (tailScale data θ) atTop (𝓝 0))
    (hgood : ∀ b : ℕ, ∃ m ≥ b, goodTail data θ C c m) :
    ∃ κ₀ K₀ : ℝ, 0 < κ₀ ∧ 8 * (C + 1) < κ₀ * K₀ ∧
      ∀ ξ : ℝ, 0 < ξ →
      ∀ b : ℕ, ∃ m ≥ b, goodTail data θ C c m ∧
      ∃ t ∈ Ioo (rayTime m) 1, ∃ Z : ℕ → ℂ,
        Tendsto Z (𝓕 u) (𝓝 (data.sourcePoint θ t)) ∧
        ∀ᶠ n in 𝓕 u, PhysicalRayReturn h (K₀ * tailScale data θ m) κ₀ ξ Z n := by
  classical
  obtain ⟨v, a, j₀, hv, hshift, η, ε, lower, upper, hη, hε, hlo, hu,
    tc, htc, hhist⟩ := rayClearHistories data α θ hs hα hbad M hM hclear
  have hshift' : (match h.terminal with
      | .positiveScale => True
      | .smallerScale .. => j₀ = fun _ => 0) := by
    cases he : h.terminal <;> simp_all
  obtain ⟨W, β, hW, hβ, tw, htw, hwidth⟩ := rayHistoryWidth data α θ hs hbad
  let family := range fun p : ℕ × ℕ =>
    LeveldefsSpec.levelDomain f (h.levels.history p.1).seed p.2
  obtain ⟨aFactor, κ, κ₀, hA, hκ, hκ₀, hexception⟩ :=
    bands f family (h.levels.history 0).admissible.1 h.levels.uniform_thickness η ε hη hε
  let K₀ := (8 * (C + 1) + 1) / κ₀
  have hK : 0 < K₀ := by dsimp [K₀]; positivity
  refine ⟨κ₀, K₀, hκ₀, ?_, ?_⟩
  · dsimp [K₀]
    calc
      8 * (C + 1) < 8 * (C + 1) + 1 := by linarith
      _ = κ₀ * ((8 * (C + 1) + 1) / κ₀) := by field_simp
  intro ξ hξ b
  obtain ⟨B, hbound, _⟩ := hexception ξ hξ
  obtain ⟨m, hmb, hmono, hm, hsmall, hsep⟩ :=
    small_tails data θ C c (lower / (2 * K₀)) hd hgood (by positivity) b
  let x := fun i => K₀ * tailScale data θ (m i)
  have hx (i : ℕ) : 0 < x i := mul_pos hK (hm i).1
  have hxupper (i : ℕ) : 2 * x i < lower := by
    have hh := (lt_div_iff₀ (show 0 < 2 * K₀ by positivity)).mp (hsmall i)
    simpa [x, mul_assoc, mul_comm, mul_left_comm] using hh
  have hxsep {i k : ℕ} (hik : i < k) : 4 * x k < x i := by
    simpa [x, mul_assoc, mul_comm, mul_left_comm] using
      (mul_lt_mul_of_pos_left (hsep i k hik) hK)
  have hxB (i : Fin (B + 1)) : x B ≤ x i.val := by
    rcases (Nat.le_of_lt_succ i.isLt).lt_or_eq with hi | hi
    · linarith [hxsep hi, hx B]
    · simp [hi]
  obtain ⟨_, _, _, _, _, hlim, _⟩ := hbad
  let width := fun t => CoverdefsSpec.planeCoveringRadius h.kernel (data.sourcePoint θ t) *
    ‖deriv h.F (data.sourcePoint θ t)‖
  have hApos : 0 < aFactor := by linarith
  let tol := x B / (2 * aFactor)
  have htpos : 0 < tol := div_pos (hx B) (by positivity)
  have hbound_t : ∃ᶠ t in 𝓝[<] (1 : ℝ), width t < tol / W := by
    have hh : (0 : EReal) < ((tol / W : ℝ) : EReal) := EReal.coe_pos.mpr (by positivity)
    have hlim' : liminf (fun t => (width t : EReal)) (𝓝[<] (1 : ℝ)) = 0 := hlim
    have hfreq := frequently_lt_of_liminf_lt
      (isCoboundedUnder_ge_of_le (𝓝[<] (1 : ℝ))
        (f := fun t => (width t : EReal)) (fun _ => le_top))
      (hlim'.symm ▸ hh)
    exact hfreq.mono fun t ht => EReal.coe_lt_coe_iff.mp ht
  have htc' : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo tc 1 := Ioo_mem_nhdsLT htc.2
  have htw' : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo tw 1 := Ioo_mem_nhdsLT htw.2
  have htm : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (rayTime (m B)) 1 :=
    Ioo_mem_nhdsLT (rayTime_lt_one (m B))
  obtain ⟨t, ht, htc', htw', htm⟩ := (hbound_t.and_eventually
    (htc'.and (htw'.and htm))).exists
  obtain ⟨Z, hZ, hH⟩ := hhist t htc'
  have hw := hwidth t htw' Z hZ j₀ hshift' tol htpos
  have htwice : W * width t + tol < x B / aFactor := by
    have hh := (lt_div_iff₀ hW).mp ht
    rw [mul_comm] at hh
    have he : 2 * tol = x B / aFactor := by dsimp [tol]; ring
    linarith
  have hret : ∀ᶠ n in 𝓕 u, ∃ i : Fin (B + 1),
      PhysicalRayReturn h (x i.val) κ₀ ξ Z n := by
    filter_upwards [hH, hw, (terminal_data hs).2.2, terminal_le_reference hs] with n hn hwidth_n hsn hrn
    obtain ⟨hstart, hJulia, H, hmarks, hrlo, hrhi, hcl⟩ := hn
    obtain ⟨co, phase, y, hspos, hchart⟩ := hsn
    have hradius : lower ≤ historyRadius H 0 / terminalScale h n := by
      apply (le_div_iff₀ hspos).mpr
      exact (mul_le_mul_of_nonneg_left hrn hlo.le).trans hrlo
    have hR : 0 < historyRadius H 0 :=
      (mul_pos hlo (hspos.trans_le hrn)).trans_le hrlo
    have hw0 := (hwidth_n.2 H hmarks).trans_lt htwice
    have hsubset : range (fun i => (h.levels.history n).level (j₀ n + i)) ⊆ family := by
      rintro _ ⟨i, rfl⟩
      exact ⟨(n, (h.levels.history n).base + (j₀ n + i)), rfl⟩
    have hb := hbound H hsubset (shiftHistoryCutoffs (j₀ n) (h.cutoffs n)) (h.units n)
      hcl (historyRadius H 0)
    have hex (i : Fin (B + 1)) := dyadic_top hspos (hx i.val)
      ((by linarith [hxupper i.val, hx i.val] : x i.val ≤ lower).trans hradius)
    choose grid hglo hghi using hex
    have hinj : Function.Injective grid := by
      intro i k he
      apply le_antisymm
      · by_contra! hk
        have ht' := hxsep (show k.val < i.val from hk)
        have hrs := hglo k
        rw [← he] at hrs
        have ht'' := hrs.trans_lt (hghi i)
        linarith [hx i.val]
      · by_contra! hi
        have ht' := hxsep (show i.val < k.val from hi)
        have hrs := hghi k
        rw [← he] at hrs
        have ht'' := (hglo i).trans_lt hrs
        linarith [hx k.val]
    have hcross (i : Fin (B + 1)) : historyWidth H (Fin.last _) ≤
        historyBandScale (historyRadius H 0) (grid i) / aFactor := by
      have hh := hw0.le.trans ((div_le_div_of_nonneg_right
        ((hxB i).trans (hglo i)) hApos.le))
      apply (le_div_iff₀ hApos).mpr
      have hh' := (le_div_iff₀ hApos).mp hh
      rw [div_mul_eq_mul_div] at hh'
      exact (div_le_div_iff_of_pos_right hspos).mp hh'
    obtain ⟨i, ab, lb, hband, hrep⟩ := choose_good_band H hA hR hb grid hinj hcross
    obtain ⟨_, _, L, D, I, hL, hD, hLD, hI, hsub, _, hdisp⟩ := hrep
    have hY : H.mark 0 = h.physicalPrefix 0 n (Z n) := by
      simpa [RescaledHistory.physicalPrefix] using hmarks 0
    refine ⟨i, grid i, D.val, historyRadius H 0, I D, hD, Nat.le_of_lt_succ D.isLt,
      hglo i, hghi i, ?_, ?_, ?_, ?_⟩
    · rw [← hY]
      refine ⟨⟨?_, fun z hz => hI.2.2.2.1.1.2 z (hsub hz)⟩,
        hI.2.2.2.1.2.mono hsub⟩
      exact sphericalDisk_open ..
    · rw [← hY, hI.2.2.2.2.2.1, hmarks]
    · rw [← hY]
      simpa using hI.2.2.2.2.2.2.mono hsub
    · rw [← hY]
      exact hdisp
  obtain ⟨i, hi⟩ := Ultrafilter.eventually_exists_iff.mp hret
  refine ⟨m i.val, hmb.trans (hmono.monotone (Nat.zero_le _)), hm i.val, t,
    ⟨((rayTime_mono (hmono.monotone (Nat.le_of_lt_succ i.isLt))).trans_lt htm.1), htm.2⟩,
    Z, hZ, hi⟩


open GermSpec
open Germs (holomorphic_comp)
open private scaledChart_mobius physicalHolomorphic finiteProjection from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnKernel

private theorem chart_conjugate_holomorphic (co : SphereCoordinate) (phase : DiskSpec.UnitPhase) (y : DiskSpec.S)
    {s : ℝ} (hs : 0 < s) {V : Set ℂ} {D : Set DiskSpec.S} {I : DiskSpec.S → DiskSpec.S}
    (hV : IsOpen V) (hI : DiskSpec.SphereHolomorphicOn D I)
    (hQ : MapsTo (DiskSpec.A co phase y s) V D)
    (hOut : MapsTo (I ∘ DiskSpec.A co phase y s) V (range (DiskSpec.A co phase y s))) :
    DiskSpec.HolomorphicOn V (chartInverse univ (DiskSpec.A co phase y s) ∘ I ∘ DiskSpec.A co phase y s) := by
  let Q := DiskSpec.A co phase y s
  obtain ⟨M, hM, hT⟩ := scaledChart_mobius co phase y hs
  let P := mobiusMap (inverseCoefficients M)
  have hleft : Function.LeftInverse P (mobiusMap M) := (mobiusMap_inverse M hM).1
  have hfinite (z : ℂ) : P (Q z) = DiskSpec.sphereFinite z := by
    change P (KerneldefsSpec.scaledSphereChart co phase y s (DiskSpec.sphereFinite z)) = _
    exact (congrArg P (congrFun hT (DiskSpec.sphereFinite z))).trans (hleft _)
  have hholQ := physicalHolomorphic co phase y hs
  have hholQ' : Holomorphic (M := .plane) (N := .sphere) V Q :=
    ⟨hV, fun z _ => hholQ.2 z (mem_univ _)⟩
  have hI' : Holomorphic (M := .sphere) (N := .sphere) D I := hI
  have hPhol : Holomorphic (M := .sphere) (N := .sphere) univ P :=
    mobiusMap_holomorphic _ (regular_inverseCoefficients M hM)
  have hPI := holomorphic_comp (holomorphic_comp hholQ' hI' hQ) hPhol (mapsTo_univ _ _)
  have hout (z : ℂ) (hz : z ∈ V) :
      Q (chartInverse univ Q (I (Q z))) = I (Q z) := by
    obtain ⟨w, hw⟩ := hOut hz
    exact Function.invFunOn_eq ⟨w, mem_univ w, hw⟩
  have heq (z : ℂ) (hz : z ∈ V) :
      P (I (Q z)) = DiskSpec.sphereFinite (chartInverse univ Q (I (Q z))) := by
    nth_rw 1 [← hout z hz]
    exact hfinite _
  have hplane := finiteProjection hPI fun z hz => by
    change P (I (Q z)) ≠ _
    rw [heq z hz]
    exact OnePoint.coe_ne_infty _
  refine ⟨hV, fun z hz => (hplane.2 z hz).congr_of_eventuallyEq ?_⟩
  filter_upwards [hV.mem_nhds hz] with w hw
  change chartInverse univ Q (I (Q w)) = finiteCoordinate (P (I (Q w)))
  rw [heq w hw]
  rfl

private theorem cauchy_half {p : ℂ} {R E : ℝ} {J : ℂ → ℂ}
    (hR : 0 < R) (hJ : DiskSpec.HolomorphicOn (DiskSpec.disk p (3 * R / 4)) J)
    (hE : ∀ w ∈ DiskSpec.disk p (3 * R / 4), dist (J w) w ≤ E) :
    ∀ w ∈ DiskSpec.disk p (R / 2), ‖deriv J w - 1‖ ≤ E / (R / 4) := by
  intro w hw
  let dif := fun z => J z - z
  have hDiff : DifferentiableOn ℂ J (DiskSpec.disk p (3 * R / 4)) :=
    fun z hz => (hJ.2 z hz).differentiableWithinAt
  have hcont : DifferentiableOn ℂ dif (DiskSpec.disk p (3 * R / 4)) :=
    hDiff.sub differentiableOn_id
  have hsub : Metric.closedBall w (R / 4) ⊆ DiskSpec.disk p (3 * R / 4) := by
    intro z hz
    have ha := Metric.mem_closedBall.mp hz
    have hb := Metric.mem_ball.mp hw
    exact Metric.mem_ball.mpr (by linarith [dist_triangle z w p])
  have hca := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
    (hcont.diffContOnCl_ball hsub) (fun z hz => by
      simpa only [dif, dist_eq_norm] using hE z (hsub (Metric.sphere_subset_closedBall hz)))
  have hwd : w ∈ DiskSpec.disk p (3 * R / 4) := hsub (Metric.mem_closedBall_self (by positivity))
  rw [show deriv dif w = deriv J w - 1 from
    ((hJ.2 w hwd).hasDerivAt.sub (hasDerivAt_id w)).deriv] at hca
  exact hca

private theorem chart_estimates {κ₀ ξ x L : ℝ}
    (hκ : 0 < κ₀) (hξ : 0 < ξ) (hξκ : ξ < κ₀) (hx : 0 < x) (hL : 0 < L) :
    ∃ δ > 0, ∀ (co : SphereCoordinate) (phase : DiskSpec.UnitPhase) (y : DiskSpec.S),
      y ∈ (sphereCoordinate co).source → ∀ {s e : ℝ}, 0 < s → s < δ →
      x ≤ e / s → e / s < 2 * x → ∀ (p : ℂ), ‖p‖ ≤ L → ∀ I : DiskSpec.S → DiskSpec.S,
      let Q := DiskSpec.A co phase y s
      let R := κ₀ * e / s
      let D := DiskSpec.sphericalDisk (Q p) (κ₀ * e)
      let V := DiskSpec.disk p (3 * R / 4)
      let J := chartInverse univ Q ∘ I ∘ Q
      DiskSpec.SphereHolomorphicOn D I →
      (∀ z ∈ D, DiskSpec.sphericalDist (I z) z ≤ ξ * e) →
      MapsTo Q V D ∧ MapsTo (I ∘ Q) V (range Q) ∧ DiskSpec.HolomorphicOn V J ∧
      (∀ w ∈ V, dist (J w) w ≤ 4 * ξ * x) ∧
      ∀ w ∈ DiskSpec.disk p (R / 2), ‖deriv J w - 1‖ ≤ 16 * ξ / κ₀ := by
  let B := L + 6 * κ₀ * x + 4
  let K := Metric.closedBall (0 : ℂ) B
  let tol := min (κ₀ * x / 4) (min (ξ * x) 1)
  have htol : 0 < tol := lt_min (by positivity) (lt_min (by positivity) zero_lt_one)
  obtain ⟨δ, hδ, hcompare⟩ := physicalChart_scaledDist K (isCompact_closedBall ..) tol htol
  refine ⟨δ, hδ, ?_⟩
  intro co phase y hy s e hs hsδ hlo hhi p hp I
  dsimp only
  intro hI hdisp
  let Q := DiskSpec.A co phase y s
  let R := κ₀ * e / s
  let D := DiskSpec.sphericalDisk (Q p) (κ₀ * e)
  let V := DiskSpec.disk p (3 * R / 4)
  let J := chartInverse univ Q ∘ I ∘ Q
  have hR : R = κ₀ * (e / s) := by dsimp [R]; ring
  have hRlo : κ₀ * x ≤ R := hR ▸ mul_le_mul_of_nonneg_left hlo hκ.le
  have hRhi : R < 2 * κ₀ * x := by rw [hR]; linarith [mul_lt_mul_of_pos_left hhi hκ]
  have hRpos : 0 < R := (mul_pos hκ hx).trans_le hRlo
  have htol1 : tol ≤ κ₀ * x / 4 := min_le_left .. 
  have htol2 : tol ≤ ξ * x := (min_le_right ..).trans (min_le_left ..)
  have htol3 : tol ≤ 1 := (min_le_right ..).trans (min_le_right ..)
  have hB : 0 < B := by dsimp [B]; positivity
  have hzero : (0 : ℂ) ∈ K := Metric.mem_closedBall_self hB.le
  have hpK : p ∈ K := by
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp [B]
    linarith [mul_pos hκ hx]
  have hQzero : Q 0 = y := by
    change DiskSpec.rotationAt co phase y (DiskSpec.sphereFinite ((s : ℂ) * 0)) = y
    rw [mul_zero]
    exact rotationAt_center co phase y hy
  have hwn (w : ℂ) (hw : w ∈ V) : ‖w‖ < L + 3 * R / 4 := by
    have hh := Metric.mem_ball.mp hw
    rw [dist_eq_norm] at hh
    have ht := norm_add_le (w - p) p
    rw [sub_add_cancel] at ht
    linarith
  have hwK (w : ℂ) (hw : w ∈ V) : w ∈ K := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hh := hwn w hw
    dsimp [B]
    linarith [mul_pos hκ hx]
  have hin : MapsTo Q V D := by
    intro w hw
    have herror := (abs_lt.mp (hcompare co phase y s hs hsδ p hpK w (hwK w hw))).2
    have hdist := Metric.mem_ball.mp hw
    rw [dist_comm w p] at hdist
    apply (div_lt_div_iff_of_pos_right hs).mp
    change DiskSpec.sphericalDist (Q p) (Q w) / s < R
    linarith
  have hBpoint : (B : ℂ) ∈ K := by
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB]
  have hbdy : B - tol < Real.arctan (s * B) / s := by
    have hh := (abs_lt.mp (hcompare co phase y s hs hsδ 0 hzero (B : ℂ) hBpoint)).1
    change -tol < DiskSpec.sphericalDist (Q 0) (Q (B : ℂ)) / s - dist 0 (B : ℂ) at hh
    rw [hQzero] at hh
    change -tol < DiskSpec.sphericalDist y (DiskSpec.A co phase y s (B : ℂ)) / s - dist 0 (B : ℂ) at hh
    rw [physicalChart_dist co phase y hy s hs, dist_comm, dist_zero_right,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB] at hh
    linarith
  have himage : Q '' DiskSpec.disk 0 B = DiskSpec.sphericalDisk y (Real.arctan (s * B)) := by
    have hh := physicalChart_disk co phase y hy s hs (Real.arctan (s * B)) (Real.arctan_nonneg.mpr (by positivity))
      (Real.arctan_lt_pi_div_two _)
    rw [Real.tan_arctan, show s * B / s = B by field_simp] at hh
    exact hh
  have hout' (w : ℂ) (hw : w ∈ V) : ∃ v ∈ K, Q v = I (Q w) := by
    have hh := (abs_lt.mp (hcompare co phase y s hs hsδ 0 hzero w (hwK w hw))).2
    change DiskSpec.sphericalDist (Q 0) (Q w) / s - dist 0 w < tol at hh
    rw [hQzero, dist_comm, dist_zero_right] at hh
    have hd := hdisp (Q w) (hin hw)
    have hd' := (div_le_div_of_nonneg_right hd hs.le)
    rw [show ξ * e / s = ξ * (e / s) by ring] at hd'
    have hd'' : ξ * (e / s) < 2 * κ₀ * x :=
      (mul_lt_mul_of_pos_left hhi hξ).trans (by nlinarith)
    have htri : DiskSpec.sphericalDist y (I (Q w)) / s ≤
        DiskSpec.sphericalDist y (Q w) / s + DiskSpec.sphericalDist (I (Q w)) (Q w) / s := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hs.le
      simpa only [← sphericalSpace_dist, dist_comm (Q w) (I (Q w))] using
        dist_triangle y (Q w) (I (Q w))
    have hmem : I (Q w) ∈ DiskSpec.sphericalDisk y (Real.arctan (s * B)) := by
      apply (div_lt_div_iff_of_pos_right hs).mp
      change DiskSpec.sphericalDist y (I (Q w)) / s < Real.arctan (s * B) / s
      have hwb := hwn w hw
      dsimp [B] at hbdy
      linarith
    rw [← himage] at hmem
    obtain ⟨v, hv, he⟩ := hmem
    exact ⟨v, Metric.ball_subset_closedBall hv, he⟩
  have hout : MapsTo (I ∘ Q) V (range Q) := fun w hw => by
    obtain ⟨v, _, hv⟩ := hout' w hw
    exact ⟨v, hv⟩
  have hJ : DiskSpec.HolomorphicOn V J :=
    chart_conjugate_holomorphic co phase y hs Metric.isOpen_ball hI hin hout
  have hQinj : Function.Injective Q := by
    intro z w he
    have hh := (rotationAt_isometry co phase y).1.injective he
    exact mul_left_cancel₀ (by exact_mod_cast hs.ne' : (s : ℂ) ≠ 0)
      (OnePoint.coe_injective hh)
  have hdisp' (w : ℂ) (hw : w ∈ V) : dist (J w) w ≤ 2 * ξ * (e / s) := by
    obtain ⟨v, hv, he⟩ := hout' w hw
    have hvJ : J w = v := by
      change chartInverse univ Q (I (Q w)) = v
      rw [← he]
      exact hQinj (Function.invFunOn_eq ⟨v, mem_univ v, rfl⟩)
    have hh := (abs_lt.mp (hcompare co phase y s hs hsδ v hv w (hwK w hw))).1
    change -tol < DiskSpec.sphericalDist (Q v) (Q w) / s - dist v w at hh
    rw [he] at hh
    rw [hvJ]
    have hh' := div_le_div_of_nonneg_right (hdisp (Q w) (hin hw)) hs.le
    rw [show ξ * e / s = ξ * (e / s) by ring] at hh'
    linarith [mul_le_mul_of_nonneg_left hlo hξ.le]
  refine ⟨hin, hout, hJ, fun w hw => (hdisp' w hw).trans ?_, ?_⟩
  · linarith [mul_lt_mul_of_pos_left hhi (show 0 < 2 * ξ by positivity)]
  · intro w hw
    have hh := cauchy_half hRpos hJ hdisp' w hw
    have heq : (2 * ξ * (e / s)) / (R / 4) = 8 * ξ / κ₀ := by
      rw [hR]
      have hE : 0 < e / s := hx.trans_le hlo
      generalize e / s = q at hE ⊢
      field_simp [hE.ne', hκ.ne']
      ring
    exact hh.trans (heq.le.trans (div_le_div_of_nonneg_right (by linarith) hκ.le))

end RayBands

open RayBands
open private terminal_data from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRayWidth
open private radial_mem moving_prefix from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRayHistories

/-- The radial returning bands, conditional on the frozen band proposition. -/
theorem rayReturningBands_conditional :
    RbBandsSpec.historyBands_type → HiRayBandsSpec.rayReturningBands_type := by
  intro bands d f u h data α θ hs hα hbad M hM hclear C c hC hc hd hgood
  obtain ⟨κ₀, K₀, hκ, hK, hselect⟩ :=
    select_returns bands data α θ hs hα hbad M hM hclear C c hC hd hgood
  refine ⟨κ₀, K₀, hκ, hK, ?_⟩
  intro ξ hξ hξκ b
  obtain ⟨m, hm, htail, t, ht, Z, hZ, hreturns⟩ := hselect ξ hξ b
  refine ⟨m, hm, htail, t, ht, Z, hZ, ?_⟩
  obtain ⟨hh, hsmall, _⟩ := terminal_data hs
  have hkernel := radial_mem data θ ⟨(rayTime_nonneg m).trans ht.1.le, ht.2⟩
  obtain ⟨hp, hQp⟩ := moving_prefix hh hkernel hZ
  let L := ‖h.F (data.sourcePoint θ t)‖ + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hLnear : ‖h.F (data.sourcePoint θ t)‖ < L := by dsimp [L]; linarith
  have hpL : ∀ᶠ n in freeFilter u, ‖h.prefix 0 n (Z n)‖ ≤ L :=
    (hp.norm.eventually (gt_mem_nhds hLnear)).mono fun _ hn => hn.le
  have hKpos : 0 < K₀ := pos_of_mul_pos_right (by linarith) hκ.le
  obtain ⟨δ, hδ, hcharts⟩ := chart_estimates hκ hξ hξκ (mul_pos hKpos htail.1) hL
  filter_upwards [hreturns, hQp, hpL, hsmall.eventually (gt_mem_nhds hδ),
    eventual_terminal_chart hs] with n hn hcenter hpn hsδ hchart
  obtain ⟨co, phase, y, hy, hsn, hQ⟩ := hchart
  obtain ⟨k, j, e₀, I, hj, hjN, helo, hehi, hI, hmark, hInv, hdisp⟩ := hn
  refine ⟨hsn, hcenter.symm, k, j, e₀, I, hj, hjN, helo,
    by simpa only [mul_assoc] using hehi, hI, hmark, hInv, hdisp, ?_⟩
  rw [hcenter, hQ] at hI hdisp ⊢
  have hphys := hcharts co phase y hy hsn hsδ helo hehi _ hpn I hI.1
    (fun z hz => (le_add_of_nonneg_right (by
      exact Real.arcsin_nonneg.mpr (D12Complex.Chordal.chordal_nonneg _ _))).trans (hdisp z hz))
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hphys

end YeChenII

theorem _root_.«YeChenII».«rayReturningBands» : _root_.«YeChenII».«HiRayBandsSpec».«rayReturningBands_type» :=
  @_root_.«YeChenII».«rayReturningBands_conditional» (@_root_.«YeChenII».«historyBands»)
