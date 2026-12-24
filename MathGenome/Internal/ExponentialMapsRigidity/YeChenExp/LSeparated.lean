import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LSeparated
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LBranchBounds
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.KoebeLimit
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LEntrySupport
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LMarkedBranches
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ExpLaws
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L232
noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace YeChenExp

open Specs.YeChenExp
open Specs.YeChenExp.Base (disk UnivalentOn)
open Specs.YeChenExp.LEntries
open Specs.YeChenExp.CWidthDef (relativeWidth)
open Specs.YeChenExp.LMarkedBranches
open Specs.YeChenExp.LSeparated
open private freeFilter_neBot from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Ultra
open private ball_domain from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe
open private tendsto_at_moving_point from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.KoebeLimit

private theorem forwardSlope_bounds {F γ : ℂ → ℂ} {a b w : ℂ} {R S M A : ℝ}
    (hR : 0 < R) (hS : 0 < S) (hA : 0 < A)
    (hF : UnivalentOn (disk w R) F) (hb : b ∈ ball w (R / 2))
    (hzero : ∀ z, F z ≠ 0) (hγ : UnivalentOn (disk a S) γ)
    (hmark : γ a = b) (hinv : EqOn (F ∘ γ) id (disk a S))
    (ha : ‖a‖ ≤ M) (hbound : ‖deriv γ a‖ ≤ A) :
    F b = a ∧ 1 / A ≤ ‖deriv F b‖ ∧ ‖deriv F b‖ ≤ 4 * M / (R / 2) := by
  have hamem : a ∈ disk a S := mem_ball_self hS
  have hbmem : b ∈ disk w R := ball_subset_ball (by linarith) hb
  have hFb : F b = a := by simpa only [comp_apply, id_eq, hmark] using hinv hamem
  have hchain : HasDerivAt (F ∘ γ) (deriv F b * deriv γ a) a :=
    by
      have h := (hF.1.2 b hbmem).hasDerivAt
      rw [← hmark] at h
      simpa only [hmark] using h.comp a (hγ.1.2 a hamem).hasDerivAt
  have heq : (F ∘ γ) =ᶠ[𝓝 a] id :=
    Filter.mem_of_superset (ball_mem_nhds a hS) fun _ hz => hinv hz
  -- Differentiate the local inverse identity before taking norms.
  have hprod : ‖deriv F b‖ * ‖deriv γ a‖ = 1 := by
    have hd := (hchain.congr_of_eventuallyEq heq.symm).deriv.symm.trans (hasDerivAt_id a).deriv
    simpa only [norm_mul, norm_one] using congrArg norm hd
  have hsub : disk b (R / 2) ⊆ disk w R := by
    intro z hz
    change dist z b < R / 2 at hz
    change dist b w < R / 2 at hb
    exact (dist_triangle z b w).trans_lt (by linarith)
  have hFu : UnivalentOn (disk b (R / 2)) F :=
    ⟨⟨isOpen_ball, fun z hz => hF.1.2 z (hsub hz)⟩, hF.2.mono hsub⟩
  have homit : (0 : ℂ) ∉ disk (F b) ((R / 2) * ‖deriv F b‖ / 4) := by
    intro hz
    obtain ⟨z, _, h⟩ := quarter F b (R / 2) (half_pos hR) hFu hz
    exact hzero z h
  have hu : (R / 2) * ‖deriv F b‖ / 4 ≤ ‖a‖ := by
    change (0 : ℂ) ∉ ball (F b) ((R / 2) * ‖deriv F b‖ / 4) at homit
    simpa only [mem_ball, dist_zero_left, hFb, not_lt] using homit
  refine ⟨hFb, (div_le_iff₀ hA).mpr ?_, (le_div_iff₀ (half_pos hR)).mpr ?_⟩
  · rw [← hprod]
    exact mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
  · nlinarith [hu.trans ha]

private theorem no_effective_coincidence
    (widths : L232.positiveWidthsZeroInfimum_type)
    {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U : Limits.FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : ProbabilityMeasure ℂ}
    (regime : MRegime.MRegime c μ) (puzzle : CPuzzleDef.PuzzleBoundary c Γ)
    (scale : Scales.IsScale U r) (source : FirstEntrySource c Γ μ E)
    (radius : IsEntryRadius c U r α) (law : IsEntryDistributionLimit c U r α E ν)
    (m : ℕ) {w : ℂ} {x : ℕ → ℂ} (mark : IsMarkedEntrySequence c U r α E ν w x)
    (j : ℕ → ℕ) (jeff : j ∈ Scales.effectiveTimes c U r)
    (jpos : ∀ᶠ n in Limits.freeFilter U, 1 ≤ j n) :
    ¬ Tendsto (fun n => rescaledLagPoint c (x n) (r n)
        (orbitFirstEntryTime c r α n (x n)) (j n)) (Limits.freeFilter U) (𝓝 w) := by
  intro hb
  let l := Limits.freeFilter U
  let : l.NeBot := freeFilter_neBot U
  let Q n := orbitFirstEntryTime c r α n (x n)
  let a n := rescaledLagPoint c (x n) (r n) (Q n) 0
  let b n := rescaledLagPoint c (x n) (r n) (Q n) (j n)
  let F := Scales.rescaledIterate c r j
  let W n := relativeWidth c Γ (x n) (Q n) m (j n)
  have ha : Tendsto a l (𝓝 w) := by
    simpa only [a, Q, rescaledLagPoint_firstEntry] using mark.2.2
  have hc : c ≠ 0 := regime.1.1
  have hw : ‖w‖ = α := (entrySupportCircle hc source scale radius law).2.2.2 mark.1
  have hwfixed : w ∉ entryFixedPoints c U r := by
    intro h
    exact radius.2 ⟨w, Or.inl h, hw⟩
  obtain ⟨_, hW, _, hforward⟩ := widths regime puzzle scale source radius law m mark
  obtain ⟨hjQ, ⟨R, hR, hFu⟩, _, _⟩ := hforward j jeff
  obtain ⟨hWp, hWlim⟩ := hW j ⟨jeff, (jpos.and hjQ).mono fun _ h => ⟨h.1, h.2.le⟩⟩
  obtain ⟨d, hd, hdW⟩ := EReal.exists_between_coe_real hWp
  have hdpos : 0 < d := EReal.coe_pos.mp hd
  have hWlower : ∀ᶠ n in l, d < W n :=
    (hWlim.eventually (lt_mem_nhds hdW)).mono fun _ h => EReal.coe_lt_coe_iff.mp h
  obtain ⟨_, c₀, C, _, _, hC, hbranches⟩ :=
    markedRescaledBranchBounds c μ Γ E m U r α ν w regime puzzle source scale radius
  let M := ‖w‖ + 1
  let A := C * (M / d)
  have hM : 0 < M := by dsimp [M]; positivity
  have hA : 0 < A := mul_pos hC (div_pos hM hdpos)
  have haM : ∀ᶠ n in l, ‖a n‖ ≤ M :=
    (ha.norm.eventually (gt_mem_nhds (lt_add_one ‖w‖))).mono fun _ h => h.le
  have hbM : ∀ᶠ n in l, ‖b n‖ ≤ M :=
    (hb.norm.eventually (gt_mem_nhds (lt_add_one ‖w‖))).mono fun _ h => h.le
  have hrows : ∀ᶠ n in l, UnivalentOn (disk w R) (F n) ∧
      F n (b n) = a n ∧ 1 / A ≤ ‖deriv (F n) (b n)‖ ∧
        ‖deriv (F n) (b n)‖ ≤ 4 * M / (R / 2) := by
    filter_upwards [hFu, hb.eventually (ball_mem_nhds w (half_pos hR)), jpos, hjQ,
      hbranches x mark, haM, hbM, hWlower] with n hfn hbn hjn hqn hbranchesn han hbnM hwn
    obtain ⟨ρ, h, hbranch, _⟩ := hbranchesn
    obtain ⟨_, _, hbnd⟩ := hbranch
    obtain ⟨_, hS, _, hγ, hmark, hinv, _, hslope, _⟩ := hbnd (j n) hjn hqn.le
    have hzero : ∀ z, F n z ≠ 0 := fun z =>
      div_ne_zero (iterate_ne_zero hc (by omega) _) (Complex.ofReal_ne_zero.mpr (scale.1 n).ne')
    have hA' : ‖deriv (rescaledHistoryBranch (r n) (a n) h (j n)) (a n)‖ ≤ A := by
      refine hslope.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
      rw [hmark]
      exact (div_le_div_of_nonneg_left (norm_nonneg _) hdpos hwn.le).trans
        (div_le_div_of_nonneg_right hbnM hdpos.le)
    exact ⟨hfn (j n) le_rfl, forwardSlope_bounds hR hS hA (hfn (j n) le_rfl) hbn
      hzero hγ hmark hinv han hA'⟩
  -- Compact sets of marked values and nonzero slopes give a univalent limit.
  let B := closedBall (0 : ℂ) M
  let D := closedBall (0 : ℂ) (4 * M / (R / 2)) \ ball 0 (1 / A)
  have hD : IsCompact D := (isCompact_closedBall _ _).diff isOpen_ball
  have hD0 : (0 : ℂ) ∉ D := fun h => h.2 (mem_ball_self (one_div_pos.mpr hA))
  obtain ⟨G, hG, _, _, hGconv⟩ := koebe_marked_ultralimit U (fun _ => disk w R)
    (disk w R) F b w B D (ball_domain hR) (mem_ball_self hR) hb
    (isCompact_closedBall _ _) hD hD0
    ((hrows.and haM).mono fun n ⟨h, hn⟩ => ⟨h.1,
      by simpa only [B, mem_closedBall, dist_zero_right, h.2.1] using hn,
      by exact ⟨by simpa only [mem_closedBall, dist_zero_right] using h.2.2.2,
        by simpa only [mem_ball, dist_zero_right, not_lt] using h.2.2.1⟩⟩)
    (fun _ _ hK => Eventually.of_forall fun _ => hK)
  have hK : closedBall w (R / 2) ⊆ disk w R := closedBall_subset_ball (by linarith)
  have hGw : G w = w :=
    tendsto_nhds_unique
      (tendsto_at_moving_point (hGconv.2.2 (isCompact_closedBall _ _) hK).2
        (closedBall_mem_nhds w (half_pos hR)) hb
        ((hG.1.2 w (mem_ball_self hR)).continuousAt))
      (ha.congr' (hrows.mono fun n h => h.2.1.symm))
  exact hwfixed ⟨j, jeff, jpos, R, hR, G, hG, hGw,
    fun K hK hKV => ⟨Eventually.of_forall fun _ => subset_univ _, (hGconv.2.2 hK hKV).2⟩⟩

theorem effectiveReturnDistancesSeparated_conditional
    (widths : L232.positiveWidthsZeroInfimum_type) :
    effectiveReturnDistancesSeparated_type := by
  classical
  intro c Γ E μ U r α ν regime puzzle scale source radius law m w x mark i ieff ipos
  let l := Limits.freeFilter U
  let : l.NeBot := freeFilter_neBot U
  let Q n := orbitFirstEntryTime c r α n (x n)
  let a n := rescaledLagPoint c (x n) (r n) (Q n) 0
  let Δ n j := ‖rescaledLagPoint c (x n) (r n) (Q n) j - a n‖
  let d n := minimumReturnDistance c (x n) (r n) (Q n) (i n)
  let L := limUnder l (fun n => (d n : EReal))
  have hlim : Tendsto (fun n => (d n : EReal)) l (𝓝 L) :=
    (U.1.map (fun n => (d n : EReal))).le_nhds_lim
  change 0 < L ∧ _
  refine ⟨?_, hlim⟩
  have hmin n (hn : 1 ≤ i n) : ∃ j, 1 ≤ j ∧ j ≤ i n ∧ d n = Δ n j := by
    obtain ⟨j, hj, heq⟩ := Finset.exists_mem_eq_inf' ⟨i n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩ (Δ n)
    exact ⟨j, (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2, by
      simpa only [d, minimumReturnDistance, dite_eq_left hn] using heq⟩
  -- The minimizing lag may vary with the index, but inherits the effective bound.
  let j n := if hn : 1 ≤ i n then (hmin n hn).choose else 1
  have hj : ∀ᶠ n in l, 1 ≤ j n ∧ j n ≤ i n ∧ d n = Δ n (j n) := by
    filter_upwards [ipos] with n hn
    simpa only [j, dite_eq_left hn] using (hmin n hn).choose_spec
  have jeff : j ∈ Scales.effectiveTimes c U r := by
    obtain ⟨ε, hε, h⟩ := ieff
    refine ⟨ε, hε, ?_⟩
    filter_upwards [hj, h] with n hjn hn
    simp only [Exp.b, Finset.le_inf_iff, Finset.mem_Icc] at hn ⊢
    exact fun k hk => hn k ⟨hk.1, hk.2.trans hjn.2.1⟩
  have hnonneg : 0 ≤ L := ge_of_tendsto hlim
    (hj.mono fun n hn => by
      rw [hn.2.2]
      exact EReal.coe_nonneg.mpr (norm_nonneg _))
  by_contra! hn
  have hL : L = 0 := le_antisymm hn hnonneg
  have hd0 : Tendsto d l (𝓝 0) := EReal.tendsto_coe.mp (by simpa only [hL, EReal.coe_zero] using hlim)
  have hΔ0 : Tendsto (fun n => Δ n (j n)) l (𝓝 0) :=
    hd0.congr' (hj.mono fun _ h => h.2.2)
  have hdiff : Tendsto (fun n => rescaledLagPoint c (x n) (r n) (Q n) (j n) - a n) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hΔ0
  have ha : Tendsto a l (𝓝 w) := by
    simpa only [a, Q, rescaledLagPoint_firstEntry] using mark.2.2
  exact no_effective_coincidence widths regime puzzle scale source radius law m mark j
    jeff (hj.mono fun _ h => h.1) (by simpa only [sub_add_cancel, zero_add] using hdiff.add ha)

end YeChenExp

theorem _root_.«YeChenExp».«effectiveReturnDistancesSeparated» : _root_.«Specs».«YeChenExp».«LSeparated».«effectiveReturnDistancesSeparated_type» :=
  @_root_.«YeChenExp».«effectiveReturnDistancesSeparated_conditional» (@_root_.«YeChenExp».«positiveWidthsZeroInfimum»)
