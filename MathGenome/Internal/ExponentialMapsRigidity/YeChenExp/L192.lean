import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L192
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L191
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M134
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Ultra
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L191
open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp
open Specs.YeChenExp.L192 Specs.YeChenExp.L191
open Specs.YeChenExp.CPuzzleDef (PuzzleAdmissible lagPoint puzzleBoundaryAt)
open Specs.YeChenExp.CWidthDef (relativeWidth)
open Specs.YeChenExp.Scales (IsScale)

private theorem norm_one_at_nonzero_lebesgue_point {S : Set ℂ} {μ : ℂ → ℂ} {x : ℂ}
    (hfield : Specs.YeChenExp.Field.LineFieldOn S μ)
    (hx : Specs.YeChenExp.Field.IsLebesguePoint μ x) (hn : μ x ≠ 0) :
    ‖μ x‖ = 1 := by
  open Specs.YeChenExp.Base in
  by_contra hne
  let d := min ‖μ x‖ |1 - ‖μ x‖|
  have hd : 0 < d := lt_min (norm_pos_iff.mpr hn) (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne)))
  obtain ⟨R, hR, hInt⟩ := hx.1
  have herr := hx.2.eventually (gt_mem_nhds hd)
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp herr
  let t := min R δ / 2
  have ht : 0 < t := half_pos (lt_min hR hδ)
  have htR : t < R := (half_lt_self (lt_min hR hδ)).trans_le (min_le_left _ _)
  have htδ : t < δ := (half_lt_self (lt_min hR hδ)).trans_le (min_le_right _ _)
  have he : Specs.YeChenExp.Field.meanNormError μ x t < d := hsub ⟨ht, htδ⟩
  obtain ⟨_, E, _, _, _, hmod⟩ := hfield
  have hlower : ∀ᵐ z ∂planeArea.restrict (disk x t), d ≤ ‖μ z - μ x‖ := by
    filter_upwards [ae_restrict_of_ae hmod (s := disk x t)] with z hz
    have hdiff := abs_norm_sub_norm_le (μ z) (μ x)
    by_cases hzE : z ∈ E
    · rw [hz, indicator_of_mem hzE] at hdiff
      exact (min_le_right _ _).trans hdiff
    · rw [hz, indicator_of_notMem hzE, zero_sub, abs_neg, abs_of_nonneg (norm_nonneg _)] at hdiff
      exact (min_le_left _ _).trans hdiff
  have hfin : planeArea (disk x t) ≠ ∞ := measure_ball_lt_top.ne
  have hint : IntegrableOn (fun z => ‖μ z - μ x‖) (disk x t) planeArea :=
    ((hInt.mono_set (ball_subset_ball htR.le)).sub (integrableOn_const hfin)).norm
  have hmean := integral_mono_ae (integrableOn_const (C := d) hfin) hint hlower
  rw [setIntegral_const, smul_eq_mul] at hmean
  have harea : planeArea.real (disk x t) = Real.pi * t ^ 2 := by
    change volume.real (ball x t) = _
    rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal ht.le, mul_comm]
    rfl
  rw [harea] at hmean
  have hlt := (div_lt_iff₀ (show 0 < Real.pi * t ^ 2 by positivity)).mp he
  exact (not_lt_of_ge hmean) (by simpa [mul_comm] using hlt)

private theorem priorOrbitMin_attained (c x : ℂ) {q : ℕ} (hq : 0 < q) :
    ∃ j < q, ‖(Exp.f c)^[j] x‖ = priorOrbitMin c x q := by
  unfold priorOrbitMin
  rw [dite_eq_left hq]
  obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp (Finset.min'_mem
    ((Finset.range q).image fun j => ‖(Exp.f c)^[j] x‖) _)
  exact ⟨j, Finset.mem_range.mp hj, heq⟩

private theorem priorOrbitMin_le (c x : ℂ) {j q : ℕ} (hj : j < q) :
    priorOrbitMin c x q ≤ ‖(Exp.f c)^[j] x‖ := by
  unfold priorOrbitMin
  rw [dite_eq_left (Nat.zero_le j |>.trans_lt hj)]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj))

/-- Theorem 19.2 conditional on the common inverse radius criterion. -/
theorem successiveMinimaLogRatio_conditional
    (commonRadius : commonInverseRadius_type) : successiveMinimaLogRatio_type := by
  intro c μ Γ x hreg hΓ _ hx hLeb hμ havoid hacc
  let gap (q : ℕ) := Real.log (priorOrbitMin c x q / ‖(Exp.f c)^[q] x‖)
  change Tendsto gap (atTop ⊓ 𝓟 (orbitStrictRecords c x)) (𝓝 0)
  have hc := hreg.1.1
  have hpos (q : ℕ) : 0 < ‖(Exp.f c)^[q] x‖ := by
    apply norm_pos_iff.mpr
    cases q with
    | zero => simpa using hx
    | succ q =>
      rw [iterate_succ_apply']
      exact mul_ne_zero hc (Complex.exp_ne_zero _)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    apply eventually_inf_principal.mpr
    exact Eventually.of_forall fun q hq => ha.trans_le <| by
      obtain ⟨j, hj, hmin⟩ := priorOrbitMin_attained c x hq.1
      have hlt := hq.2 j hj
      rw [hmin] at hlt
      exact Real.log_nonneg ((le_div_iff₀ (hpos q)).2 (by simpa using hlt.le))
  · intro b hb
    by_contra h
    have hbad : ∃ᶠ q in (atTop : Filter ℕ), q ∈ orbitStrictRecords c x ∧ b ≤ gap q := by
      apply Frequently.of_inf_principal
      simpa only [Filter.Frequently, not_le] using h
    choose q hqn hq using hbad.forall_exists_of_atTop
    let r (n : ℕ) := ‖(Exp.f c)^[q n] x‖
    have hr (n : ℕ) : 0 < r n := hpos (q n)
    have hr0 : Tendsto r atTop (𝓝 0) := by
      apply tendsto_order.mpr
      refine ⟨fun a ha => Eventually.of_forall fun n => ha.trans (hr n), ?_⟩
      intro ε hε
      obtain ⟨j, hj⟩ := (hacc.frequently (Metric.ball_mem_nhds 0 hε)).exists
      have hj' : ‖(Exp.f c)^[j] x‖ < ε := mem_ball_zero_iff.mp hj
      filter_upwards [eventually_ge_atTop (j + 1)] with n hn
      exact ((hq n).1.2 j (lt_of_lt_of_le hn (hqn n))).trans hj'
    have hgap (n i : ℕ) (hi : 1 ≤ i) (hiq : i ≤ q n) :
        Real.exp b * r n ≤ ‖lagPoint c x (q n) i‖ := by
      have hmin := priorOrbitMin_le c x (Nat.sub_lt (hq n).1.1 hi)
      have hminPos : 0 < priorOrbitMin c x (q n) := by
        obtain ⟨j, _, hj⟩ := priorOrbitMin_attained c x (hq n).1.1
        rw [← hj]
        exact hpos j
      have hlog : b ≤ Real.log (priorOrbitMin c x (q n) / r n) := (hq n).2
      exact ((le_div_iff₀ (hr n)).1 ((Real.le_log_iff_exp_le (div_pos hminPos (hr n))).1 hlog)).trans hmin
    obtain ⟨U⟩ := freeUltrafilter_nonempty
    let l := Specs.YeChenExp.Limits.freeFilter U
    have hscale : IsScale U r := ⟨hr, hr0.mono_left U.2⟩
    let z (n : ℕ) := lagPoint c x (q n) 0 / (r n : ℂ)
    have hz (n : ℕ) : ‖z n‖ = 1 := by
      change ‖(Exp.f c)^[q n] x / (r n : ℂ)‖ = 1
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr n)]
      exact div_self (hr n).ne'
    obtain ⟨w, hw, hwlim⟩ := (isCompact_sphere (0 : ℂ) 1).ultrafilter_le_nhds' (U.1.map z)
      (by
        rw [Ultrafilter.mem_map]
        exact Eventually.of_forall fun n => by
          rw [mem_sphere, dist_zero_right, hz])
    have hwNorm : ‖w‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hw
    have hw0 : w ≠ 0 := by intro he; simp [he] at hwNorm
    have hunit := norm_one_at_nonzero_lebesgue_point hreg.1.2.2.2.1 hLeb hμ
    obtain ⟨_, a, ε, _, ha, hε, hbranches⟩ := disjoint_relative_inverse_branches b hb
    obtain ⟨εp, hεp, hbranches⟩ :=
      hbranches ⟨c, hc⟩ (not_hyperbolic_of_all_repelling hreg.1.2.2.1)
    have hadm (n : ℕ) : PuzzleAdmissible c Γ x (q n) 0 := by
      intro i hi
      change (Exp.f c)^[0 + i] ((Exp.f c)^[q n - i] x) ∉ Γ
      rw [Nat.zero_add, ← iterate_add_apply]
      exact havoid _
    have hboundary : 0 ∉ puzzleBoundaryAt c Γ 0 := hΓ.2.2.2.2.1
    have hwidth : ∀ᶠ n in l, a ≤ relativeWidth c Γ x (q n) 0 (q n) := by
      filter_upwards [hscale.2.eventually (gt_mem_nhds (lt_min hε (hεp Γ 0)))] with n hn
      obtain ⟨_, _, _, hwidth⟩ :=
        hbranches x (q n) (hr n) (hn.trans_le (min_le_left _ _)) (hgap n)
      exact (hwidth Γ 0 hΓ hboundary (hadm n)
        (hn.trans_le (min_le_right _ _))
        (q n) (hq n).1.1 le_rfl).2
    have hcriterion := commonRadius c μ Γ U r (fun _ => x) q 0 w hreg hΓ hscale
      (fun _ => ⟨hLeb, hunit⟩) (Or.inl ⟨x, fun _ => rfl⟩)
      (Eventually.of_forall fun n => (hq n).1.1) hw0
      (show Tendsto z l (𝓝 w) from hwlim)
      ⟨Real.exp b, Real.exp_pos _, Eventually.of_forall hgap⟩
    obtain ⟨D, _, _, hD, hDlim, _, _, _⟩ :=
      hcriterion.2.2 (hcriterion.2.1 ⟨a, ha, hwidth⟩)
    have hDlower : ∀ᶠ n in l, Real.exp b ≤ ‖lagPoint c x (q n) (D n) / (r n : ℂ)‖ := by
      filter_upwards [hD] with n hn
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr n)]
      exact (le_div_iff₀ (hr n)).mpr (hgap n (D n) hn.1 hn.2)
    let : NeBot l := U.1.neBot
    have hle := ge_of_tendsto hDlim.norm hDlower
    rw [hwNorm] at hle
    exact (not_le_of_gt (Real.one_lt_exp_iff.mpr hb)) hle

end YeChenExp

theorem _root_.«YeChenExp».«successiveMinimaLogRatio» : _root_.«Specs».«YeChenExp».«L192».«successiveMinimaLogRatio_type» :=
  @_root_.«YeChenExp».«successiveMinimaLogRatio_conditional» (@_root_.«YeChenExp».«commonInverseRadius»)
