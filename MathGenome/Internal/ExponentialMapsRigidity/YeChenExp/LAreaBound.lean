import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LAreaBound
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLift
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LCompetition
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LRecoverLabels
noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace YeChenExp.LAreaBound

open Specs.YeChenExp
open Specs.YeChenExp.Base (disk planeArea unitDisk)
open Specs.YeChenExp.LCompetition Specs.YeChenExp.Limits Specs.YeChenExp.L213
open Specs.YeChenExp.CLiftDef

private theorem stretch_domain {N : ℝ} (hN : 1 < N) :
    ∃ H, StretchNeighborhood H ∧ Complex.ofReal '' Icc (1 : ℝ) N ⊆ H := by
  let c : ℝ := (N + 1) / 2
  let H := Metric.ball (c : ℂ) (N / 2)
  have hseg : Complex.ofReal '' Icc (1 : ℝ) N ⊆ H := by
    rintro _ ⟨t, ht, rfl⟩
    change dist (t : ℂ) (c : ℂ) < N / 2
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by dsimp [c]; linarith [ht.1], by dsimp [c]; linarith [ht.2]⟩
  have hcl : closure H ⊆ Metric.closedBall (c : ℂ) (N / 2) :=
    closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  refine ⟨H, ⟨Metric.isOpen_ball, ?_, (isCompact_closedBall _ _).of_isClosed_subset
    isClosed_closure hcl, ?_⟩, hseg⟩
  · simpa only [Complex.ofReal_one] using hseg ⟨1, left_mem_Icc.mpr hN.le, rfl⟩
  · intro z hz
    have hnorm : ‖z - (c : ℂ)‖ ≤ N / 2 := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hcl hz
    have hre := (neg_abs_le (z - (c : ℂ)).re).trans' (neg_le_neg
      ((Complex.abs_re_le_norm _).trans hnorm))
    change 0 < z.re
    simp only [Complex.sub_re, Complex.ofReal_re] at hre
    dsimp [c] at hre
    linarith

private theorem measurable_entry_fiber {M : ℕ} {S : Set ℂ} {f : ℂ → ℂ}
    {D : Fin M → Set ℂ} {T : Fin M → ℕ} (hS : MeasurableSet S)
    (hf : Continuous f) (hD : ∀ i, IsOpen (D i)) (a : ℕ × Fin M) :
    MeasurableSet {x ∈ S | selectCompetitionEntry f D T x = some a} := by
  classical
  let hit (b : ℕ × Fin M) := (f^[b.1]) ⁻¹' (D b.2)
  have hm (b : ℕ × Fin M) : MeasurableSet (hit b) :=
    ((hD b.2).preimage (hf.iterate b.1)).measurableSet
  let preceding (b : ℕ × Fin M) :=
    if competitionEntryKey T b < competitionEntryKey T a then (hit b)ᶜ else univ
  have hp (b : ℕ × Fin M) : MeasurableSet (preceding b) := by
    unfold preceding
    split
    · exact (hm b).compl
    · exact MeasurableSet.univ
  convert (hS.inter (hm a)).inter (MeasurableSet.iInter hp) using 1
  ext x
  change (x ∈ S ∧ selectCompetitionEntry f D T x = some a) ↔ _
  rw [YeChenExp.selectCompetitionEntry_eq_some]
  constructor
  · rintro ⟨hx, ha, hmin⟩
    refine ⟨⟨hx, ha⟩, mem_iInter.mpr fun b => ?_⟩
    by_cases hb : competitionEntryKey T b < competitionEntryKey T a
    · simpa only [preceding, ite_eq_left hb, mem_compl_iff] using
        fun h : x ∈ hit b => (not_le_of_gt hb) (hmin b h)
    · simp [preceding, hb]
  · rintro ⟨⟨hx, ha⟩, hall⟩
    refine ⟨hx, ha, fun b hb => le_of_not_gt fun hlt => ?_⟩
    have h := mem_iInter.mp hall b
    simp only [preceding, ite_eq_left hlt, mem_compl_iff] at h
    exact h hb

/-- The logarithmic lift has positive depth parameter. A zero parameter
would make the entry constant on the segment, hence also the return. -/
private def chartOfEntry {N : ℝ} {H D : Set ℂ} {f φ ψ J : ℂ → ℂ}
    {x : ℂ} {k T : ℕ} (hN : 1 < N)
    (hH : StretchNeighborhood H) (hseg : Complex.ofReal '' Icc (1 : ℝ) N ⊆ H)
    (hφ : D12Complex.BiholomorphicPair D unitDisk φ ψ)
    (hx : (f^[k]) x ∈ D) (hJ1 : J 1 = x) (hJ : Base.UnivalentOn H J)
    (heq : EqOn ((f^[k]) ∘ J) (Specs.YeChenExp.CDepthDef.depthLogChart φ ψ ((f^[k]) x)) H)
    (hret : Base.UnivalentOn H ((f^[k + T]) ∘ J)) :
    CLiftChart N ((f^[k]) ⁻¹' D) (φ ∘ (f^[k])) x := by
  let z := (f^[k]) x
  have hδne : Specs.YeChenExp.CDepthDef.depthDelta φ z ≠ 0 := by
    intro hδ
    have hNm : (N : ℂ) ∈ H := hseg ⟨N, right_mem_Icc.mpr hN.le, rfl⟩
    have hsame : (f^[k]) (J 1) = (f^[k]) (J (N : ℂ)) := by
      rw [show (f^[k]) (J 1) = _ from heq hH.2.1,
        show (f^[k]) (J (N : ℂ)) = _ from heq hNm]
      simp only [Specs.YeChenExp.CDepthDef.depthLogChart, show Specs.YeChenExp.CDepthDef.depthDelta φ ((f^[k]) x) = 0 from hδ,
        Complex.ofReal_zero, zero_mul]
    have h1N : (1 : ℂ) = (N : ℂ) := hret.2 hH.2.1 hNm (by
      simp only [comp_apply, Nat.add_comm k T, iterate_add_apply, hsame])
    exact hN.ne' (by simpa using congrArg Complex.re h1N.symm)
  have hrlt : Specs.YeChenExp.CDepthDef.depthRadius φ z < 1 := mem_ball_zero_iff.mp (hφ.2.2.1 hx)
  have hrpos : 0 < Specs.YeChenExp.CDepthDef.depthRadius φ z := by
    by_contra! h
    have hz : Specs.YeChenExp.CDepthDef.depthRadius φ z = 0 :=
      le_antisymm h (norm_nonneg (φ z))
    exact hδne (by rw [Specs.YeChenExp.CDepthDef.depthDelta, hz, Real.log_zero, neg_zero])
  have hδ : 0 < Specs.YeChenExp.CDepthDef.depthDelta φ z := neg_pos.mpr (Real.log_neg hrpos hrlt)
  let u (v : ℂ) := Complex.exp ((Specs.YeChenExp.CDepthDef.depthAngle φ z : ℂ) * Complex.I - (Specs.YeChenExp.CDepthDef.depthDelta φ z : ℂ) * v)
  have hcoord (v) (hv : v ∈ H) : u v ∈ unitDisk := by
    have hvpos : 0 < v.re := hH.2.2.2 (subset_closure hv)
    change u v ∈ Metric.ball (0 : ℂ) 1
    rw [mem_ball_zero_iff]
    dsimp only [u]
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    simpa [Complex.sub_re, Complex.mul_re] using neg_neg_of_pos (mul_pos hδ hvpos)
  refine
    { θ := Specs.YeChenExp.CDepthDef.depthAngle φ z
      δ := Specs.YeChenExp.CDepthDef.depthDelta φ z
      δ_pos := hδ
      domain := H
      J := J
      segment_subset := hseg
      univalent := hJ
      mapsTo := ?_
      at_one := hJ1
      lift_eq := ?_ }
  · intro v hv
    change (f^[k]) (J v) ∈ D
    rw [show (f^[k]) (J v) = _ from heq hv]
    exact hφ.2.2.2.1 (hcoord v hv)
  · intro v hv
    change φ ((f^[k]) (J v)) = _
    rw [show (f^[k]) (J v) = _ from heq hv]
    change φ (ψ (u v)) = _
    rw [hφ.2.2.2.2.2 (hcoord v hv)]
    simp only [u, mul_comm Complex.I]

private theorem area_of_charts {N ε : ℝ} {L : Type} [Countable L]
    (d : CLiftData N L) (P : ℂ → ℂ → ℂ) (B : Set ℂ)
    (hB : range (endpoint d) ⊆ B) (hBm : NullMeasurableSet B planeArea)
    (hlabel : ∀ x y : d.A, endpoint d x = endpoint d y → d.label x = d.label y)
    (hJac : ∀ x : d.A, Base.Jac (P x) x =
        N * ‖deriv (d.chart x).J (N : ℂ) / deriv (d.chart x).J 1‖ ^ 2)
    (herr : ∀ x : d.A, |Base.Jac (P x) x - N| < ε) :
    NullMeasurableSet (range (endpoint d)) planeArea ∧
    ENNReal.ofReal (N - ε) * planeArea d.A ≤ planeArea (range (endpoint d)) := by
  classical
  let w := fun x : ℂ => if hx : x ∈ d.A then
      ENNReal.ofReal (‖deriv (d.chart ⟨x, hx⟩).J (N : ℂ) /
        deriv (d.chart ⟨x, hx⟩).J 1‖ ^ 2) else 0
  have hm := (YeChenExp.CLiftData.lift_area d B hlabel hB hBm).2.2.1
  have hb := (YeChenExp.CLiftData.lift_area d (range (endpoint d)) hlabel Subset.rfl hm).2.2.2.2
  exact ⟨hm, by
    calc
      ENNReal.ofReal (N - ε) * planeArea d.A =
          ∫⁻ _ in d.A, ENNReal.ofReal (N - ε) ∂planeArea := by rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ x in d.A, ENNReal.ofReal N * w x ∂planeArea := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem₀ d.measurable_A] with x hx
        rw [show w x = _ from dite_eq_left hx, ← ENNReal.ofReal_mul (zero_lt_one.trans d.one_lt).le,
          ← hJac ⟨x, hx⟩]
        exact ENNReal.ofReal_le_ofReal (by linarith [(abs_lt.mp (herr ⟨x, hx⟩)).1])
      _ ≤ planeArea (range (endpoint d)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact hb⟩

private theorem disk_area_le (r : ℝ) :
    planeArea (disk 0 r) ≤ ENNReal.ofReal (Real.pi * r ^ 2) := by
  change volume (Metric.ball (0 : ℂ) r) ≤ _
  rw [Complex.volume_ball, ENNReal.ofReal_mul Real.pi_pos.le, mul_comm]
  by_cases hr : 0 ≤ r
  · rw [ENNReal.ofReal_pow hr, ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  · simp [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hr)]

open Specs.YeChenExp.LAreaBound Specs.YeChenExp.LRecoverLabels

set_option maxHeartbeats 1000000 in
theorem _root_.YeChenExp.competitionAreaBound_conditional
    (recover : competitionRecoversLabels_type) : competitionAreaBound_type := by
  classical
  intro c Γ E μ U r α ν V A hreg hΓ hr hE hα hν hA hAt m l f
  obtain ⟨F, δ, W, hS, _, hφ, _, _, _, hcover, hstretch⟩ :=
    recover V hreg hΓ hr hE hα hν hA hAt m
  refine ⟨F, δ, W, ?_⟩
  intro S D φ ψ label R hR N hN
  obtain ⟨J, P, hlift, hlocal, huniform, _, hrecover⟩ := hstretch N hN
  refine ⟨J, hlift, ?_⟩
  let X := fun j x => J j x (N : ℂ)
  have hinside : ∀ᶠ j in l, X j '' S j ⊆ disk 0 (R + 1) := by
    filter_upwards [huniform 1 zero_lt_one] with j hj
    rintro _ ⟨x, hx, rfl⟩
    have hxE : x ∈ E := hx.1.1
    have hnorm : ‖x‖ < R := mem_ball_zero_iff.mp (hR hxE)
    apply mem_ball_zero_iff.mpr
    calc
      ‖X j x‖ = ‖(X j x - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖X j x - x‖ + ‖x‖ := norm_add_le _ _
      _ < R + 1 := by linarith [(hj x hx).1]
  obtain ⟨H, hH, hseg⟩ := stretch_domain hN
  have hf : Differentiable ℂ f := by
    change Differentiable ℂ (fun z => c * Complex.exp z)
    fun_prop
  have hbounds : ∀ ε > (0 : ℝ), ∀ᶠ j in l,
      NullMeasurableSet (X j '' S j) planeArea ∧
      ENNReal.ofReal (N - ε) * (planeArea E / 2) ≤ planeArea (X j '' S j) ∧
      planeArea (X j '' S j) ≤ ENNReal.ofReal (Real.pi * (R + 1) ^ 2) := by
    intro ε hε
    filter_upwards [hφ, hcover, hlift H hH, hlocal, huniform ε hε, hrecover, hinside] with
      j hjφ hjcover hjlift hjlocal hjuniform hjrecover hjinside
    let L := ℕ × Fin (F j.1).M
    have hlabels (x : S j) : ∃ a : L, label j x = some a := hjcover.2 x x.property
    choose a ha using hlabels
    have hpair (i : Fin (F j.1).M) : D12Complex.BiholomorphicPair (D j i) unitDisk (φ j i) (ψ j i) :=
      (hjφ i).2.1
    have hentry (x : S j) : (f^[(a x).1]) x ∈ D j (a x).2 :=
      ((YeChenExp.selectCompetitionEntry_eq_some (x := x.val)).mp (ha x)).1
    let d : CLiftData N L :=
      { one_lt := hN
        A := S j
        measurable_A := (hS j).nullMeasurableSet
        label := a
        measurable_fiber := fun b => by
          have hm := measurable_entry_fiber (T := fun i => (F j.1).T i j.2)
            (hS j) hf.continuous (fun i => (hpair i).1.1) b
          apply MeasurableSet.nullMeasurableSet
          convert hm using 1
          ext x
          change (∃ hx : x ∈ S j, a ⟨x, hx⟩ = b) ↔ x ∈ S j ∧ label j x = some b
          constructor
          · rintro ⟨hx, hl⟩
            exact ⟨hx, (ha ⟨x, hx⟩).trans (congrArg some hl)⟩
          · rintro ⟨hx, hl⟩
            exact ⟨hx, Option.some.inj ((ha ⟨x, hx⟩).symm.trans hl)⟩
        U := fun b => (f^[b.1]) ⁻¹' D j b.2
        G := fun b => φ j b.2 ∘ (f^[b.1])
        holomorphic := fun b => ⟨(hpair b.2).1.1.preimage (hf.iterate b.1).continuous,
          fun x hx => ((hpair b.2).1.2 _ hx).comp x (hf.iterate b.1 x)⟩
        into_disk := fun b x hx => (hpair b.2).2.2.1 hx
        input_mem := hentry
        chart := fun x => by
          obtain ⟨h1, hu, heq, hret⟩ := hjlift x x.property (a x) (ha x)
          exact chartOfEntry hN hH hseg (hpair (a x).2) (hentry x) h1 hu heq hret }
    have hend (x : S j) : endpoint d x = X j x := rfl
    have himage : range (endpoint d) = X j '' S j := by
      rw [show X j '' S j = range (fun x : S j => X j x) from image_eq_range _ _]
      exact congrArg range (funext hend)
    have hdlabel (x y : d.A) (he : endpoint d x = endpoint d y) : d.label x = d.label y := by
      have hxy := (hjrecover x x.property y y.property ((hend x).symm.trans (he.trans (hend y)))).1
      exact Option.some.inj ((ha x).symm.trans (hxy.trans (ha y)))
    have hdJac (x : d.A) : Base.Jac (P j x) x =
        N * ‖deriv (d.chart x).J (N : ℂ) / deriv (d.chart x).J 1‖ ^ 2 :=
      (hjlocal x x.property (a x) (ha x)).2.2.1
    have hdErr (x : d.A) := (hjuniform x x.property).2.1
    have hsub : range (endpoint d) ⊆ disk 0 (R + 1) := himage.symm ▸ hjinside
    obtain ⟨hMeas, hLower⟩ := area_of_charts d (P j) _ hsub
      Metric.isOpen_ball.measurableSet.nullMeasurableSet hdlabel hdJac hdErr
    rw [himage] at hMeas hLower
    exact ⟨hMeas, (mul_le_mul_right hjcover.1 _).trans hLower,
      (measure_mono hjinside).trans (disk_area_le _)⟩
  refine ⟨hinside, hbounds, ?_⟩
  have hreal : Tendsto (fun ε : ℝ => N - ε) (𝓝[>] 0) (𝓝 N) := by
    have hc : Continuous (fun ε : ℝ => N - ε) := by fun_prop
    simpa only [sub_zero] using (hc.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hlim := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hreal)
    (b := planeArea E / 2) (Or.inl ((ENNReal.ofReal_pos.mpr (zero_lt_one.trans hN)).ne'))
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hj : ∀ᶠ j in l, ENNReal.ofReal (N - ε) * (planeArea E / 2) ≤
      ENNReal.ofReal (Real.pi * (R + 1) ^ 2) :=
    (hbounds ε hε).mono fun _ hj => hj.2.1.trans hj.2.2
  have : NeBot (freeFilter V) := V.val.neBot
  have : NeBot (freeFilter U) := U.val.neBot
  have hiter := Filter.eventually_curry_iff.mp hj
  obtain ⟨_, hinner⟩ := hiter.exists
  obtain ⟨_, hbound⟩ := hinner.exists
  exact hbound

end YeChenExp.LAreaBound

theorem _root_.«YeChenExp».«competitionAreaBound» : _root_.«Specs».«YeChenExp».«LAreaBound».«competitionAreaBound_type» :=
  @_root_.«YeChenExp».«competitionAreaBound_conditional» (@_root_.«YeChenExp».«competitionRecoversLabels»)
