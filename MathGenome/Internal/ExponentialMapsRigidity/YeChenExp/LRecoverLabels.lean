import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LRecoverLabels
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L252
import Mathlib.Analysis.Normed.Module.Connected

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L252
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LSelectedStretch
open Filter Function Set
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp
open Limits LCompetition L213 LRecoverLabels

private theorem stretchDomain {N : ℝ} (hN : 1 < N) :
    ∃ R : Set ℂ, StretchNeighborhood R ∧ D12Complex.IsDomain R ∧
      Complex.ofReal '' Icc 1 N ⊆ R := by
  let m := (1 + N) / 2
  let R := Metric.ball (m : ℂ) (N / 2)
  have hsegment : Complex.ofReal '' Icc 1 N ⊆ R := by
    rintro _ ⟨t, ht, rfl⟩
    change dist (t : ℂ) (m : ℂ) < N / 2
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> dsimp [m] <;> linarith [ht.1, ht.2]
  have h1 : (1 : ℂ) ∈ R := by
    simpa only [Complex.ofReal_one] using
      hsegment (mem_image_of_mem Complex.ofReal (left_mem_Icc.mpr hN.le))
  have hclosure : closure R ⊆ Metric.closedBall (m : ℂ) (N / 2) :=
    Metric.closure_ball_subset_closedBall
  refine ⟨R, ⟨Metric.isOpen_ball, h1,
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hclosure, ?_⟩,
    ⟨⟨1, h1⟩, Metric.isOpen_ball, (convex_ball _ _).isPreconnected⟩, hsegment⟩
  intro z hz
  have hdist : ‖z - (m : ℂ)‖ ≤ N / 2 := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hclosure hz
  have hre := neg_abs_le ((z - (m : ℂ)).re)
  have habs := Complex.abs_re_le_norm (z - (m : ℂ))
  simp only [Complex.sub_re, Complex.ofReal_re] at hre habs
  change 0 < z.re
  dsimp [m] at hre habs
  linarith

private theorem selectedEntry {m : ℕ} {f : ℂ → ℂ} {D : Fin m → Set ℂ}
    {T : Fin m → ℕ} {x : ℂ} {a : ℕ × Fin m}
    (h : _root_.«Specs».«YeChenExp».«LCompetition».«selectCompetitionEntry» f D T x = some a) :
    _root_.«Specs».«YeChenExp».«LCompetition».«IsCompetitionEntry» f D T x a := by
  classical
  unfold _root_.«Specs».«YeChenExp».«LCompetition».«selectCompetitionEntry» at h
  split at h
  · rename_i hex
    have e := Option.some.inj h
    exact e ▸ Classical.choose_spec hex
  · contradiction

private theorem entryKeyInjective {m : ℕ} (T : Fin m → ℕ) :
    Injective (_root_.«Specs».«YeChenExp».«LCompetition».«competitionEntryKey» T) := by
  intro a b h
  have he := congrArg ofLex h
  change (a.1 + T a.2, a.2) = (b.1 + T b.2, b.2) at he
  have hi := congrArg Prod.snd he
  have hk := congrArg Prod.fst he
  change a.2 = b.2 at hi
  change a.1 + T a.2 = b.1 + T b.2 at hk
  rw [hi] at hk
  exact Prod.ext (Nat.add_right_cancel hk) hi

private theorem recoverSource {N : ℝ} (hN : 1 < N) {U : Set ℂ}
    {G Jx Jy P : ℂ → ℂ} {x y : ℂ}
    (hx : Jx 1 = x)
    (hlocal : LocalRadialStretch N U G Jy P y)
    (hrev : ReverseRadialRecovery N U G Jx x)
    (hrev' : ReverseRadialRecovery N U G Jy y)
    (heq : Jx (N : ℂ) = Jy (N : ℂ))
    (hcont : ContinuousOn (fun t : ℝ => Jy (t : ℂ)) (Icc 1 N)) : x = y := by
  obtain ⟨W, K, h1, hy, hpair, _, htrace⟩ := hlocal
  have hyW : y ∈ Jy '' W := ⟨1, h1, hy⟩
  have hKy : K y = 1 := hy ▸ hpair.2.2.2.2.1 h1
  have hpath (t : ℝ) (ht : t ∈ Icc 1 N) :
      Jy (t : ℂ) ∈ U ∧ G (Jy (t : ℂ)) = CLiftLocal.radialStretch t (G y) := by
    simpa [hKy, CLiftLocal.horizontalStretch] using (htrace y hyW).2 t ht
  obtain ⟨_, hunique⟩ := hrev
  obtain ⟨hstart', _⟩ := hrev'
  have hGy : G y = CLiftLocal.radialStretch N⁻¹ (G (Jx (N : ℂ))) := by
    simpa only [heq] using hstart'
  have h := hunique (fun t : ℝ => Jy (t : ℂ)) hcont
    (fun t ht => (hpath t ht).1) heq.symm
    (fun t ht => by simpa only [hGy] using (hpath t ht).2)
    1 (left_mem_Icc.mpr hN.le)
  simpa only [Complex.ofReal_one, hx, hy] using h.symm

/-- Conditional derivation of the injective stretch in Section 25.4. -/
theorem competitionRecoversLabels_conditional
    (crossing : L252.competitionCrossingDepth_type)
    (stretch : LSelectedStretch.competitionSelectedStretch_type) :
    competitionRecoversLabels_type := by
  intro c Γ E μ U r α ν V A hreg hΓ hr hE hα hν hA hlim m
  obtain ⟨F, δ, W, hmeas, hsupport, hcoord, hAnn, hSlice, hSection, hS, hStretch⟩ :=
    stretch V hreg hΓ hr hE hα hν hA hlim m
  refine ⟨F, δ, W, hmeas, hsupport, hcoord, hAnn, hSlice, hSection, hS, ?_⟩
  intro N hN
  obtain ⟨J, P, hchart, hlocal, happrox, hdeep⟩ := hStretch N hN
  refine ⟨J, P, hchart, hlocal, happrox, hdeep, ?_⟩
  obtain ⟨R, hR, hdom, hseg⟩ := stretchDomain hN
  have hcharts := hchart R hR
  obtain ⟨K, _, hbound⟩ :=
    crossing V hreg hΓ hr hE hα hν hlim F δ W N R J hN hR hdom hseg
      hAnn hSlice hSection
      (hcharts.mono fun j hj x hx a ha =>
        let hc := hj x hx a ha
        ⟨hc.1, hc.2.1, hc.2.2.2⟩)
  filter_upwards [hS, hcharts, hlocal, hdeep K, hbound] with j hj hchartj hlocalj hdeepj hboundj
  let f := Exp.f c
  let T := fun i : Fin (F j.1).M => (F j.1).T i j.2
  let D := fun i : Fin (F j.1).M => _root_.«Specs».«YeChenExp».«LCompetition».«competitionDisk» (F j.1) i j.2 (W j i)
  let d := fun i : Fin (F j.1).M => _root_.«Specs».«YeChenExp».«LCompetition».«competitionDepth» (F j.1) i j.2 (W j i)
  let label := _root_.«Specs».«YeChenExp».«LCompetition».«competitionLabel» (F j.1) j.2 (W j)
  let endpoint := fun x : ℂ => J j x (N : ℂ)
  have noEarlierCollision
      {x y : ℂ} (hx : x ∈ _root_.«Specs».«YeChenExp».«LCompetition».«competitionSource» (F j.1) (δ j.1) j.2)
      (hy : y ∈ _root_.«Specs».«YeChenExp».«LCompetition».«competitionSource» (F j.1) (δ j.1) j.2)
      {a b : ℕ × Fin (F j.1).M} (ha : label x = some a) (hb : label y = some b)
      (heq : endpoint x = endpoint y) (hlt : _root_.«Specs».«YeChenExp».«LCompetition».«competitionEntryKey» T a < _root_.«Specs».«YeChenExp».«LCompetition».«competitionEntryKey» T b) :
      False := by
    have hmiss : (f^[a.1]) y ∉ D a.2 :=
      fun hm => (not_le_of_gt hlt) ((selectedEntry hb).2 a hm)
    have hend : a.1 + T a.2 ≤ b.1 + T b.2 := by
      rw [_root_.«Specs».«YeChenExp».«LCompetition».«competitionEntryKey», _root_.«Specs».«YeChenExp».«LCompetition».«competitionEntryKey», Prod.Lex.toLex_lt_toLex'] at hlt
      exact hlt.1
    have hdeepx : ENNReal.ofReal K < d a.2 ((f^[a.1]) (endpoint x)) := hdeepj x hx a ha
    rw [heq] at hdeepx
    have hhit : (f^[a.1]) (endpoint y) ∈ D a.2 := by
      by_contra hm
      have hzero : d a.2 ((f^[a.1]) (endpoint y)) = 0 := by
        change CDepthDef.depth (D a.2) _ _ ((f^[a.1]) (endpoint y)) = 0
        simp [CDepthDef.depth, hm]
      rw [hzero] at hdeepx
      exact (not_lt_of_ge zero_le) hdeepx
    exact (not_le_of_gt hdeepx) (hboundj y hy b hb a.1 a.2 hend hmiss hhit)
  intro x hx y hy heq
  obtain ⟨a, ha⟩ := hj.2 x hx
  obtain ⟨b, hb⟩ := hj.2 y hy
  have hab : a = b := by
    rcases lt_trichotomy (_root_.«Specs».«YeChenExp».«LCompetition».«competitionEntryKey» T a) (_root_.«Specs».«YeChenExp».«LCompetition».«competitionEntryKey» T b) with h | h | h
    · exact (noEarlierCollision hx hy ha hb heq h).elim
    · exact entryKeyInjective T h
    · exact (noEarlierCollision hy hx hb ha heq.symm h).elim
  subst b
  refine ⟨ha.trans hb.symm, ?_⟩
  have hxchart := hchartj x hx a ha
  have hychart := hchartj y hy a hb
  have hxlocal := hlocalj x hx a ha
  have hylocal := hlocalj y hy a hb
  apply recoverSource hN hxchart.1 hylocal.1 hxlocal.2.2.2 hylocal.2.2.2 heq
  exact (show ContinuousOn (J j y) R from fun z hz =>
    (hychart.2.1.1.2 z hz).continuousAt.continuousWithinAt).comp
      Complex.continuous_ofReal.continuousOn (fun t ht => hseg (mem_image_of_mem _ ht))

end YeChenExp

theorem _root_.«YeChenExp».«competitionRecoversLabels» : _root_.«Specs».«YeChenExp».«LRecoverLabels».«competitionRecoversLabels_type» :=
  @_root_.«YeChenExp».«competitionRecoversLabels_conditional» (@_root_.«YeChenExp».«competitionCrossingDepth») (@_root_.«YeChenExp».«competitionSelectedStretch»)
