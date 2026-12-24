import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRadialDecay
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MImages
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MarkedLog
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MSingularSet
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRegime
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzle
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NormalUltra
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Schwarz

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRadiusChoice
noncomputable section

open Filter Function Metric Set
open scoped Topology

namespace YeChenExp.MRadialDecay

open D12Complex D12Complex.SphericalLimits
open Specs.YeChenExp.Base
open Specs.YeChenExp.MImages
open Specs.YeChenExp.Scales

private theorem ballDomain (w : ℂ) {R : ℝ} (hR : 0 < R) :
    IsDomain (ball w R) :=
  ⟨⟨w, mem_ball_self hR⟩, isOpen_ball, (convex_ball w R).isPreconnected⟩

private theorem holomorphic_differentiableOn {D : Set ℂ} {f : ℂ → ℂ}
    (hf : HolomorphicOn D f) : DifferentiableOn ℂ f D :=
  fun z hz => (hf.2 z hz).differentiableWithinAt

private theorem compactLimitOn {l : Filter ℕ} {O : ℕ → Set ℂ} {D : Set ℂ}
    {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} (h : HolomorphicConvergesOn l O D f g) :
    TendstoLocallyUniformlyOn f g l D :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact h.1.1).2
    (fun _ hKD hK => (h.2.2 hK hKD).2)

private theorem disk_normal_limit (U : Specs.YeChenExp.Limits.FreeUltrafilter)
    {D : Set ℂ} (hD : IsDomain D) (f : ℕ → ℂ → ℂ)
    (hf : ∀ᶠ n in freeFilter U, HolomorphicOn D (f n) ∧ MapsTo (f n) D unitDisk) :
    ∃ g : ℂ → ℂ, HolomorphicOn D g ∧ MapsTo g D (closedBall 0 1) ∧
      TendstoLocallyUniformlyOn f g (freeFilter U) D := by
  let : NeBot (freeFilter U) := U.1.neBot
  have hh : ∀ᶠ n in freeFilter U, HolomorphicOn D (f n) := hf.mono fun _ hn => hn.1
  obtain ⟨G, hG⟩ := spherical_ultralimit_of_bounded U (fun _ => D) D f hD hh
    (fun K _ hKD => ⟨1, hf.mono fun n hn => ⟨hKD, fun z hz =>
      (mem_ball_zero_iff.mp (hn.2 (hKD hz))).le⟩⟩)
  rcases finite_spherical_ultralimit U (fun _ => D) D f G hD hh hG with hc | hc
  · refine ⟨scalarFinitePart G, hc.2.1, ?_, compactLimitOn hc.2⟩
    intro z hz
    exact isClosed_closedBall.mem_of_tendsto ((compactLimitOn hc.2).tendsto_at hz)
      (hf.mono fun _ hn => ball_subset_closedBall (hn.2 hz))
  · obtain ⟨z, hz⟩ := hD.1
    have hg := (hG {z} (isCompact_singleton) (singleton_subset_iff.mpr hz)).2 (1 / 2)
      (by norm_num)
    obtain ⟨n, hn, hn'⟩ := (hf.and hg).exists
    have hsmall := hn' z (mem_singleton z)
    rw [hc hz] at hsmall
    have hnrm := mem_ball_zero_iff.mp (hn.2 hz)
    have hsq := D12Complex.Chordal.chordal_finite_infty_sq (f n z)
    rw [D12Complex.Chordal.chordal_comm] at hsq
    change Specs.YeChenExp.Base.chordal sphereInfty (sphereFinite (f n z)) < 1 / 2 at hsmall
    rw [← Complex.sq_norm] at hsq
    have hnn := D12Complex.Chordal.chordal_nonneg sphereInfty (sphereFinite (f n z))
    have hl : Specs.YeChenExp.Base.chordal sphereInfty (sphereFinite (f n z)) ^ 2 < 1 / 4 := by
      nlinarith
    have hr : 1 / 2 ≤ 1 / (1 + ‖f n z‖ ^ 2) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith [norm_nonneg (f n z)]
    linarith

private theorem disk_of_interior_value {D : Set ℂ} (hD : IsDomain D) {g : ℂ → ℂ}
    (hg : HolomorphicOn D g) (hclosed : MapsTo g D (closedBall 0 1))
    {w : ℂ} (hw : w ∈ D) (hgw : g w ∈ unitDisk) : MapsTo g D unitDisk := by
  intro z hz
  have hzle := mem_closedBall_zero_iff.mp (hclosed hz)
  apply mem_ball_zero_iff.mpr
  by_contra! hn
  have heq : ‖g z‖ = 1 := le_antisymm hzle hn
  have hm : IsMaxOn (norm ∘ g) D z := isMaxOn_iff.mpr fun y hy => by
    simpa [heq] using mem_closedBall_zero_iff.mp (hclosed hy)
  have hnorm := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn hD.2.2 hD.2.1
    (holomorphic_differentiableOn hg) hz hm hw
  exact (mem_ball_zero_iff.mp hgw).ne (hnorm.trans heq)


open Specs.YeChenExp.CPuzzleDef
open Specs.YeChenExp.MSingularSet (PositiveRational)
open TopologicalSpace

private theorem scaled_mem_ball {r R : ℝ} (hr : 0 < r) (z w : ℂ) :
    (r : ℂ) * z ∈ ball ((r : ℂ) * w) (r * R) ↔ z ∈ ball w R := by
  simp only [mem_ball, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr, mul_lt_mul_iff_right₀ hr]

private theorem avoiding_disk (c : ℂ) (U : Specs.YeChenExp.Limits.FreeUltrafilter)
    (r : ℕ → ℝ) (hr : IsScale U r) (hc : Specs.YeChenExp.Exp.Recurs c)
    {t : ℕ → ℕ} (ht : t ∈ effectiveTimes c U r)
    {w : ℂ} (hw : w ∉ singularCandidateSet c U r) :
    ∃ R > 0, ∀ᶠ n in freeFilter U, ∀ j < t n,
      Specs.YeChenExp.Exp.a c j ∉ ball ((r n : ℂ) * w) (r n * R) := by
  obtain ⟨d, hd, ht⟩ := ht
  obtain ⟨δ, hδ, hδd⟩ := exists_rat_btwn hd
  let δp : PositiveRational := ⟨δ, by exact_mod_cast hδ⟩
  let N := cutoffTime c r (δ : ℝ)
  have hwδ : w ∉ singularSet c U r N := by
    intro hm
    exact hw (mem_insert_of_mem _ (mem_iUnion.2 ⟨δp, hm⟩))
  have hw0 : w ≠ 0 := fun he => hw (he ▸ mem_insert _ _)
  have hclosed : IsClosed (singularSet c U r N) :=
    (singularOrbitLimit c U r N).isCompact.isClosed.preimage continuous_sphereFinite
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp
    ((hclosed.isOpen_compl.inter isClosed_singleton.isOpen_compl).mem_nhds
      (show w ∈ (singularSet c U r N)ᶜ ∩ ({0} : Set ℂ)ᶜ from ⟨hwδ, hw0⟩))
  let K := sphereFinite '' closedBall w (R / 2)
  have hK : IsClosed K := ((isCompact_closedBall _ _).image continuous_sphereFinite).isClosed
  have hdis : (singularOrbitLimit c U r N : Set Specs.YeChenExp.Base.Sphere) ⊆ Kᶜ := by
    rintro u hu ⟨z, hz, rfl⟩
    exact (hsub (closedBall_subset_ball (half_lt_self hR) hz)).1 hu
  have hK' : ∀ᶠ n in freeFilter U, (singularOrbitCompacts c r N n : Set Specs.YeChenExp.Base.Sphere) ⊆ Kᶜ :=
    (tendsto_singularOrbitCompacts c U r N).eventually
      ((NonemptyCompacts.isOpen_subsets_of_isOpen hK.isOpen_compl).mem_nhds hdis)
  refine ⟨R / 2, half_pos hR, ?_⟩
  filter_upwards [ht, hK'] with n htn hn
  have htN : t n ≤ N n := (le_cutoffTime_iff c r (δ : ℝ) n (t n) hc (hr.1 n) hδ).2
    ((ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hδd.le (hr.1 n).le)).trans htn)
  intro j hj hjmem
  let p := Specs.YeChenExp.Exp.a c j / (r n : ℂ)
  have hp : (r n : ℂ) * p = Specs.YeChenExp.Exp.a c j :=
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hr.1 n).ne')
  have hpb : p ∈ ball w (R / 2) := (scaled_mem_ball (hr.1 n) p w).1 (hp ▸ hjmem)
  by_cases hj0 : j = 0
  · subst j
    have hp0 : p = 0 := by simp [p, Specs.YeChenExp.Exp.a]
    exact (hsub (ball_subset_ball (half_le_self hR.le) hpb)).2 hp0
  · have hpo : sphereFinite p ∈ singularOrbitCompacts c r N n :=
      mem_insert_of_mem _ ⟨j, Finset.mem_coe.mpr (Finset.mem_Icc.mpr
        ⟨by omega, hj.le.trans htN⟩), rfl⟩
    exact hn hpo ⟨p, ball_subset_closedBall hpb, rfl⟩

private theorem scaled_disk_misses_boundary {c : ℂ} {Γ : Set ℂ} {m : ℕ}
    {U : Specs.YeChenExp.Limits.FreeUltrafilter} {r : ℕ → ℝ}
    (hr : IsScale U r) (hΓ : PuzzleBoundary c Γ) (hc : Specs.YeChenExp.Exp.Recurs c)
    (w : ℂ) (R : ℝ) :
    ∀ᶠ n in freeFilter U,
      ball ((r n : ℂ) * w) (r n * R) ⊆ (puzzleBoundaryAt c Γ m)ᶜ := by
  have hcont : Continuous (Specs.YeChenExp.Exp.f c) := continuous_const.mul Complex.continuous_exp
  have hopen : IsOpen (puzzleBoundaryAt c Γ m)ᶜ :=
    (hΓ.2.2.1.preimage (hcont.iterate m)).isOpen_compl
  have hzero : (0 : ℂ) ∈ (puzzleBoundaryAt c Γ m)ᶜ :=
    centralOrbitAvoids_of_recurs c Γ hΓ hc m
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hzero)
  have ht : Tendsto (fun n => r n * (R + ‖w‖)) (freeFilter U) (𝓝 0) := by
    simpa using hr.2.mul (tendsto_const_nhds (x := R + ‖w‖))
  filter_upwards [ht.eventually_lt_const hε] with n hn z hz
  apply hεsub
  apply mem_ball_zero_iff.mpr
  have hz' := mem_ball.mp hz
  rw [dist_eq_norm] at hz'
  calc
    ‖z‖ ≤ ‖z - (r n : ℂ) * w‖ + ‖(r n : ℂ) * w‖ := by simpa [add_comm] using norm_le_insert' z ((r n : ℂ) * w)
    _ < r n * (R + ‖w‖) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr.1 n), mul_add]
      linarith
    _ < ε := hn


private theorem tendsto_moving_eval {l : Filter ℕ} {D : Set ℂ}
    {F : ℕ → ℂ → ℂ} {P : ℂ → ℂ} {a : ℕ → ℂ} {w : ℂ}
    (h : TendstoLocallyUniformlyOn F P l D) (hD : IsOpen D) (hw : w ∈ D)
    (hP : ContinuousAt P w) (ha : Tendsto a l (𝓝 w)) :
    Tendsto (fun n => F n (a n)) l (𝓝 (P w)) := by
  obtain ⟨d, hd, hsub⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds hw)
  let K := closedBall w (d / 2)
  have hc : TendstoUniformlyOn F P l K := (tendstoLocallyUniformlyOn_iff_forall_isCompact hD).1 h K
    (closedBall_subset_ball (half_lt_self hd) |>.trans hsub) (isCompact_closedBall _ _)
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [ha.eventually (closedBall_mem_nhds _ (half_pos hd)),
    Metric.tendstoUniformlyOn_iff.mp hc (ε / 2) (half_pos hε),
    Metric.tendsto_nhds.mp (hP.tendsto.comp ha) (ε / 2) (half_pos hε)] with n hn hfn hpn
  have h1 := hfn _ hn
  rw [dist_comm] at h1
  change dist (P (a n)) (P w) < ε / 2 at hpn
  exact (dist_triangle _ (P (a n)) _).trans_lt (by linarith)

private theorem terminal_limit {c : ℂ} {U : Specs.YeChenExp.Limits.FreeUltrafilter}
    {r : ℕ → ℝ} {H : SourceDiskData} {G : ℂ → ℂ}
    (hf : ∀ᶠ n in freeFilter U, HolomorphicOn unitDisk (sourceImage c r H n 0))
    (hG : IsSourceImageLimit c U r H (fun _ => 0) (sphereFinite ∘ G)) :
    HolomorphicOn unitDisk G ∧
      TendstoLocallyUniformlyOn (fun n => sourceImage c r H n 0) G (freeFilter U) unitDisk := by
  have hcompact : Specs.YeChenExp.NormalUltra.SphericalCompactConvergesOn (freeFilter U)
      (fun _ => unitDisk) unitDisk (fun n => sphereFinite ∘ sourceImage c r H n 0)
      (sphereFinite ∘ G) :=
    fun K hK hKD => ⟨Eventually.of_forall fun _ => hKD, hG.2 K hK hKD⟩
  have he : EqOn (scalarFinitePart (sphereFinite ∘ G)) G unitDisk := by
    intro z hz
    simp [scalarFinitePart, finiteCoordinate_sphereFinite]
  rcases finite_spherical_ultralimit U _ _ _ _ (ballDomain 0 zero_lt_one) hf hcompact with h | h
  · exact ⟨⟨h.2.1.1, fun z hz => (h.2.1.2 z hz).congr_of_eventuallyEq
        ((h.2.1.1.eventually_mem hz).mono fun y hy => (he hy).symm)⟩,
      (compactLimitOn h.2).congr_right he⟩
  · exact (OnePoint.coe_ne_infty (G 0) (h (mem_ball_self zero_lt_one))).elim

/-- Continue the inverse marked at the anchor, then put its image in the lag chart. -/
private theorem marked_factor_at_index {c : ℂ} {Γ : Set ℂ} {m n t : ℕ}
    {r : ℕ → ℝ} {H : SourceDiskData} (hr : 0 < r n) (hc : c ≠ 0)
    (ht : t ≤ H.q n) (hadm : PuzzleAdmissible c Γ (H.x n) (H.q n) m)
    (hq : Specs.YeChenExp.CHeightDef.IsLagRiemannPair c Γ (H.x n) (H.q n) m (H.q n)
      (H.chart n (H.q n)) (H.invChart n (H.q n)))
    (hp : Specs.YeChenExp.CHeightDef.IsLagRiemannPair c Γ (H.x n) (H.q n) m t
      (H.chart n t) (H.invChart n t))
    {w z₁ : ℂ} {R d : ℝ} (hR : 0 < R) (hd : 0 < d)
    (hz₁ : z₁ ∈ unitDisk) (hsub : ball z₁ d ⊆ unitDisk)
    (hg : MapsTo (sourceImage c r H n 0) (ball z₁ d) (ball w R))
    (havoid : ∀ j < t, Specs.YeChenExp.Exp.a c j ∉ ball ((r n : ℂ) * w) (r n * R))
    (hb : ball ((r n : ℂ) * w) (r n * R) ⊆ (puzzleBoundaryAt c Γ m)ᶜ) :
    ∃ P : ℂ → ℂ, HolomorphicOn (ball w R) P ∧ MapsTo P (ball w R) unitDisk ∧
      EqOn (sourceTransition c H n t) (P ∘ sourceImage c r H n 0) (ball z₁ d) := by
  let k : ℂ := r n
  let g := sourceImage c r H n 0
  let x := fun z => (Specs.YeChenExp.Exp.f c)^[H.q n - t] (H.chart n (H.q n) z)
  let B := ball (k * w) (r n * R)
  let A := lagPiece c Γ (H.x n) (H.q n) m t
  have hk : k ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hmul (z : ℂ) : z ∈ ball w R → k * z ∈ B := (scaled_mem_ball hr z w).2
  have hproj (z : ℂ) : (Specs.YeChenExp.Exp.f c)^[t] (x z) = k * g z := by
    change (Specs.YeChenExp.Exp.f c)^[t]
        ((Specs.YeChenExp.Exp.f c)^[H.q n - t] (H.chart n (H.q n) z)) =
      k * ((Specs.YeChenExp.Exp.f c)^[H.q n - 0] (H.chart n (H.q n) z) / k)
    rw [← iterate_add_apply, Nat.add_sub_of_le ht, Nat.sub_zero, mul_div_cancel₀ _ hk]
  have hmark : k * g z₁ ∈ B := hmul _ (hg (mem_ball_self hd))
  let : ContractibleSpace B := Metric.contractibleSpace_ball (mul_pos hr hR)
  obtain ⟨J, ⟨_, hJmark, ⟨hJ, _⟩, hJproj⟩, _, _⟩ :=
    MarkedLog.exists_markedInverseBranch hc (ballDomain _ (mul_pos hr hR))
      (inferInstance : SimplyConnectedSpace B) havoid hmark (hproj z₁)
  have hsource : MapsTo x unitDisk A := by
    have hdefined := hadm (H.q n) le_rfl
    change PuzzlePieceDefined c Γ (m + H.q n) (lagPoint c (H.x n) (H.q n) (H.q n)) at hdefined
    rw [show m + H.q n = m + t + (H.q n - t) by omega] at hdefined
    have hmaps := puzzlePiece_mapsTo hdefined
    change MapsTo ((Specs.YeChenExp.Exp.f c)^[H.q n - t])
      (puzzlePiece c Γ (m + t + (H.q n - t))
        (lagPoint c (H.x n) (H.q n) (H.q n))) _ at hmaps
    rw [show m + t + (H.q n - t) = m + H.q n by omega] at hmaps
    have hmark' : (Specs.YeChenExp.Exp.f c)^[H.q n - t]
        (lagPoint c (H.x n) (H.q n) (H.q n)) = lagPoint c (H.x n) (H.q n) t := by
      simp [Specs.YeChenExp.CPuzzleDef.lagPoint]
    change MapsTo ((Specs.YeChenExp.Exp.f c)^[H.q n - t]) _
      (puzzlePiece c Γ (m + t) ((Specs.YeChenExp.Exp.f c)^[H.q n - t]
        (lagPoint c (H.x n) (H.q n) (H.q n)))) at hmaps
    rw [hmark'] at hmaps
    exact hmaps.comp hq.1.2.2.1
  have hJcont : ContinuousOn J B := (holomorphic_differentiableOn hJ).continuousOn
  have hJA : MapsTo J B A := by
    have hconn := (convex_ball (k * w) (r n * R)).isPreconnected.image J hJcont
    have hsubJ : J '' B ⊆ (puzzleBoundaryAt c Γ (m + t))ᶜ := by
      rintro _ ⟨v, hv, rfl⟩
      change (Specs.YeChenExp.Exp.f c)^[m + t] (J v) ∉ Γ
      rw [iterate_add_apply, show (Specs.YeChenExp.Exp.f c)^[t] (J v) = v from hJproj hv]
      exact hb hv
    have hmem : x z₁ ∈ J '' B := ⟨_, hmark, hJmark⟩
    have hcomp := hconn.subset_connectedComponentIn hmem hsubJ
    intro v hv
    have hz := hsource hz₁
    change J v ∈ connectedComponentIn (puzzleBoundaryAt c Γ (m + t))ᶜ
      (lagPoint c (H.x n) (H.q n) t)
    rw [connectedComponentIn_eq hz]
    exact hcomp ⟨v, hv, rfl⟩
  let P := H.invChart n t ∘ J ∘ (fun z => k * z)
  have hP : HolomorphicOn (ball w R) P := by
    refine ⟨isOpen_ball, fun z hz => ?_⟩
    exact (hp.1.2.1.2 _ (hJA (hmul z hz))).comp z
      ((hJ.2 _ (hmul z hz)).comp z ((differentiableAt_const k).mul differentiableAt_id))
  refine ⟨P, hP, fun z hz => hp.1.2.2.2.1 (hJA (hmul z hz)), ?_⟩
  have hgd : DifferentiableOn ℂ g unitDisk := by
    intro z hz
    exact (((Complex.differentiable_exp.const_mul c : Differentiable ℂ
      (Specs.YeChenExp.Exp.f c)).iterate _) _ |>.comp z (hq.1.1.2 z hz)
      |>.div_const k).differentiableWithinAt
  have hxcont : ContinuousOn x (ball z₁ d) :=
    (((continuous_const.mul Complex.continuous_exp : Continuous (Specs.YeChenExp.Exp.f c)).iterate _).comp_continuousOn
      (holomorphic_differentiableOn hq.1.1).continuousOn).mono hsub
  have hJg : MapsTo (fun z => k * g z) (ball z₁ d) B := fun z hz => hmul _ (hg hz)
  have he : EqOn x (fun z => J (k * g z)) (ball z₁ d) :=
    MarkedLog.iterate_lifts_eqOn hc t (convex_ball z₁ d).isPreconnected (mem_ball_self hd)
      hxcont (hJcont.comp (continuousOn_const.mul (hgd.continuousOn.mono hsub)) hJg)
      (fun z hz => (hproj z).trans (hJproj (hJg hz)).symm) hJmark.symm
  intro z hz
  change H.invChart n t (x z) = H.invChart n t (J (k * g z))
  rw [he hz]


private theorem anchor_ball {l : Filter ℕ} {g : ℕ → ℂ → ℂ} {G : ℂ → ℂ}
    {w z₁ : ℂ} {R : ℝ} (hz : z₁ ∈ unitDisk) (hG : HolomorphicOn unitDisk G)
    (h : TendstoLocallyUniformlyOn g G l unitDisk) (hw : G z₁ ∈ ball w R) :
    ∃ d > 0, ball z₁ d ⊆ unitDisk ∧ MapsTo G (ball z₁ d) (ball w R) ∧
      ∀ᶠ n in l, MapsTo (g n) (ball z₁ d) (ball w R) := by
  obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hw)
  have hn : {z | G z ∈ ball (G z₁) (ε / 2)} ∩ unitDisk ∈ 𝓝 z₁ := by
    exact inter_mem ((hG.2 _ hz).continuousAt (ball_mem_nhds _ (half_pos hε)))
      (isOpen_ball.mem_nhds hz)
  obtain ⟨d₀, hd₀, hdsub⟩ := Metric.mem_nhds_iff.mp hn
  let d := d₀ / 2
  have hd : 0 < d := half_pos hd₀
  have hK : closedBall z₁ d ⊆ ball z₁ d₀ := closedBall_subset_ball (half_lt_self hd₀)
  have hKD : closedBall z₁ d ⊆ unitDisk := fun z hz => (hdsub (hK hz)).2
  refine ⟨d, hd, ball_subset_closedBall.trans hKD, ?_, ?_⟩
  · intro z hz
    exact hs (ball_subset_ball (half_le_self hε.le) (hdsub (hK (ball_subset_closedBall hz))).1)
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 h _ hKD
    (isCompact_closedBall _ _)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu (ε / 2) (half_pos hε)]
    with n hu z hz
  apply hs
  have h1 := hu z (ball_subset_closedBall hz)
  rw [dist_comm] at h1
  have h2 := mem_ball.mp (hdsub (hK (ball_subset_closedBall hz))).1
  exact mem_ball.mpr ((dist_triangle _ (G z) _).trans_lt (by linarith))

private theorem radial_factor_germ {l : Filter ℕ} [l.NeBot]
    {g ψ P : ℕ → ℂ → ℂ} {G Ψ : ℂ → ℂ} {w ξ : ℂ} {R b : ℝ}
    (hR : 0 < R) (hb : b < 1) (hG : HolomorphicOn unitDisk G)
    (hΨ : HolomorphicOn unitDisk Ψ) (hΨm : MapsTo Ψ unitDisk unitDisk)
    (hg : TendstoLocallyUniformlyOn g G l unitDisk)
    (hψ : TendstoLocallyUniformlyOn ψ Ψ l unitDisk)
    (hf : ∀ ρ ∈ Ioo b 1, (ρ : ℂ) * ξ ∈ unitDisk ∧ G ((ρ : ℂ) * ξ) ∈ ball w R)
    {ρ₁ : ℝ} (hρ₁ : ρ₁ ∈ Ioo b 1) {d : ℝ} (hd : 0 < d)
    (hsub : ball ((ρ₁ : ℂ) * ξ) d ⊆ unitDisk)
    (hGsub : MapsTo G (ball ((ρ₁ : ℂ) * ξ) d) (ball w R))
    (hP : ∀ᶠ n in l, EqOn (ψ n) (P n ∘ g n) (ball ((ρ₁ : ℂ) * ξ) d))
    {P₀ : ℂ → ℂ} (hP₀ : HolomorphicOn (ball w R) P₀)
    (hPm : MapsTo P₀ (ball w R) (closedBall 0 1))
    (hPlim : TendstoLocallyUniformlyOn P P₀ l (ball w R)) :
    MapsTo P₀ (ball w R) unitDisk ∧
      ∀ᶠ (ρ : ℝ) in 𝓝[<] 1, G ((ρ : ℂ) * ξ) ∈ ball w R ∧
        Ψ =ᶠ[𝓝 ((ρ : ℂ) * ξ)] P₀ ∘ G := by
  let z₁ := (ρ₁ : ℂ) * ξ
  have he : EqOn Ψ (P₀ ∘ G) (ball z₁ d) := by
    intro z hz
    exact tendsto_nhds_unique (hψ.tendsto_at (hsub hz))
      ((tendsto_moving_eval hPlim isOpen_ball (hGsub hz) (hP₀.2 _ (hGsub hz)).continuousAt
        (hg.tendsto_at (hsub hz))).congr' (hP.mono fun n hn => (hn hz).symm))
  have hm₁ : P₀ (G z₁) ∈ unitDisk := by
    have h := he (mem_ball_self hd)
    change Ψ z₁ = P₀ (G z₁) at h
    rw [← h]
    exact hΨm (hf ρ₁ hρ₁).1
  have hPinside := disk_of_interior_value (ballDomain w hR) hP₀ hPm (hf ρ₁ hρ₁).2 hm₁
  refine ⟨hPinside, ?_⟩
  let V := unitDisk ∩ G ⁻¹' ball w R
  let C := connectedComponentIn V z₁
  have hVo : IsOpen V := (holomorphic_differentiableOn hG).continuousOn.isOpen_inter_preimage
    isOpen_ball isOpen_ball
  have hCo : IsOpen C := hVo.connectedComponentIn
  have hCV : C ⊆ V := connectedComponentIn_subset _ _
  have hCtail : (fun ρ : ℝ => (ρ : ℂ) * ξ) '' Ioo b 1 ⊆ C :=
    ((convex_Ioo b 1).isPreconnected.image _
      (Complex.continuous_ofReal.mul continuous_const).continuousOn).subset_connectedComponentIn
      ⟨ρ₁, hρ₁, rfl⟩ (by rintro _ ⟨ρ, hρ, rfl⟩; exact hf ρ hρ)
  have hce : EqOn Ψ (P₀ ∘ G) C := by
    apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (fun z hz => ((holomorphic_differentiableOn hΨ).analyticOnNhd isOpen_ball) z (hCV hz).1)
      (fun z hz => ((holomorphic_differentiableOn hP₀).analyticOnNhd isOpen_ball)
        (G z) (hCV hz).2 |>.comp (((holomorphic_differentiableOn hG).analyticOnNhd isOpen_ball)
          z (hCV hz).1))
      isPreconnected_connectedComponentIn (hCtail ⟨ρ₁, hρ₁, rfl⟩)
    exact (show ∀ᶠ z in 𝓝 z₁, z ∈ ball z₁ d from ball_mem_nhds z₁ hd).mono fun z hz => he hz
  filter_upwards [Ioo_mem_nhdsLT hb] with ρ hρ
  have hm : ∀ᶠ z in 𝓝 ((ρ : ℂ) * ξ), z ∈ C := hCo.mem_nhds (hCtail ⟨ρ, hρ, rfl⟩)
  exact ⟨(hf ρ hρ).2, hm.mono fun z hz => hce hz⟩

private theorem center_lt_of_radial_interior {Ψ : ℂ → ℂ} {ξ v : ℂ}
    (hΨ : HolomorphicOn unitDisk Ψ) (hm : MapsTo Ψ unitDisk unitDisk)
    (h0 : Ψ 0 = 0) (hξ : ‖ξ‖ = 1) (hv : v ∈ unitDisk)
    (hmrad : ∀ᶠ (ρ : ℝ) in 𝓝[<] 1, (ρ : ℂ) * ξ ∈ unitDisk)
    (ht : Tendsto (fun ρ : ℝ => Ψ ((ρ : ℂ) * ξ)) (𝓝[<] 1) (𝓝 v)) :
    ‖deriv Ψ 0‖ < 1 := by
  have hmap : MapsTo Ψ (ball 0 1) (closedBall (Ψ 0) 1) := by
    rw [h0]
    exact fun x hx => ball_subset_closedBall (hm hx)
  have hd := holomorphic_differentiableOn hΨ
  have hle := Complex.norm_deriv_le_one_of_mapsTo_ball hd hmap (by norm_num)
  by_contra! hge
  have he : ‖dslope Ψ 0 0‖ = 1 / 1 := by simp [le_antisymm hle hge]
  have hrot := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hd hmap
    (mem_ball_self zero_lt_one) he
  have hnorm : (fun ρ : ℝ => ‖Ψ ((ρ : ℂ) * ξ)‖) =ᶠ[𝓝[<] 1] (fun ρ => ρ) := by
    filter_upwards [hmrad, Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from zero_lt_one)] with ρ hρ hρ'
    simp only [hrot hρ, h0, zero_add, sub_zero, norm_smul, norm_mul, hξ, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hρ'.1, show ‖dslope Ψ 0 0‖ = 1 by simpa using he, mul_one]
  have ht1 : Tendsto (fun ρ : ℝ => ρ) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  exact (mem_ball_zero_iff.mp hv).ne (tendsto_nhds_unique ht.norm (ht1.congr' hnorm.symm))


private theorem transition_limit_formula {c : ℂ} {H : SourceDiskData}
    {U : Specs.YeChenExp.Limits.FreeUltrafilter} {t : ℕ → ℕ} {Ψ : ℂ → ℂ}
    (hd : ∀ᶠ n in freeFilter U, HolomorphicOn unitDisk (sourceTransition c H n (t n)))
    (hm : MapsTo Ψ unitDisk unitDisk)
    (h : TendstoLocallyUniformlyOn (fun n => sourceTransition c H n (t n)) Ψ
      (freeFilter U) unitDisk) {z : ℂ} (hz : z ∈ unitDisk) :
    sourceHyperbolicDerivLimit c U H t z =
      (1 - ‖z‖ ^ 2) * ‖deriv Ψ z‖ / (1 - ‖Ψ z‖ ^ 2) := by
  let : NeBot (freeFilter U) := U.1.neBot
  have hds := (h.deriv (hd.mono fun _ hn => holomorphic_differentiableOn hn)
    isOpen_ball).tendsto_at hz
  have hvs := h.tendsto_at hz
  have hden : 1 - ‖Ψ z‖ ^ 2 ≠ 0 := by
    have hv := mem_ball_zero_iff.mp (hm hz)
    nlinarith [norm_nonneg (Ψ z)]
  exact (((tendsto_const_nhds (x := 1 - ‖z‖ ^ 2)).mul hds.norm).div
    ((tendsto_const_nhds (x := (1 : ℝ))).sub (hvs.norm.pow 2)) hden).limUnder_eq

private theorem radial_derivative_decay {G Ψ P : ℂ → ℂ} {w ξ : ℂ} {R : ℝ}
    (hξ : ‖ξ‖ = 1) (hR : 0 < R)
    (hG : HolomorphicOn unitDisk G) (hP : HolomorphicOn (ball w R) P)
    (hPm : MapsTo P (ball w R) unitDisk)
    (hr : ∀ᶠ (ρ : ℝ) in 𝓝[<] 1, (ρ : ℂ) * ξ ∈ unitDisk)
    (hv : Tendsto (fun ρ : ℝ => G ((ρ : ℂ) * ξ)) (𝓝[<] 1) (𝓝 w))
    (hd : Tendsto (fun ρ : ℝ => (1 - ρ) * ‖deriv G ((ρ : ℂ) * ξ)‖)
      (𝓝[<] 1) (𝓝 0))
    (he : ∀ᶠ (ρ : ℝ) in 𝓝[<] 1, G ((ρ : ℂ) * ξ) ∈ ball w R ∧
      Ψ =ᶠ[𝓝 ((ρ : ℂ) * ξ)] P ∘ G) :
    Tendsto (fun ρ : ℝ => Ψ ((ρ : ℂ) * ξ)) (𝓝[<] 1) (𝓝 (P w)) ∧
    Tendsto (fun ρ : ℝ => (1 - ‖(ρ : ℂ) * ξ‖ ^ 2) * ‖deriv Ψ ((ρ : ℂ) * ξ)‖ /
      (1 - ‖Ψ ((ρ : ℂ) * ξ)‖ ^ 2)) (𝓝[<] 1) (𝓝 0) := by
  have hw := mem_ball_self hR (x := w)
  have hval : Tendsto (fun ρ : ℝ => Ψ ((ρ : ℂ) * ξ)) (𝓝[<] 1) (𝓝 (P w)) :=
    ((hP.2 w hw).continuousAt.tendsto.comp hv).congr'
      (he.mono fun ρ hρ => hρ.2.eq_of_nhds.symm)
  refine ⟨hval, ?_⟩
  have hP' := ((holomorphic_differentiableOn hP).analyticOnNhd isOpen_ball w hw).deriv
  have hlim := (hP'.continuousAt.tendsto.comp hv).norm
  have hρ : Tendsto (fun ρ : ℝ => ρ) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hnum := (((tendsto_const_nhds (x := (1 : ℝ))).add hρ).mul hlim).mul hd
  have hden : 1 - ‖P w‖ ^ 2 ≠ 0 := by
    have h := mem_ball_zero_iff.mp (hPm hw)
    nlinarith [norm_nonneg (P w)]
  have hlim' := hnum.div ((tendsto_const_nhds (x := (1 : ℝ))).sub (hval.norm.pow 2)) hden
  simp only [mul_zero, zero_div] at hlim'
  apply hlim'.congr'
  filter_upwards [hr, he, Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with ρ hρd hρe hρpos
  have hder := hρe.2.deriv_eq
  rw [deriv_comp _ (hP.2 _ hρe.1) (hG.2 _ hρd)] at hder
  change ((1 + ρ) * ‖deriv P (G ((ρ : ℂ) * ξ))‖ *
    ((1 - ρ) * ‖deriv G ((ρ : ℂ) * ξ)‖)) / (1 - ‖Ψ ((ρ : ℂ) * ξ)‖ ^ 2) =
      (1 - ‖(ρ : ℂ) * ξ‖ ^ 2) * ‖deriv Ψ ((ρ : ℂ) * ξ)‖ / _
  rw [hder, norm_mul, hξ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρpos.1, mul_one,
    norm_mul]
  ring

private theorem choose_eventual_family {l : Filter ℕ} {A : Type*} [Nonempty A]
    {p : ℕ → A → Prop} (h : ∀ᶠ n in l, ∃ a, p n a) :
    ∃ f : ℕ → A, ∀ᶠ n in l, p n (f n) := by
  classical
  have hx (n : ℕ) : ∃ a, (∃ b, p n b) → p n a := by
    by_cases hn : ∃ b, p n b
    · obtain ⟨a, ha⟩ := hn
      exact ⟨a, fun _ => ha⟩
    · exact ⟨Classical.arbitrary A, fun hh => (hn hh).elim⟩
  choose f hf using hx
  exact ⟨f, h.mono fun n hn => hf n hn⟩

open Specs.YeChenExp.MCap
open Specs.YeChenExp.MCapEnergy
open Specs.YeChenExp.MRadiusChoice
open Specs.YeChenExp.MRadialDecay

private theorem positive_lag_decay {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ}
    {U : Specs.YeChenExp.Limits.FreeUltrafilter} {r : ℕ → ℝ} {m : ℕ}
    {H : SourceDiskData} {G : ℂ → ℂ} {ρ₀ : ℝ} {ξ w : ℂ}
    (hH : IsSourceDiskHistory c μ Γ U r m H)
    (hG : HolomorphicOn unitDisk G)
    (hg : TendstoLocallyUniformlyOn (fun n => sourceImage c r H n 0) G
      (freeFilter U) unitDisk)
    (hρ : ρ₀ < 1) (hξ : ‖ξ‖ = 1)
    (hsect : ∀ ρ ∈ Ico ρ₀ 1, (ρ : ℂ) * ξ ∈ unitDisk)
    (hw : w ∉ singularCandidateSet c U r)
    (hv : Tendsto (fun ρ : ℝ => G ((ρ : ℂ) * ξ)) (𝓝[<] 1) (𝓝 w))
    (hd : Tendsto (fun ρ : ℝ => (1 - ρ) * ‖deriv G ((ρ : ℂ) * ξ)‖)
      (𝓝[<] 1) (𝓝 0))
    (t : ℕ → ℕ) (ht : t ∈ effectiveTimes c U r)
    (htq : ∀ᶠ n in freeFilter U, 1 ≤ t n ∧ t n ≤ H.q n) :
    ∃ Ψ : ℂ → ℂ, HolomorphicOn unitDisk Ψ ∧ MapsTo Ψ unitDisk unitDisk ∧ Ψ 0 = 0 ∧
      TendstoLocallyUniformlyOn (fun n => sourceTransition c H n (t n))
        Ψ (freeFilter U) unitDisk ∧
      (∃ R > 0, ∃ P : ℂ → ℂ, HolomorphicOn (disk w R) P ∧ MapsTo P (disk w R) unitDisk ∧
        ∀ᶠ (ρ : ℝ) in 𝓝[<] 1, G ((ρ : ℂ) * ξ) ∈ disk w R ∧
          Ψ =ᶠ[𝓝 ((ρ : ℂ) * ξ)] P ∘ G) ∧
      (∀ z ∈ unitDisk, sourceHyperbolicDerivLimit c U H t z =
        (1 - ‖z‖ ^ 2) * ‖deriv Ψ z‖ / (1 - ‖Ψ z‖ ^ 2)) ∧
      Tendsto (fun ρ : ℝ => sourceHyperbolicDerivLimit c U H t ((ρ : ℂ) * ξ))
        (𝓝[<] 1) (𝓝 0) ∧
      sourceHyperbolicDerivLimit c U H t 0 < 1 := by
  let : NeBot (freeFilter U) := U.1.neBot
  obtain ⟨hrecur, hΓ, hr, hdata, _⟩ := hH
  have hψ : ∀ᶠ n in freeFilter U, HolomorphicOn unitDisk (sourceTransition c H n (t n)) ∧
      MapsTo (sourceTransition c H n (t n)) unitDisk unitDisk ∧
      sourceTransition c H n (t n) 0 = 0 := by
    filter_upwards [htq, hdata] with n hn hn'
    exact sourceTransition_on_disk c Γ m H n (t n) hn.2 hn'.2.1
      (hn'.2.2 _ le_rfl) (hn'.2.2 _ hn.2)
  obtain ⟨Ψ, hΨ, hΨc, hΨlim⟩ := disk_normal_limit U (ballDomain 0 zero_lt_one)
    (fun n => sourceTransition c H n (t n)) (hψ.mono fun _ hn => ⟨hn.1, hn.2.1⟩)
  have hzero : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one
  have hΨ0 : Ψ 0 = 0 := tendsto_nhds_unique (hΨlim.tendsto_at hzero)
    (tendsto_const_nhds.congr' (hψ.mono fun n hn => hn.2.2.symm))
  have hΨm := disk_of_interior_value (ballDomain 0 zero_lt_one) hΨ hΨc hzero (by rw [hΨ0]; exact hzero)
  obtain ⟨R, hR, havoid⟩ := avoiding_disk c U r hr hrecur.2 ht hw
  have hrad : ∀ᶠ (ρ : ℝ) in 𝓝[<] 1, (ρ : ℂ) * ξ ∈ unitDisk :=
    (show ∀ᶠ ρ in 𝓝[<] 1, ρ ∈ Ico ρ₀ 1 from Ico_mem_nhdsLT hρ).mono hsect
  obtain ⟨b, hb, htail⟩ := (nhdsLT_basis (1 : ℝ)).mem_iff.mp
    (hrad.and (hv.eventually (ball_mem_nhds w hR)))
  obtain ⟨ρ₁, hρ₁b, hρ₁⟩ := exists_between hb
  let z₁ := (ρ₁ : ℂ) * ξ
  have hz₁ := (htail (show ρ₁ ∈ Ioo b 1 from ⟨hρ₁b, hρ₁⟩)).1
  obtain ⟨d, hd', hdsub, hGsub, hgn⟩ := anchor_ball hz₁ hG hg (htail ⟨hρ₁b, hρ₁⟩).2
  have hPP : ∀ᶠ n in freeFilter U, ∃ P : ℂ → ℂ, HolomorphicOn (ball w R) P ∧
      MapsTo P (ball w R) unitDisk ∧
      EqOn (sourceTransition c H n (t n)) (P ∘ sourceImage c r H n 0) (ball z₁ d) := by
    filter_upwards [htq, hdata, havoid, hgn, scaled_disk_misses_boundary hr hΓ hrecur.2 w R]
      with n hn hn' ha hna hbnd
    exact marked_factor_at_index (hr.1 n) hΓ.1 hn.2 hn'.2.1 (hn'.2.2 _ le_rfl)
      (hn'.2.2 _ hn.2) hR hd' hz₁ hdsub hna ha hbnd
  obtain ⟨P, hPP⟩ := choose_eventual_family hPP
  obtain ⟨P₀, hP₀, hPm, hPlim⟩ := disk_normal_limit U (ballDomain w hR) P
    (hPP.mono fun _ hn => ⟨hn.1, hn.2.1⟩)
  obtain ⟨hPinside, he⟩ := radial_factor_germ hR hb hG hΨ hΨm hg hΨlim
    (fun ρ hρ => htail hρ) ⟨hρ₁b, hρ₁⟩ hd' hdsub hGsub
    (hPP.mono fun _ hn => hn.2.2) hP₀ hPm hPlim
  have hform := fun z hz => transition_limit_formula (hψ.mono fun _ hn => hn.1) hΨm hΨlim (z := z) hz
  obtain ⟨hval, hdec⟩ := radial_derivative_decay hξ hR hG hP₀ hPinside hrad hv hd he
  refine ⟨Ψ, hΨ, hΨm, hΨ0, hΨlim, ⟨R, hR, P₀, hP₀, hPinside, he⟩, hform, ?_, ?_⟩
  · exact hdec.congr' (hrad.mono fun ρ hρ => (hform _ hρ).symm)
  · simpa [hform _ hzero, hΨ0] using
      center_lt_of_radial_interior hΨ hΨm hΨ0 hξ (hPinside (mem_ball_self hR)) hrad hval

end YeChenExp.MRadialDecay

namespace YeChenExp

open Filter Function Set D12Complex
open Specs.YeChenExp.MRadiusChoice Specs.YeChenExp.MRadialDecay
open Specs.YeChenExp.Base

theorem source_cap_radial_decay_conditional (radius_choice : source_cap_radius_choice_type) :
    source_cap_radial_decay_type := by
  intro c μ Γ U r m H G hcap ξ₀ hξ₀ s hs hs' E huni hdis
  have hH := hcap.1
  have hinit := hH.2.2.2.1
  have hhol : ∀ᶠ n in freeFilter U, HolomorphicOn unitDisk (sourceImage c r H n 0) := by
    filter_upwards [hinit] with n hn
    have hq := hn.2.2 (H.q n) le_rfl
    refine ⟨Metric.isOpen_ball, fun z hz => ?_⟩
    have hF := (Complex.differentiable_exp.const_mul c : Differentiable ℂ (f c)).iterate (H.q n - 0)
    exact ((hF _).comp z (hq.1.1.2 z hz)).div_const _
  obtain ⟨hG, hg⟩ := MRadialDecay.terminal_limit hhol hcap.2.1.2.1
  obtain ⟨I, ρ₀, hI, hsect, _, ξ, hξ, hbound, w, hw, hv, hd⟩ :=
    radius_choice c μ Γ U r m H G hcap ξ₀ hξ₀ s hs hs' huni hdis
  have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp (hI hξ).1
  have htdec := MRadialDecay.positive_lag_decay hH hG hg hsect.2.2.1 hξn
    (fun ρ hρ => (hsect.2.2.2 ξ hξ ρ hρ).1) hw hv hd
  refine ⟨I, ρ₀, hI, hsect, ξ, hξ, hbound, w, hw, hv, hd, htdec, ?_⟩
  intro heff
  let : NeBot (freeFilter U) := U.1.neBot
  obtain ⟨Ψ, _, _, _, hlim, _, hform, _, hlt⟩ :=
    htdec H.q heff (hinit.mono fun n hn => ⟨hn.1, le_rfl⟩)
  have he : EqOn Ψ id unitDisk := by
    intro z hz
    apply tendsto_nhds_unique (hlim.tendsto_at hz)
    apply tendsto_const_nhds.congr'
    filter_upwards [hinit] with n hn
    have hq := hn.2.2 (H.q n) le_rfl
    symm
    change H.invChart n (H.q n) ((f c)^[H.q n - H.q n] (H.chart n (H.q n) z)) = z
    simpa only [Nat.sub_self, iterate_zero, id_eq] using hq.1.2.2.2.2.1 hz
  have hzero : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  have hEq : Ψ =ᶠ[𝓝 0] id :=
    (show ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ unitDisk from Metric.ball_mem_nhds _ zero_lt_one).mono
      fun z hz => he hz
  have hder : deriv Ψ 0 = 1 := hEq.deriv_eq.trans (by simp)
  simp [hform 0 hzero, hder, he hzero] at hlt

end YeChenExp

theorem _root_.«YeChenExp».«source_cap_radial_decay» : _root_.«Specs».«YeChenExp».«MRadialDecay».«source_cap_radial_decay_type» :=
  @_root_.«YeChenExp».«source_cap_radial_decay_conditional» (@_root_.«YeChenExp».«source_cap_radius_choice»)
