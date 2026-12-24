import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L233
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LRecordZeros
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch09.Rouche
import Mathlib.Analysis.Complex.LocallyUniformLimit

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LRecordZeros
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LThreshold
noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace YeChenExp

open Specs.YeChenExp
open Base CPuzzleDef CWidthDef LEntries LMarkedBranches Limits Scales LRecordCommute
open LRecordZeros

private theorem recordForward_differentiable (c : ℂ) (r e : ℝ) (a : ℂ) (j : ℕ) :
    Differentiable ℂ (recordForward c r e a j) := by
  have hf : Differentiable ℂ (Exp.f c) := by
    unfold Exp.f
    fun_prop
  have hcoord : Differentiable ℂ (fun z : ℂ => (r : ℂ) * (a + (e : ℂ) * z)) := by
    fun_prop
  have hcomp := (hf.iterate j).comp hcoord
  exact ((hcomp.div_const (r : ℂ)).sub_const a).div_const (e : ℂ)

private theorem record_mark {c x : ℂ} {Γ : Set ℂ} {q m j : ℕ} {r e : ℝ}
    {ρ : ℕ → ℝ} {h : ℕ → ℂ → ℂ}
    (hh : IsRelativeBranchHistory c Γ x q m ρ h) (hr : r ≠ 0) (he : 0 < e)
    (hj : 1 ≤ j) (hjq : j ≤ q) :
    let a := rescaledLagPoint c x r q 0
    let G := recordInverse r e a h j
    ‖G 0‖ = ‖rescaledLagPoint c x r q j - a‖ / e ∧
      recordForward c r e a j (G 0) = 0 := by
  let a := rescaledLagPoint c x r q 0
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have heC : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he.ne'
  have ha : a ≠ 0 := div_ne_zero hh.2.1 hrC
  have hmark := (hh.2.2.2 j hj hjq).2.1
  have hG : recordInverse r e a h j 0 = (rescaledLagPoint c x r q j - a) / (e : ℂ) := by
    simp [recordInverse, LMarkedBranches.rescaledHistoryBranch, Nat.ne_of_gt hj, ha, hmark,
      LMarkedBranches.rescaledLagPoint]
  dsimp only
  rw [hG]
  refine ⟨by rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos he], ?_⟩
  have hcoord : a + (e : ℂ) * ((rescaledLagPoint c x r q j - a) / (e : ℂ)) =
      rescaledLagPoint c x r q j := by
    rw [mul_div_cancel₀ _ heC]
    abel
  rw [recordForward, hcoord]
  change ((Exp.f c)^[j] ((r : ℂ) * (lagPoint c x q j / (r : ℂ))) / (r : ℂ) - a) /
    (e : ℂ) = 0
  rw [mul_div_cancel₀ _ hrC]
  have hlag : (Exp.f c)^[j] (lagPoint c x q j) = lagPoint c x q 0 := by
    simp only [CPuzzleDef.lagPoint, Nat.sub_zero]
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le hjq]
  rw [hlag]
  exact div_eq_zero_iff.mpr (Or.inl (sub_self _))

/-- A forward map close to the identity controls the displacement of a marked
preimage of the center. -/
private theorem preimage_displacement {F : Filter (ℕ × ℕ)} {s : ℝ}
    {A : (ℕ × ℕ) → ℂ → ℂ} {v : (ℕ × ℕ) → ℂ} (hs : 0 < s)
    (hAdiff : ∀ p, Differentiable ℂ (A p))
    (hA : CompactConvergesOn F (fun _ => disk 0 s) (disk 0 s) A id)
    (hv : Tendsto v F (𝓝 0)) (hpre : ∀ᶠ p in F, A p (v p) = 0) :
    ∀ᶠ p in F, ‖v p‖ ≤ 2 * ‖A p 0‖ := by
  have hloc : TendstoLocallyUniformlyOn A id F (disk 0 s) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mpr
      (fun K hsub hK => (hA hK hsub).2)
  have hD := hloc.deriv
    (Eventually.of_forall fun p => (hAdiff p).differentiableOn) isOpen_ball
  have hsub : closedBall (0 : ℂ) (s / 2) ⊆ disk 0 s :=
    closedBall_subset_ball (half_lt_self hs)
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hD _
    hsub (isCompact_closedBall 0 (s / 2))
  have hb := Metric.tendstoUniformlyOn_iff.mp hu (1 / 2 : ℝ) (by norm_num)
  have hvball : ∀ᶠ p in F, v p ∈ closedBall (0 : ℂ) (s / 2) :=
    hv.eventually (closedBall_mem_nhds _ (half_pos hs))
  filter_upwards [hb, hvball, hpre] with p hp hvp hzero
  have hB (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) (s / 2)) :
      ‖deriv (fun w => A p w - w) z‖ ≤ (1 / 2 : ℝ) := by
    change ‖deriv (A p - id) z‖ ≤ (1 / 2 : ℝ)
    rw [deriv_sub (hAdiff p z) differentiableAt_id, deriv_id]
    have := hp z hz
    simpa [Function.comp_apply, deriv_id, dist_eq_norm, norm_sub_rev] using this.le
  have hdiff (z : ℂ) : DifferentiableAt ℂ (fun w => A p w - w) z :=
    (hAdiff p z).sub differentiableAt_id
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) (s / 2) :=
    mem_closedBall_self (half_pos hs).le
  have hmv := (convex_closedBall (0 : ℂ) (s / 2)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => hdiff z) hB h0 hvp
  simp only [hzero, zero_sub, sub_zero] at hmv
  have htri : ‖v p‖ ≤ ‖-v p - A p 0‖ + ‖A p 0‖ := by
    have hh := norm_add_le (-v p - A p 0) (A p 0)
    simpa using hh
  linarith

/-- Rouché gives preimages in a fixed closed subdisk, with an error bound
independent of the point in the smaller disk. -/
private theorem forward_limit_of_inverse {F : Filter (ℕ × ℕ)} {R : ℝ}
    {G A : (ℕ × ℕ) → ℂ → ℂ} (hR : 0 < R)
    (hG : CompactConvergesOn F (fun _ => disk 0 R) (disk 0 R) G id)
    (hinv : ∀ᶠ p in F, D12Complex.HolomorphicOn (disk 0 R) (G p) ∧
      EqOn (A p ∘ G p) id (disk 0 R)) :
    CompactConvergesOn F (fun _ => disk 0 (R / 4)) (disk 0 (R / 4)) A id := by
  classical
  intro K hK hKs
  refine ⟨Eventually.of_forall fun _ => hKs, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  have hsub : closedBall (0 : ℂ) (R / 2) ⊆ disk 0 R :=
    closedBall_subset_ball (half_lt_self hR)
  have hbound := Metric.tendstoUniformlyOn_iff.mp
    (hG (isCompact_closedBall 0 (R / 2)) hsub).2 (min ε (R / 4))
      (lt_min hε (by positivity))
  filter_upwards [hinv, hbound] with p hp hb w hw
  have hwNorm : ‖w‖ < R / 4 := by
    have hw' : w ∈ ball (0 : ℂ) (R / 4) := hKs hw
    simpa only [mem_ball, dist_zero_right] using hw'
  have hwBall : w ∈ ball (0 : ℂ) (R / 2) := by
    rw [mem_ball, dist_zero_right]
    linarith
  have hshift : D12Complex.HolomorphicOn (disk 0 R) (fun z => z - w) :=
    ⟨isOpen_ball, fun z _ => differentiableAt_id.sub_const w⟩
  have hGshift : D12Complex.HolomorphicOn (disk 0 R) (fun z => G p z - w) :=
    ⟨isOpen_ball, fun z hz => (hp.1.2 z hz).sub_const w⟩
  have hboundary (z : ℂ) (hz : z ∈ sphere (0 : ℂ) (R / 2)) :
      ‖(G p z - w) - (z - w)‖ < ‖z - w‖ := by
    rw [sub_sub_sub_cancel_right]
    have herr := hb z (sphere_subset_closedBall hz)
    rw [dist_eq_norm, id_eq] at herr
    have hzNorm : ‖z‖ = R / 2 := by simpa [dist_zero_right] using hz
    have htri := norm_sub_norm_le z w
    rw [norm_sub_rev (G p z) z]
    exact (herr.trans_le (min_le_right ε (R / 4))).trans (by linarith)
  obtain ⟨_, S, T, hS, hT, hsum⟩ :=
    D12Complex.Rouche.circle (disk 0 R) 0 (R / 2)
      (fun z => z - w) (fun z => G p z - w) (half_pos hR) hshift hGshift hsub hboundary
  have hwS : w ∈ S := (hS w).mpr ⟨hwBall, sub_self _⟩
  have ho : analyticOrderNatAt (fun z : ℂ => z - w) w = 1 := by
    have han : AnalyticAt ℂ (fun z : ℂ => z - w) w := analyticAt_id.sub analyticAt_const
    have hd : deriv (fun z : ℂ => z - w) w = 1 := by
      rw [deriv_sub_const]
      exact (hasDerivAt_id w).deriv
    unfold analyticOrderNatAt
    rw [han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (sub_self _) (hd.symm ▸ one_ne_zero)]
    rfl
  have hpos : 0 < ∑ z ∈ S, analyticOrderNatAt (fun z => z - w) z := by
    have hle := Finset.single_le_sum
      (f := fun z => analyticOrderNatAt (fun z => z - w) z)
      (fun z _ => Nat.zero_le _) hwS
    omega
  have hTne : T.Nonempty := by
    by_contra! ht
    exact (Nat.ne_of_gt hpos) (by simpa only [ht, Finset.sum_empty] using hsum)
  obtain ⟨z, hz⟩ := hTne
  obtain ⟨hzball, hzw⟩ := (hT z).mp hz
  have hAz : A p w = z := by
    rw [← sub_eq_zero.mp hzw]
    exact hp.2 (hsub (ball_subset_closedBall hzball))
  have herr := hb z (ball_subset_closedBall hzball)
  have heq := sub_eq_zero.mp hzw
  rw [heq] at herr
  rw [hAz, dist_comm]
  exact herr.trans_le (min_le_left _ _)

theorem closestReturnWidth_conditional
    (zeroControl : closestReturnZeroControl_type)
    (threshold : LThreshold.closestReturnThreshold_type) :
    L233.closestReturnWidth_type := by
  intro c Γ E μ U r α ν hreg hΓ hr hsource hα hν m w x hx V l u
  dsimp only
  intro hrecords hΔ hu
  let F := jointFilter (freeFilter V) (freeFilter U)
  let Q n := orbitFirstEntryTime c r α n (x n)
  let a n := rescaledFirstEntry c r α n (x n)
  let Δ n j := ‖rescaledLagPoint c (x n) (r n) (Q n) j - a n‖
  let e (p : ℕ × ℕ) := relativeWidth c Γ (x p.2) (Q p.2) m (l p)
  obtain ⟨_, hb, he, _, _, _, _, hue⟩ :=
    threshold hreg hΓ hr hsource hα hν m hx V l u hrecords hΔ hu
  refine ⟨hb, he, hue, ?_⟩
  obtain ⟨ρ, h, d, R, s, M, g, hs, hsR, _, hh, hdomains, _, _,
      hG, hGd, hAd, _, hzeros⟩ :=
    zeroControl hreg hΓ hr hsource hα hν m hx V l u hrecords hΔ hu
  let G (p : ℕ × ℕ) := recordInverse (r p.2) (e p) (a p.2) (h p.2)
  let A (p : ℕ × ℕ) := recordForward c (r p.2) (e p) (a p.2)
  have hR : 0 < R := hs.trans_le hsR
  have hg : EqOn g id (disk 0 R) := by
    by_contra hne
    obtain ⟨t, N, Z, H, ht, _, _, _, _, hfactor, _, hH⟩ := hzeros hne
    have hbound := Metric.tendstoUniformlyOn_iff.mp hH (1 / 4 : ℝ) (by norm_num)
    have hmark :
        ∀ᶠ p in F, ‖G p (l p) 0‖ < ‖G p (d p) 0‖ ∧ A p (d p) (G p (d p) 0) = 0 := by
      have hhF : ∀ᶠ p in F, IsRelativeBranchHistory c Γ (x p.2) (Q p.2) m (ρ p.2) (h p.2) :=
        eventually_curry_iff.mpr (Eventually.of_forall fun _ => hh)
      have hlF : ∀ᶠ p in F, 1 ≤ l p ∧ l p ≤ Q p.2 ∧
          ∀ j, 1 ≤ j → j < l p → Δ p.2 (l p) < Δ p.2 j :=
        eventually_curry_iff.mpr (Eventually.of_forall fun h => (hrecords h).2)
      filter_upwards [hhF, hlF, hdomains] with p hp hl hd
      have ha : a p.2 = rescaledLagPoint c (x p.2) (r p.2) (Q p.2) 0 := by
        simp only [a, Q, LMarkedBranches.rescaledLagPoint, CPuzzleDef.lagPoint,
          LEntries.rescaledFirstEntry, Nat.sub_zero]
      have hml := record_mark (e := e p) hp (hr.1 p.2).ne' hd.1 hl.1 hl.2.1
      have hmd := record_mark (e := e p) hp (hr.1 p.2).ne' hd.1 hd.2.1
        (hd.2.2.1.le.trans hl.2.1)
      have hml' : ‖G p (l p) 0‖ = Δ p.2 (l p) / e p := by
        simpa only [G, Δ, ha] using hml.1
      have hmd' : ‖G p (d p) 0‖ = Δ p.2 (d p) / e p := by
        simpa only [G, Δ, ha] using hmd.1
      exact ⟨by rw [hml', hmd']; exact div_lt_div_of_pos_right (hl.2.2 _ hd.2.1 hd.2.2.1) hd.1,
        by simpa only [A, G, ha] using hmd.2⟩
    have h0s : (0 : ℂ) ∈ disk 0 s := mem_ball_self hs
    have hv : Tendsto (fun p => G p (d p) 0) F (𝓝 0) := by
      have hc := (hGd isCompact_singleton (singleton_subset_iff.mpr h0s)).2.tendsto_at
        (mem_singleton (0 : ℂ))
      exact hc
    have hpre := preimage_displacement hs
      (fun p => recordForward_differentiable c (r p.2) (e p) (a p.2) (d p))
      hAd hv (hmark.mono fun _ hp => hp.2)
    have hf : ∀ᶠ p in F, False := by
      filter_upwards [hmark, hpre, hbound, hfactor] with p hp hpreP hboundP hfactorP
      have h0t : (0 : ℂ) ∈ closedBall 0 t := mem_closedBall_self ht.le
      have hprod := hfactorP.2.2.2.2.2 0 h0t
      change H p 0 * (G p (l p) 0 - 0) = A p (d p) 0 - 0 at hprod
      simp only [sub_zero] at hprod
      change ‖G p (d p) 0‖ ≤ 2 * ‖A p (d p) 0‖ at hpreP
      have hn : ‖H p 0‖ ≤ (1 / 4 : ℝ) := by
        simpa only [dist_zero_left] using (hboundP 0 h0t).le
      have hAP : ‖A p (d p) 0‖ ≤ (1 / 4 : ℝ) * ‖G p (l p) 0‖ := by
        rw [← hprod, norm_mul]
        exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)
      linarith [hp.1, norm_nonneg (G p (l p) 0)]
    have : (freeFilter U).NeBot := U.1.neBot
    have : (freeFilter V).NeBot := V.1.neBot
    obtain ⟨_, hn⟩ := (eventually_curry_iff.mp hf).exists
    exact hn.exists.elim fun _ h => h
  have hGid : CompactConvergesOn F (fun _ => disk 0 R) (disk 0 R) (fun p => G p (l p)) id := by
    intro K hK hsub
    exact ⟨Eventually.of_forall fun _ => hsub, (hG hK hsub).2.congr_right fun z hz => hg (hsub hz)⟩
  have hAl := forward_limit_of_inverse hR hGid
    (hdomains.mono fun _ hp => ⟨hp.2.2.2.1.1, hp.2.2.2.2.2⟩)
  have hsub : disk (0 : ℂ) (R / 4) ⊆ disk 0 R := ball_subset_ball (by linarith)
  refine ⟨ρ, h, R / 4, by positivity, hh, ?_, ?_, hAl⟩
  · filter_upwards [hdomains] with p hp
    exact ⟨hp.1, ⟨⟨isOpen_ball, fun z hz => hp.2.2.2.1.1.2 z (hsub hz)⟩,
      hp.2.2.2.1.2.mono hsub⟩, hp.2.2.2.2.2.mono hsub⟩
  · intro K hK hKs
    exact ⟨Eventually.of_forall fun _ => hKs, (hGid hK (hKs.trans hsub)).2⟩

end YeChenExp

theorem _root_.«YeChenExp».«closestReturnWidth» : _root_.«Specs».«YeChenExp».«L233».«closestReturnWidth_type» :=
  @_root_.«YeChenExp».«closestReturnWidth_conditional» (@_root_.«YeChenExp».«closestReturnZeroControl») (@_root_.«YeChenExp».«closestReturnThreshold»)
