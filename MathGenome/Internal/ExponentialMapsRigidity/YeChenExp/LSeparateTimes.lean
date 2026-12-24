import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LSeparateTimes
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M153
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MTimeSum
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LReturns
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Ultra

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M153
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MTimeSum
noncomputable section

open Filter Set Metric
open scoped Topology BigOperators
open Specs.YeChenExp.LComponentData
open Specs.YeChenExp.LSeparateTimes
open Specs.YeChenExp.LAut (Aut toPlaneMap)

namespace YeChenExp

private theorem signedTime_le_total {U : FreeUltrafilter} (s t : SignedTime U) :
    s ≤ t ∨ t ≤ s := by
  induction s, t using Filter.Germ.inductionOn₂ with
  | _ f g =>
    exact (eventually_le_total U.1 f g).imp Germ.coe_le.mpr Germ.coe_le.mpr

private theorem signedTime_sub_bounds {U : FreeUltrafilter} (u : ℕ → ℕ)
    (s t : SignedTime U) (hst : s ≤ t) (hne : s ≠ t)
    (hs : -signedOfNat U u ≤ s) (ht : t ≤ signedOfNat U u) :
    0 < t - s ∧ t - s ≤ signedOfNat U (fun n => u n + u n) := by
  induction s, t using Filter.Germ.inductionOn₂ with
  | _ f g =>
    have hle := Germ.coe_le.mp hst
    have hne' : ∀ᶠ n in freeFilter U, f n ≠ g n := by
      apply (Ultrafilter.eventually_not.mpr ?_)
      exact fun h => hne (Germ.coe_eq.mpr h)
    have hpos : ∀ᶠ n in freeFilter U, 0 < g n - f n :=
      (hle.and hne').mono fun n ⟨h, h'⟩ => sub_pos.mpr (lt_of_le_of_ne h h')
    refine ⟨?_, ?_⟩
    · change (0 : SignedTime U) < Germ.ofFun (fun n => g n - f n)
      rw [Germ.coe_pos]
      exact hpos
    · change (Germ.ofFun (fun n => g n - f n) : SignedTime U) ≤
        Germ.ofFun (fun n => ((u n + u n : ℕ) : ℤ))
      apply Germ.coe_le.mpr
      have hs' : ∀ᶠ n in freeFilter U, -(u n : ℤ) ≤ f n := Germ.coe_le.mp hs
      have ht' : ∀ᶠ n in freeFilter U, g n ≤ (u n : ℤ) := Germ.coe_le.mp ht
      filter_upwards [hs', ht'] with n h₁ h₂
      push_cast
      omega

private theorem forwardReturn_of_pos {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {A : Set ℂ} {t : SignedTime U} (ht : t ∈ signedReturnTimes c U r A) (hpos : 0 < t) :
    PositiveReturnLimit c U r A t (returnAutomorphism c U r A t) := by
  have h := returnAutomorphism_spec.mpr ⟨ht, rfl⟩
  rcases h with h | ⟨hz, _⟩ | h
  · exact h
  · exact (ne_of_gt hpos hz).elim
  · exact (not_lt_of_ge (neg_pos.mp (PositiveReturnLimit.time_pos h)).le hpos).elim

private theorem translation_uniformly_small {A S K : Set ℂ} {P Q : ℂ → ℂ}
    (hS : S = {z : ℂ | 0 < z.re ∧ z.re < Real.pi} ∨ S = {z : ℂ | 0 < z.re})
    (hp : D12Complex.BiholomorphicPair S A P Q)
    (hK : IsCompact K) (hKA : K ⊆ A) :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (b : ℝ) (H : Aut A), |b| < δ →
      EqOn (Q ∘ toPlaneMap H ∘ P) (fun z => z + (b : ℂ) * Complex.I) S →
      ∀ z ∈ K, dist z (toPlaneMap H z) < ε := by
  have hQS := hp.2.2.2.1
  have hPQ := hp.2.2.2.2.2
  have hP : ContinuousOn P S := fun z hz => (hp.1.2 z hz).continuousAt.continuousWithinAt
  have hQ : ContinuousOn Q A := fun z hz => (hp.2.1.2 z hz).continuousAt.continuousWithinAt
  have hshift (w : ℂ) (hw : w ∈ S) (b : ℝ) : w + (b : ℂ) * Complex.I ∈ S := by
    rcases hS with rfl | rfl <;> simpa [Complex.add_re, Complex.mul_re] using hw
  let shift : ℂ × ℝ → ℂ := fun p => p.1 + (p.2 : ℂ) * Complex.I
  have hcont : Continuous shift := by fun_prop
  let L := shift '' ((Q '' K) ×ˢ Icc (-1 : ℝ) 1)
  have hL : IsCompact L := ((hK.image_of_continuousOn (hQ.mono hKA)).prod
    isCompact_Icc).image hcont
  have hLS : L ⊆ S := by
    rintro _ ⟨⟨w, b⟩, ⟨⟨z, hz, rfl⟩, _⟩, rfl⟩
    exact hshift _ (hQS (hKA hz)) _
  intro ε hε
  obtain ⟨δ, hδ, hδP⟩ :=
    Metric.uniformContinuousOn_iff.mp (hL.uniformContinuousOn_of_continuous (hP.mono hLS)) ε hε
  refine ⟨min 1 δ, lt_min zero_lt_one hδ, ?_⟩
  intro b H hb hH z hz
  have hzA := hKA hz
  have hb1 := lt_of_lt_of_le hb (min_le_left _ _)
  have hbδ := lt_of_lt_of_le hb (min_le_right _ _)
  have hzL : Q z ∈ L := ⟨(Q z, 0), ⟨mem_image_of_mem Q hz, by norm_num⟩, by simp [shift]⟩
  have hbL : Q z + (b : ℂ) * Complex.I ∈ L :=
    ⟨(Q z, b), ⟨mem_image_of_mem Q hz, (abs_le.mp hb1.le)⟩, rfl⟩
  have hdist : dist (Q z) (Q z + (b : ℂ) * Complex.I) = |b| := by
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_mul]
    simp [Real.norm_eq_abs]
  have hconj := hH (hQS hzA)
  change Q (toPlaneMap H (P (Q z))) = Q z + (b : ℂ) * Complex.I at hconj
  rw [hPQ hzA] at hconj
  have hH' : P (Q z + (b : ℂ) * Complex.I) = toPlaneMap H z := by
    rw [← hconj, hPQ (YeChenExp.Aut.mapsTo H hzA)]
  simpa only [hPQ hzA, hH'] using hδP _ hzL _ hbL (hdist ▸ hbδ)

private theorem diagonal_uniform_iterate {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {K : Set ℂ} {cap : ℕ → ℕ}
    (hrows : ∀ ε > (0 : ℝ), ∃ l : ℕ → ℕ, ∀ᶠ n in freeFilter U,
      (1 ≤ l n ∧ l n ≤ cap n) ∧ ∀ z ∈ K, dist z (Specs.YeChenExp.Scales.rescaledIterate c r l n z) < ε) :
    ∃ l : ℕ → ℕ, (∀ᶠ n in freeFilter U, 1 ≤ l n ∧ l n ≤ cap n) ∧
      TendstoUniformlyOn (Specs.YeChenExp.Scales.rescaledIterate c r l) id (freeFilter U) K := by
  let tol (k : ℕ) : ℝ := 1 / (k + 1 : ℝ)
  have htpos (k : ℕ) : 0 < tol k := by dsimp [tol]; positivity
  choose row hrow using fun k : ℕ => hrows (tol k) (htpos k)
  let B (k : ℕ) : Set ℕ := {n | (1 ≤ row k n ∧ row k n ≤ cap n) ∧
    ∀ z ∈ K, dist z (Specs.YeChenExp.Scales.rescaledIterate c r (row k) n z) < tol k}
  let j := diagonalIndex B
  let l (n : ℕ) := row (j n) n
  have hj : Tendsto j (freeFilter U) atTop :=
    tendsto_diagonalIndex U B (fun k _ => hrow k)
  have hB : ∀ᶠ n in freeFilter U, n ∈ B (j n) :=
    (hj.eventually_ge_atTop 1).mono fun n hn =>
      (diagonalIndex_greatest B n).1.2 (j n) hn le_rfl
  refine ⟨l, hB.mono (fun n hn => hn.1), Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [hB, hj.eventually_ge_atTop k] with n hn hn'
  intro z hz
  have htol : tol (j n) ≤ tol k := by
    dsimp [tol]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  exact (hn.2 z hz).trans_le (htol.trans (le_of_lt hk))

theorem return_displacements_separated_conditional :
    Specs.YeChenExp.M153.countability_and_exclusion_of_identity_limits_type →
    Specs.YeChenExp.MTimeSum.mem_effectiveTimes_of_le_type →
    Specs.YeChenExp.MTimeSum.sum_mem_effectiveTimes_type →
    return_displacements_separated_type := by
  intro hexclusion hdown hsum c μ U r d a hdata
  dsimp only
  intro T hT S P Q β hS hp hchart u _hu hueff
  let A := returnComponent c U r d a
  have ha : a ∈ A := mem_connectedComponentIn hdata.2.2.2.2.1
  obtain ⟨R, hR, hRA⟩ := Metric.isOpen_iff.mp hp.2.1.1 a ha
  let ρ := R / 2
  have hρ : 0 < ρ := half_pos hR
  let K := closedBall a ρ
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKA : K ⊆ A := (closedBall_subset_ball (half_lt_self hR)).trans hRA
  let cap (n : ℕ) := u n + u n
  have hcap : cap ∈ Specs.YeChenExp.Scales.effectiveTimes c U r := by
    have h := hsum c μ U r hdata.1 hdata.2.1 2 (fun _ => u) (fun _ => hueff)
    simpa [cap, Fin.sum_univ_two, two_mul] using h
  by_contra! hsep
  have hsmall (δ : ℝ) (hδ : 0 < δ) :
      ∃ h : T, 0 < (h : SignedTime U) ∧ (h : SignedTime U) ≤ signedOfNat U cap ∧
        |β h| < δ := by
    obtain ⟨s, t, hne, hs₁, hs₂, ht₁, ht₂, hgap⟩ := hsep δ hδ
    have hne' : (s : SignedTime U) ≠ (t : SignedTime U) := fun h => hne (Subtype.ext h)
    rcases signedTime_le_total (s : SignedTime U) (t : SignedTime U) with hst | hts
    · obtain ⟨hpos, hle⟩ := signedTime_sub_bounds (U := U) u s t hst hne' hs₁ ht₂
      exact ⟨t - s, hpos, hle, by simpa [map_sub, abs_sub_comm (β t) (β s)] using hgap⟩
    · obtain ⟨hpos, hle⟩ := signedTime_sub_bounds (U := U) u t s hts hne'.symm ht₁ hs₂
      exact ⟨s - t, hpos, hle, by simpa [map_sub] using hgap⟩
  have hrows : ∀ ε > (0 : ℝ), ∃ l : ℕ → ℕ, ∀ᶠ n in freeFilter U,
      (1 ≤ l n ∧ l n ≤ cap n) ∧ ∀ z ∈ K, dist z (Specs.YeChenExp.Scales.rescaledIterate c r l n z) < ε := by
    intro ε hε
    obtain ⟨δ, hδ, hnear⟩ := translation_uniformly_small hS hp hK hKA (ε / 2) (half_pos hε)
    obtain ⟨t, htpos, htcap, htβ⟩ := hsmall δ hδ
    have htmem : (t : SignedTime U) ∈ signedReturnTimes c U r A := by
      change (t : SignedTime U) ∈ Specs.YeChenExp.LReturns.signedReturnTimes c U r
        (Specs.YeChenExp.LReturns.returnComponent c U r d a)
      rw [← hT]
      exact t.property
    let H := returnAutomorphism c U r A t
    obtain ⟨l, hl, hlpos, _, hlim⟩ := forwardReturn_of_pos htmem htpos
    have hlcap : ∀ᶠ n in freeFilter U, l n ≤ cap n := by
      rw [← hl] at htcap
      have h := Germ.coe_le.mp htcap
      exact h.mono fun n hn => Int.ofNat_le.mp hn
    have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
      (hlim.mono hKA)
    refine ⟨l, ?_⟩
    filter_upwards [hlpos, hlcap, Metric.tendstoUniformlyOn_iff.mp hu _ (half_pos hε)]
      with n hpₙ hcₙ hclose
    refine ⟨⟨hpₙ, hcₙ⟩, fun z hz => ?_⟩
    calc
      dist z (Specs.YeChenExp.Scales.rescaledIterate c r l n z) ≤
        dist z (toPlaneMap H z) + dist (toPlaneMap H z) (Specs.YeChenExp.Scales.rescaledIterate c r l n z) :=
          dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hnear (β t) H htβ (hchart t) z hz) (hclose z hz)
      _ = ε := add_halves ε
  obtain ⟨l, hlbound, hlim⟩ := diagonal_uniform_iterate hrows
  have heff := hdown c U r l cap (hlbound.mono fun _ h => h.2) hcap
  apply (hexclusion c μ U r hdata.1 hdata.2.1).2.2 l a ρ heff
    (hlbound.mono fun _ h => h.1) hρ
  refine ⟨⟨isOpen_ball, fun _ _ => differentiableAt_id⟩, ?_, ?_⟩
  · exact Eventually.of_forall fun n => ⟨isOpen_ball, fun z _ => by
      have hf : Differentiable ℂ (Specs.YeChenExp.Exp.f c) := by
        unfold Specs.YeChenExp.Exp.f
        exact Complex.differentiable_exp.const_mul c
      have hscale : Differentiable ℂ (fun w : ℂ => (r n : ℂ) * w) :=
        differentiable_id.const_mul _
      exact (((hf.iterate (l n)).comp hscale).div_const (r n : ℂ)).differentiableAt⟩
  · exact fun _ _ hL => ⟨Eventually.of_forall fun _ => hL, hlim.mono (hL.trans ball_subset_closedBall)⟩

end YeChenExp

theorem _root_.«YeChenExp».«return_displacements_separated» : _root_.«Specs».«YeChenExp».«LSeparateTimes».«return_displacements_separated_type» :=
  @_root_.«YeChenExp».«return_displacements_separated_conditional» (@_root_.«YeChenExp».«countability_and_exclusion_of_identity_limits») (@_root_.«YeChenExp».«mem_effectiveTimes_of_le») (@_root_.«YeChenExp».«sum_mem_effectiveTimes»)
