import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C02_03
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Set
namespace FourVolumes.EQ02
universe u

theorem residualKernelZero : Specs.FourVolumes.EQ02.residualKernelZeroType := by
  intro h
  simp

theorem residualKernelPos : Specs.FourVolumes.EQ02.residualKernelPosType := by
  intro L hL h
  rw [eq_div_iff hL.ne', mul_comm, intervalIntegral.mul_integral_comp_mul_left (f := Real.exp)]
  simp

private lemma residualForward {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z v : ℝ → E} {s t L δ : ℝ} (hst : s ≤ t)
    (hd : ∀ r ∈ Icc s t, HasDerivWithinAt z (v r) (Icc s t) r)
    (hb : ∀ r ∈ Icc s t, ‖v r‖ ≤ L * ‖z r‖ + δ) :
    ‖z t‖ ≤ gronwallBound ‖z s‖ L δ (t - s) :=
  norm_le_gronwallBound_of_norm_deriv_right_le (f := z) (f' := v)
    (fun r hr => (hd r hr).continuousWithinAt)
    (fun r hr => (hd r (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hr)) le_rfl
    (fun r hr => hb r (Ico_subset_Icc_self hr)) t ⟨hst, le_rfl⟩

private lemma residualBoth {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z v : ℝ → E} {I : Set ℝ} {L δ : ℝ} (hI : OrdConnected I) (hL : 0 ≤ L)
    (hd : ∀ r ∈ I, HasDerivWithinAt z (v r) I r)
    (hb : ∀ r ∈ I, ‖v r‖ ≤ L * ‖z r‖ + δ) (s : ℝ) (hs : s ∈ I) (t : ℝ) (ht : t ∈ I) :
    ‖z t‖ ≤ Real.exp (L * |t - s|) * ‖z s‖ +
      δ * (∫ r in (0 : ℝ)..|t - s|, Real.exp (L * r)) := by
  suffices H : ‖z t‖ ≤ gronwallBound ‖z s‖ L δ |t - s| by
    rcases hL.eq_or_lt with h | h
    · subst L
      simpa [gronwallBound_K0, residualKernelZero] using H
    rw [gronwallBound_of_K_ne_0 h.ne'] at H
    rw [residualKernelPos h]
    exact H.trans_eq (by ring)
  rcases le_total s t with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have sub := hI.out hs ht
    exact residualForward h (fun r hr => (hd r (sub hr)).mono sub)
      (fun r hr => hb r (sub hr))
  have hm : MapsTo (fun r : ℝ => -r) (Icc (-s) (-t)) I :=
    fun _ hr => hI.out ht hs ⟨le_neg.mpr hr.2, neg_le.mpr hr.1⟩
  have H := residualForward (z := fun r => z (-r)) (v := fun r => -(v (-r)))
    (L := L) (δ := δ) (neg_le_neg h) (by
      intro r hr
      simpa [Function.comp_def] using
        (hd (-r) (hm hr)).scomp r (hasDerivAt_id' r).neg.hasDerivWithinAt hm)
    (by
      intro r hr
      rw [norm_neg]
      exact hb _ (hm hr))
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  simpa [sub_eq_add_neg, add_comm] using H

theorem residualEstimate : Specs.FourVolumes.EQ02.residualEstimateType := by
  intro E _ _ _ U I f x y dy L δ _ hx _ _ hy hL _ hxy herr s hs t ht
  have hd : ∀ r ∈ I, HasDerivWithinAt (fun a => x a - y a)
      (f r (x r) - dy r) I r :=
    fun r hr => (hx.2.2.2.2 r hr).sub (hy r hr)
  have hb : ∀ r ∈ I, ‖f r (x r) - dy r‖ ≤ L * ‖x r - y r‖ + δ := by
    intro r hr
    have H := (norm_sub_le (f r (x r) - f r (y r)) (dy r - f r (y r))).trans
      (add_le_add (hxy r hr) (herr r hr))
    rwa [sub_sub_sub_cancel_right] at H
  have H := residualBoth (v := fun r => f r (x r) - dy r) hx.1.1 hL hd hb
  refine ⟨H s hs t ht, fun hδ => ?_⟩
  have rev := H t ht s hs
  rw [hδ, zero_mul, add_zero, abs_sub_comm s t] at rev
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  exact rev

theorem residualEquality : Specs.FourVolumes.EQ02.residualEqualityType := by
  intro L hL s c x y f
  have hi : SolutionInterval (univ : Set ℝ) := ⟨inferInstance, nontrivial_univ⟩
  have hxs : x s = c := by simp [x]
  refine ⟨⟨hi, fun _ _ => mem_univ _, ?_, ?_, ?_⟩,
    ⟨hi, fun _ _ => mem_univ _, ?_, ?_, ?_⟩, hxs, ?_, ?_⟩
  · unfold x
    fun_prop
  · unfold f x
    fun_prop
  · intro r _
    have H := ((((hasDerivAt_id' r).sub_const s).const_mul L).exp).mul_const c
    convert H.hasDerivWithinAt using 1
    dsimp [x, f]
    ring
  · exact continuousOn_const
  · unfold f y
    fun_prop
  · intro r _
    simpa [y, f] using (hasDerivAt_const r (0 : ℝ)).hasDerivWithinAt
      (s := (univ : Set ℝ))
  · intro r
    simp [f, y, norm_mul, Real.norm_eq_abs, abs_of_nonneg hL]
  · intro t ht
    rw [hxs]
    simp [x, y, abs_of_nonneg (sub_nonneg.mpr ht), norm_mul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]

end FourVolumes.EQ02
