import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.MapDescent
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.Minimax
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

open Set Filter Topology
namespace FourVolumeAnalysis.AN17
universe u v
variable {K : Type u} {X : Type v} [MetricSpace K] [CompactSpace K]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  {B : Set K} {g : C(↥B, X)} {J : X → ℝ} {ε : ℝ}

private theorem positiveDirection (L : X →L[ℝ] ℝ) (h : 2 * ε < ‖L‖) :
    ∃ v : X, ‖v‖ ≤ 1 ∧ 2 * ε < L v := by
  obtain ⟨v, hv, hl⟩ := L.exists_lt_apply_of_lt_opNorm h
  rw [Real.norm_eq_abs, lt_abs] at hl
  rcases hl with hl | hl
  · exact ⟨v, hv.le, hl⟩
  · exact ⟨-v, by simpa using hv.le, by rw [map_neg]; linarith⟩

private theorem descentField (hJ : ContDiff ℝ 1 J) (hc : IsClosed B)
    (γ : FixedBoundary B g)
    (gap : ∀ b : B, J (g b) < maxEnergy J γ)
    (large : ∀ q : K, J (γ.val q) = maxEnergy J γ →
      2 * ε < ‖fderiv ℝ J (γ.val q)‖) :
    ∃ v : C(K, X), ∀ q, ‖v q‖ ≤ 1 ∧ (q ∈ B → v q = 0) ∧
      (J (γ.val q) = maxEnergy J γ → 2 * ε < fderiv ℝ J (γ.val q) (v q)) := by
  let T : K → Set X := fun q => {w | ‖w‖ ≤ 1 ∧ (q ∈ B → w = 0) ∧
    (J (γ.val q) = maxEnergy J γ → 2 * ε < fderiv ℝ J (γ.val q) w)}
  apply exists_continuous_forall_mem_convex_of_local_const (t := T)
  · intro q x hx y hy a b ha hb hab
    refine ⟨?_, ?_, ?_⟩
    · calc
        _ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
        _ ≤ 1 := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
          nlinarith [mul_le_mul_of_nonneg_left hx.1 ha, mul_le_mul_of_nonneg_left hy.1 hb]
    · intro h
      simp [hx.2.1 h, hy.2.1 h]
    · intro h
      exact convex_halfSpace_gt (fderiv ℝ J (γ.val q)).isLinear (2 * ε)
        (hx.2.2 h) (hy.2.2 h) ha hb hab
  · intro q
    by_cases h : J (γ.val q) = maxEnergy J γ
    · have hq : q ∉ B := by
        intro hb
        have hh := gap ⟨q, hb⟩
        rw [← γ.property ⟨q, hb⟩] at hh
        exact hh.ne h
      obtain ⟨w, hw, hl⟩ := positiveDirection _ (large q h)
      have hd : Continuous (fun y => fderiv ℝ J (γ.val y) w) :=
        ((hJ.continuous_fderiv one_ne_zero).comp γ.val.continuous).clm_apply continuous_const
      refine ⟨w, ?_⟩
      filter_upwards [hc.isOpen_compl.mem_nhds hq, hd.continuousAt.eventually
        (lt_mem_nhds hl)] with y hy hd'
      exact ⟨hw, fun hb => (hy hb).elim, fun _ => hd'⟩
    · refine ⟨0, ?_⟩
      filter_upwards [((hJ.continuous.comp γ.val.continuous).continuousAt.eventually
        (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds h))] with y hy
      exact ⟨by simp, fun _ => rfl, fun he => (hy he).elim⟩

/-- Keep the endpoint time and the intermediate time independent in the
tube lemma. The mean value theorem will choose the latter for each q. -/
private theorem uniformDecrease (hJ : ContDiff ℝ 1 J) (he : 0 < ε)
    (u v : C(K, X)) (m : ℝ) (bound : ∀ q, J (u q) ≤ m)
    (strong : ∀ q, J (u q) = m → 2 * ε < fderiv ℝ J (u q) (v q)) :
    ∃ s : ℝ, 0 < s ∧ ∀ q, J (u q - s • v q) ≤ m - 3 * s * ε / 2 := by
  let U : Set ((ℝ × ℝ) × K) := {p |
    J (u p.2 - p.1.1 • v p.2) < m - 3 * p.1.1 * ε / 2 ∨
    3 * ε / 2 < fderiv ℝ J (u p.2 - p.1.2 • v p.2) (v p.2)}
  have ho : IsOpen U := by
    have hu : Continuous (fun p : (ℝ × ℝ) × K => u p.2) := u.continuous.comp continuous_snd
    have hv : Continuous (fun p : (ℝ × ℝ) × K => v p.2) := v.continuous.comp continuous_snd
    refine IsOpen.union (isOpen_lt (hJ.continuous.comp
      (hu.sub (continuous_fst.fst.smul hv))) ?_)
      (isOpen_lt continuous_const (((hJ.continuous_fderiv one_ne_zero).comp
        (hu.sub (continuous_fst.snd.smul hv))).clm_apply hv))
    fun_prop
  have hsub : ({(0, 0)} : Set (ℝ × ℝ)) ×ˢ (univ : Set K) ⊆ U := by
    rintro ⟨p,q⟩ ⟨hp,_⟩
    change p = (0,0) at hp
    subst p
    simp only [U, mem_ofPred_eq, zero_smul, sub_zero, mul_zero, zero_mul, zero_div]
    rcases (bound q).lt_or_eq with h|h
    · exact Or.inl h
    · exact Or.inr (by linarith [strong q h])
  obtain ⟨W,V,hW,_,h0,hV,hWV⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ ho hsub
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds (h0 (mem_singleton _)))
  obtain ⟨s,hs,hsr⟩ := exists_between hr
  refine ⟨s,hs,fun q => ?_⟩
  let f : ℝ → ℝ := fun t => J (u q - t • v q)
  let d : ℝ → ℝ := fun t => -fderiv ℝ J (u q - t • v q) (v q)
  have hd : ∀ t, HasDerivAt f (d t) t := by
    intro t
    have ht : HasDerivAt (fun z : ℝ => u q - z • v q) (-(v q)) t := by
      simpa using (((hasDerivAt_id' t).smul_const (v q)).const_sub (u q))
    simpa only [Function.comp_def, map_neg, f, d] using
      ((hJ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t ht)
  obtain ⟨t,ht,heq⟩ := exists_hasDerivAt_eq_slope f d hs
    (continuous_iff_continuousAt.mpr fun z => (hd z).continuousAt).continuousOn (fun z _ => hd z)
  have hw : (s,t) ∈ W := by
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq]
    simp only [Real.dist_eq, sub_zero, abs_of_pos hs, abs_of_pos ht.1]
    exact max_lt hsr (ht.2.trans hsr)
  have hh : ((s,t),q) ∈ U := hWV ⟨hw,hV (mem_univ q)⟩
  rcases hh with h|h
  · exact h.le
  · change 3 * ε / 2 < fderiv ℝ J (u q - t • v q) (v q) at h
    simp only [f, d, zero_smul, sub_zero] at heq
    rw [eq_div_iff hs.ne'] at heq
    linarith [bound q, mul_lt_mul_of_pos_right h hs]

theorem mapDescent [CompleteSpace X] {B : Set K} {g : C(↥B, X)} {J : X → ℝ} (hJ : ContDiff ℝ 1 J) (hb : B.Nonempty)
    (hc : IsClosed B) (γ : FixedBoundary B g) {ε : ℝ} (he : 0 < ε)
    (gap : ∀ b : B, J (g b) < maxEnergy J γ)
    (large : ∀ q : K, J (γ.val q) = maxEnergy J γ →
      2 * ε < ‖fderiv ℝ J (γ.val q)‖) :
    ∃ s : ℝ, 0 < s ∧ ∃ η : FixedBoundary B g,
      dist η γ ≤ s ∧ maxEnergy J η ≤ maxEnergy J γ - 3 * s * ε / 2 := by
  let _ : Nonempty K := ⟨hb.choose⟩
  obtain ⟨v,hv⟩ := descentField hJ hc γ gap large
  obtain ⟨s,hs,hsq⟩ := uniformDecrease hJ he γ.val v (maxEnergy J γ)
    (fun q => (maxEnergy_isGreatest hJ.continuous γ).2 ⟨q,rfl⟩) (fun q => (hv q).2.2)
  let η : FixedBoundary B g :=
    ⟨⟨fun q => γ.val q - s • v q, γ.val.continuous.sub (continuous_const.smul v.continuous)⟩,
      fun b => by
        change γ.val b - s • v b = g b
        rw [(hv b).2.1 b.property, smul_zero, sub_zero, γ.property b]⟩
  refine ⟨s, hs, η, (ContinuousMap.dist_le (f := η.val) (g := γ.val) hs.le).mpr ?_, ?_⟩
  · intro q
    change dist (γ.val q - s • v q) (γ.val q) ≤ s
    rw [dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg, norm_smul,
      Real.norm_of_nonneg hs.le]
    exact mul_le_of_le_one_right hs.le (hv q).1
  · obtain ⟨q, hq⟩ := (maxEnergy_isGreatest hJ.continuous η).1
    rw [← hq]
    exact hsq q

end FourVolumeAnalysis.AN17
