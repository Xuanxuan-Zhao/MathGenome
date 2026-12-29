import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ACVector
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ACRules
import Mathlib.Analysis.Calculus.Deriv.Mul

open Set MeasureTheory Filter
namespace FourVolumes.EQ02
open ACVector

private theorem recoverGiven {x v : ℝ → ℝ} {s b : ℝ}
    (hx : AbsolutelyContinuousOnInterval x s b)
    (hd : ∀ᵐ r ∂volume.restrict (uIcc s b), HasDerivAt x (v r) r) :
    x b = x s + ∫ r in s..b, v r := by
  obtain ⟨w, hw, hp⟩ := ac_recovery hx
  have he : w =ᵐ[volume.restrict (uIcc s b)] v := by
    filter_upwards [hw, hd] with r hr hr'
    exact hr.unique hr'
  exact (primitive_change_velocity ordConnected_uIcc hp he s left_mem_uIcc b right_mem_uIcc).2

private theorem forcedZero {x f : ℝ → ℝ} {s b : ℝ}
    (hf : ∀ z, f z * z + z * f z = -2 * |z|)
    (hs : x s = 0) (hsb : s ≤ b)
    (hx : AbsolutelyContinuousOnInterval x s b)
    (hd : ∀ᵐ r ∂volume.restrict (uIcc s b), HasDerivAt x (f (x r)) r) :
    ∀ t ∈ uIcc s b, x t = 0 := by
  intro t ht
  have hst := (uIcc_of_le hsb ▸ ht : t ∈ Icc s b).1
  have sub := ordConnected_uIcc.uIcc_subset (left_mem_uIcc (a := s) (b := b)) ht
  have hsq : ∀ᵐ r ∂volume.restrict (uIcc s t),
      HasDerivAt (fun u => x u * x u) (-2 * |x r|) r := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sub hd] with r hr
    rw [← hf]
    exact hr.mul hr
  have he := recoverGiven (v := fun r => -2 * |x r|) ((hx.mono sub).mul (hx.mono sub)) hsq
  have hi : (∫ r in s..t, -2 * |x r|) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hst]
    exact integral_nonpos_of_ae (Eventually.of_forall fun r =>
      mul_nonpos_of_nonpos_of_nonneg (by norm_num) (abs_nonneg _))
  simp only [Pi.mul_apply, hs, zero_mul, zero_add] at he
  exact mul_self_eq_zero.mp (le_antisymm (he.trans_le hi) (mul_self_nonneg _))

theorem inwardField :
  let f : ℝ → ℝ := fun z => if z ≤ 0 then 1 else -1
  let g : ℝ → ℝ := fun z => if z = 0 then 0 else f z
  Antitone f ∧ Antitone g ∧
    ∀ (I : Set ℝ) (s : ℝ), s ∈ I → (∃ b ∈ I, s < b) → OrdConnected I →
      (¬ ∃ x, ACIVP univ (fun _ => f) I x s 0) ∧
      (¬ ∃ x, ClassicalIVP univ (fun _ => f) I x s 0) ∧
      ACIVP univ (fun _ => g) I (fun _ => 0) s 0 ∧
      ClassicalIVP univ (fun _ => g) I (fun _ => 0) s 0 ∧
      ∀ x, ACIVP univ (fun _ => g) I x s 0 → ∀ t ∈ I, s ≤ t → x t = 0
    := by
  intro f g
  have hf : ∀ z, f z * z + z * f z = -2 * |z| := by
    intro z
    by_cases h : z ≤ 0
    · simp [f, h, abs_of_nonpos h]; ring
    · simp [f, h, abs_of_pos (lt_of_not_ge h)]; ring
  have hg : ∀ z, g z * z + z * g z = -2 * |z| := by
    intro z
    by_cases h : z = 0
    · simp [h]
    · simpa [g, h] using hf z
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    unfold f
    split_ifs <;> linarith
  · intro a b hab
    unfold g f
    split_ifs <;> linarith +splitNe
  intro I s hs hb hI
  obtain ⟨b, hb, hsb⟩ := hb
  have si : SolutionInterval I := ⟨hI, s, hs, b, hb, hsb.ne⟩
  have sub := hI.uIcc_subset hs hb
  have impossible : ∀ x : ℝ → ℝ, x s = 0 → AbsolutelyContinuousOnInterval x s b →
      (∀ᵐ r ∂volume.restrict (uIcc s b), HasDerivAt x (f (x r)) r) → False := by
    intro x h0 hx hd
    have hz := forcedZero hf h0 hsb.le hx hd
    have he := recoverGiven (v := fun _ => 1) hx (by
      filter_upwards [hd, ae_restrict_mem measurableSet_uIcc] with r hr hr'
      simpa [f, hz r hr'] using hr)
    rw [hz b right_mem_uIcc, h0, intervalIntegral.integral_const, smul_eq_mul] at he
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, ⟨_, _, hx, hd⟩, _, h0⟩
    exact impossible x h0 (hx s b sub) (ae_restrict_of_ae_restrict_of_subset sub hd)
  · rintro ⟨x, ⟨_, _, hc, hv, hd⟩, _, h0⟩
    have hi := (hv.mono sub).intervalIntegrable (μ := volume)
    suffices h : ∀ t ∈ uIcc s b, x t = x s + ∫ r in s..t, f (x r) by
      exact (ac_of_primitive (x := x) hi h).elim (impossible x h0)
    intro t ht
    have hst := (uIcc_of_le hsb.le ▸ ht : t ∈ Icc s b).1
    have st := hI.uIcc_subset hs (sub ht)
    have it := (hv.mono st).intervalIntegrable (μ := volume)
    rw [uIcc_of_le hst] at st
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst (hc.mono st) _ it]
    · ring
    · intro r hr
      exact (hd r (st (Ioo_subset_Icc_self hr))).hasDerivAt
        (mem_of_superset (Icc_mem_nhds hr.1 hr.2) st)
  · refine ⟨⟨si, fun _ _ => trivial, ?_, ?_⟩, hs, rfl⟩
    · intro a c _
      exact (ac_of_primitive (x := fun _ => (0 : ℝ)) (v := fun _ => 0)
        intervalIntegrable_const (by simp)).1
    · exact Eventually.of_forall fun t => by simpa [g] using hasDerivAt_const t (0 : ℝ)
  · refine ⟨⟨si, fun _ _ => trivial, continuousOn_const, continuousOn_const, ?_⟩, hs, rfl⟩
    intro t _
    simpa [g] using (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt (s := I)
  · rintro x ⟨⟨_, _, hx, hd⟩, _, h0⟩ t ht hst
    have st := hI.uIcc_subset hs ht
    exact forcedZero hg h0 hst (hx s t st)
      (ae_restrict_of_ae_restrict_of_subset st hd) t right_mem_uIcc

end FourVolumes.EQ02
