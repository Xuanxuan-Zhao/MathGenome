import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C06_CYLINDER_ZEROS
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.BesselReality
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.ZeroIndex
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C05_BESSEL_RECURRENCES
import Batteries.Tactic.OpenPrivate

open Complex Set
noncomputable section
namespace JointExpansions.AN14

open private jr from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.CylinderGaps
open private root from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.ZeroIndex

private def weighted (p α : ℝ) (z : ℂ) := z ^ (p : ℂ) * besselJ α z

private lemma atOrigin (α : ℝ) (h : 0 < α) :
    ContinuousAt (fun x : ℝ => (weighted α α x).re) 0 ∧ weighted α α 0 = 0 := by
  have c := continuous_ofReal_cpow_const (y := (α : ℂ)) (by simpa)
  have e : ∀ x : ℝ, weighted α α x =
      (x : ℂ) ^ (α : ℂ) * (((↑(x / 2) : ℂ) ^ (α : ℂ)) * cylinderCore (-1) α x) := by
    intro x
    simp [weighted, besselJ, cylinderCore]
  constructor
  · simp_rw [e]
    have g := (cylinder_core (-1) α).1.continuousOn
    have t := continuousOn_univ.mp g
    exact (continuous_re.comp (c.mul ((c.comp (show Continuous (fun x : ℝ => x/2) by fun_prop)).mul
      (t.comp continuous_ofReal)))).continuousAt
  · simp [weighted, Complex.zero_cpow (ofReal_ne_zero.mpr h.ne')]

private lemma weightedRolle (p α β s a b : ℝ) (hs : s ≠ 0)
    (ha : 0 ≤ a) (hab : a < b)
    (ca : a = 0 → ContinuousAt (fun x : ℝ => (weighted p α x).re) 0)
    (za : weighted p α a = 0) (zb : besselJ α b = 0)
    (d : ∀ x : ℝ, 0 < x → HasDerivAt (weighted p α)
      ((s : ℂ) * (x : ℂ) ^ (p : ℂ) * besselJ β x) (x : ℂ)) :
    ∃ x ∈ Ioo a b, besselJ β x = 0 := by
  let f := fun x : ℝ => (weighted p α x).re
  let g := fun x : ℝ => ((s : ℂ) * (x : ℂ) ^ (p : ℂ) * besselJ β x).re
  have D : ∀ x : ℝ, 0 < x → HasDerivAt f (g x) x :=
    fun x hx => (d x hx).real_of_complex
  have C : ContinuousOn f (Icc a b) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    rcases (ha.trans hx.1).eq_or_lt with h|h
    · subst x
      exact ca (le_antisymm hx.1 ha)
    exact (D x h).continuousAt
  have E : f a = f b := by
    unfold f
    rw [za]
    simp [weighted, zb]
  obtain ⟨x,hx,hg⟩ := exists_hasDerivAt_eq_zero (f' := g) hab C E
    (fun x hx => D x (ha.trans_lt hx.1))
  have xp := ha.trans_lt hx.1
  refine ⟨x,hx,(jr β x xp).mp ?_⟩
  unfold g at hg
  rw [← ofReal_cpow xp.le, ← ofReal_mul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at hg
  exact (mul_eq_zero.mp hg).resolve_left (mul_ne_zero hs (Real.rpow_pos_of_pos xp p).ne')

private lemma nextBound {ν x : ℝ} (h : -1 < ν) {k : ℕ} (hk : 1 ≤ k)
    (hx : jZero ν k < x) (hz : besselJ ν x = 0) : jZero ν (k+1) ≤ x := by
  obtain ⟨m,hm,rfl⟩ := ((jZero_enum ν h).2 x).mp ⟨(root h hk).1.trans hx,hz⟩
  have sm := (jZero_enum ν h).1
  have l : k < m := lt_of_not_ge fun e => hx.not_ge (sm.monotoneOn hm hk e)
  exact sm.monotoneOn (show 1 ≤ k+1 by omega) hm l

private lemma upGap {ν a b : ℝ} (ha : 0 < a) (hab : a < b)
    (za : besselJ ν a = 0) (zb : besselJ ν b = 0) :
    ∃ x ∈ Ioo a b, besselJ ↑(ν+1 : ℝ) x = 0 := by
  refine weightedRolle (-ν) ν (ν+1) (-1) a b (by norm_num) ha.le hab
    (fun h => (ha.ne' h).elim) (by simp [weighted, za]) zb ?_
  intro x hx
  unfold weighted
  simpa only [ofReal_neg, ofReal_add, ofReal_one] using
    (bessel_recurrences.1 ν x (ofReal_mem_slitPlane.mpr hx)).1

private lemma downGap {ν a b : ℝ} (hν : -1 < ν) (ha : 0 ≤ a) (hab : a < b)
    (za : a = 0 ∨ besselJ ↑(ν+1 : ℝ) a = 0) (zb : besselJ ↑(ν+1 : ℝ) b = 0) :
    ∃ x ∈ Ioo a b, besselJ ν x = 0 := by
  have origin := atOrigin (ν+1) (by linarith)
  refine weightedRolle (ν+1) (ν+1) ν 1 a b one_ne_zero ha hab
    (fun _ => origin.1) ?_ zb ?_
  · rcases za with rfl | z
    · simpa using origin.2
    simp only [weighted,z,mul_zero]
  intro x hx
  unfold weighted
  simpa only [ofReal_add, ofReal_one, add_sub_cancel_right] using
    (bessel_recurrences.1 ↑(ν+1 : ℝ) x (ofReal_mem_slitPlane.mpr hx)).2.1

private lemma firstBound {ν x : ℝ} (h : -1 < ν) (hx : 0 < x)
    (hz : besselJ ν x = 0) : jZero ν 1 ≤ x := by
  obtain ⟨m,hm,rfl⟩ := ((jZero_enum ν h).2 x).mp ⟨hx,hz⟩
  exact (jZero_enum ν h).1.monotoneOn (le_refl 1) hm hm

-- Start the reverse Rolle argument at zero, then alternate the two gaps.
-- Enumeration turns each intervening root into a bound for the next index.
theorem jZero_interlace : Specs.jZero_interlace := by
  intro ν h k hk
  have h' : -1 < ν+1 := by linarith
  have gap : ∀ m : ℕ, 1 ≤ m →
      ∃ x ∈ Ioo (jZero ν m) (jZero ν (m+1)), besselJ ↑(ν+1 : ℝ) x = 0 := by
    intro m hm
    have hn : 1 ≤ m+1 := by omega
    exact upGap (root h hm).1 ((jZero_enum ν h).1 hm hn (Nat.lt_succ_self m))
      (root h hm).2 (root h hn).2
  induction k, hk using Nat.le_induction with
  | base =>
    have r := root h' (le_refl 1)
    obtain ⟨x,hx,zx⟩ := downGap h le_rfl r.1 (.inl rfl) r.2
    obtain ⟨y,hy,zy⟩ := gap 1 le_rfl
    exact ⟨(firstBound h hx.1 zx).trans_lt hx.2,
      (firstBound h' ((root h (le_refl 1)).1.trans hy.1) zy).trans_lt hy.2⟩
  | succ m hm ih =>
    have hn : 1 ≤ m+1 := by omega
    obtain ⟨x,hx,zx⟩ := downGap h (root h' hm).1.le
      ((jZero_enum (ν+1) h').1 hm hn (Nat.lt_succ_self m))
      (.inr (root h' hm).2) (root h' hn).2
    obtain ⟨y,hy,zy⟩ := gap (m+1) hn
    exact ⟨(nextBound h hm (ih.1.trans hx.1) zx).trans_lt hx.2,
      (nextBound h' hm (ih.2.trans hy.1) zy).trans_lt hy.2⟩

theorem cylinder_zeros : Specs.cylinder_zeros := by
  refine ⟨?_, besselReality, jZero_enum, jZero_interlace, zeroIndex, cylinder_simple, cylinder_gap⟩
  intro ν _
  refine ⟨(cylinder_core (-1) ν).1, ?_, fun z hz => (cylinder_expansion ν z hz).1⟩
  intro z
  simp [cylinderCore, neg_div]

end JointExpansions.AN14
