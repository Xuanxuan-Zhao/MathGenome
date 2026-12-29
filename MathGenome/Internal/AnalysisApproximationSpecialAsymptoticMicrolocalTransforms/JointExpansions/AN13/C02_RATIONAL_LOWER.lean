import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C02_RATIONAL_LOWER
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C02_RATIONAL_PERTURBATION
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith

namespace JointExpansions.AN13
open Polynomial

private theorem impossibleAlternation {d : ℕ} (w : ℝ[X]) (hd : w.natDegree ≤ d)
    (x : Fin (d + 2) → ℝ) (hx : StrictMono x)
    (ha : ∀ i : Fin (d + 1), w.eval (x i.castSucc) * w.eval (x i.succ) < 0) :
    False := by
  have gap (i : Fin (d + 1)) :
      ∃ z ∈ Set.Ioo (x i.castSucc) (x i.succ), w.eval z = 0 := by
    have h : x i.castSucc ≤ x i.succ := (hx Fin.castSucc_lt_succ).le
    rcases mul_neg_iff.mp (ha i) with ⟨hp, hn⟩ | ⟨hn, hp⟩
    · exact intermediate_value_Ioo' h w.continuousOn ⟨hn, hp⟩
    · exact intermediate_value_Ioo h w.continuousOn ⟨hn, hp⟩
  choose z hz he using gap
  have mono : StrictMono z := by
    intro i j hij
    have mid : i.succ ≤ j.castSucc := hij
    exact (hz i).2.trans_le ((hx.monotone mid).trans (hz j).1.le)
  have hw := eq_zero_of_natDegree_lt_card_of_eval_eq_zero w mono.injective he
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_of_le hd)
  simpa [hw] using ha 0

private theorem transferSign {u v t y η : ℝ} (h : η ≤ |u - v|)
    (ht : |u - t| < η) (hs : Real.sign (t - v) = Real.sign y) :
    (0 < u - v → 0 < y) ∧ (u - v < 0 → y < 0) := by
  obtain ⟨hl, hr⟩ := abs_lt.mp ht
  constructor
  · intro hp
    rw [abs_of_pos hp] at h
    rw [Real.sign_of_pos (show 0 < t - v by linarith)] at hs
    rcases lt_trichotomy y 0 with hy | hy | hy
    · rw [Real.sign_of_neg hy] at hs
      linarith
    · simp [hy] at hs
    · exact hy
  · intro hn
    rw [abs_of_neg hn] at h
    rw [Real.sign_of_neg (show t - v < 0 by linarith)] at hs
    rcases lt_trichotomy y 0 with hy | hy | hy
    · exact hy
    · simp [hy] at hs
    · rw [Real.sign_of_pos hy] at hs
      linarith

theorem rationalLower {a b : ℝ} (hab : a < b) {m n : ℕ} (f r : C(Set.Icc a b, ℝ))
    (hr : r ∈ rationalClass a b m n) {η : ℝ} (_hη : 0 < η)
    (x : Fin (m + n - rationalDefect m n r + 2) → Set.Icc a b)
    (hx : StrictMono x) (hmag : ∀ i, η ≤ |f (x i) - r (x i)|)
    (halt : ∀ i : Fin (m + n - rationalDefect m n r + 1),
      (f (x i.castSucc) - r (x i.castSucc)) * (f (x i.succ) - r (x i.succ)) < 0) :
    η ≤ Metric.infDist f (rationalClass a b m n) := by
  apply (Metric.le_infDist ⟨r, hr⟩).mpr
  intro g hg
  rw [dist_eq_norm]
  by_contra! hsmall
  obtain ⟨p, q, hred⟩ := hr
  obtain ⟨w, hd, hs⟩ := rationalVariationSign hab hred g hg
  rw [← rationalDefectEq hab hred] at hd
  have err (i) : |f (x i) - g (x i)| < η := by
    simpa only [ContinuousMap.sub_apply, Real.norm_eq_abs] using
      ((f - g).norm_coe_le_norm (x i)).trans_lt hsmall
  have signs (i) := transferSign (hmag i) (err i) (hs (x i))
  apply impossibleAlternation w hd (fun i => (x i).val) (fun _ _ h => hx h)
  intro i
  rcases mul_neg_iff.mp (halt i) with ⟨hp, hn⟩ | ⟨hn, hp⟩
  · exact mul_neg_of_pos_of_neg ((signs _).1 hp) ((signs _).2 hn)
  · exact mul_neg_of_neg_of_pos ((signs _).2 hn) ((signs _).1 hp)

end JointExpansions.AN13
