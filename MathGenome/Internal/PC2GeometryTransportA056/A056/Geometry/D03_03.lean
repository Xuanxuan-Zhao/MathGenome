import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.D03_03
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GIncidenceDrawing
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.D03_02
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace A056

private lemma cubeRootBound {e n m : ℝ} (he : 0 ≤ e) (hn : 0 ≤ n) (hm : 0 ≤ m)
    (h : e^3 ≤ 32 * n^2 * m^2) :
    e ≤ (32 : ℝ) ^ (1 / 3 : ℝ) * n ^ (2 / 3 : ℝ) * m ^ (2 / 3 : ℝ) := by
  apply (pow_le_pow_iff_left₀ he (by positivity) (show (3 : ℕ) ≠ 0 by decide)).mp
  rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 32),
    ← Real.rpow_mul_natCast hn, ← Real.rpow_mul_natCast hm]
  norm_num
  exact h

private lemma twiceCrossings {c m : ℕ} (h : c ≤ m.choose 2) :
    2 * (c : ℝ) ≤ (m : ℝ)^2 := by
  have h' : 2 * c ≤ m^2 := by
    rw [Nat.choose_two_right] at h
    rw [sq]
    exact le_trans (show 2 * c ≤ m * (m - 1) by omega)
      (Nat.mul_le_mul_left m (Nat.sub_le _ _))
  exact_mod_cast h'

/-- GEO-04 D03.03, including the empty configurations. -/
theorem szemerediTrotter : D03_03Spec.szemerediTrotter := by
  intro P L
  by_cases hp : P = ∅
  · rw [show incidenceCount P L = 0 by simp [hp, incidenceCount], Nat.cast_zero]
    positivity
  have hn := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hp)
  obtain ⟨G, _, hi, D, _, hg, _, hc⟩ := incidenceDrawing P L
  have hi' : (incidenceCount P L : ℝ) ≤ (G.edgeSet.ncard : ℝ) + L.card := by
    exact_mod_cast hi
  by_cases hd : 4 * P.card ≤ G.edgeSet.ncard
  · have hv : Nat.card ↥P = P.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    have h := D.crossingLemma hg (by rw [hv]; exact hn)
      (by rw [hv, Nat.card_coe_set_eq]; exact hd)
    rw [hv, Nat.card_coe_set_eq] at h
    have hpos : (0 : ℝ) < P.card := by exact_mod_cast hn
    have cube : (G.edgeSet.ncard : ℝ)^3 ≤ 32 * (P.card : ℝ)^2 * (L.card : ℝ)^2 := by
      apply ((div_le_iff₀ (by positivity)).mp h).trans
      linarith only [mul_le_mul_of_nonneg_left (twiceCrossings hc)
        (sq_nonneg (P.card : ℝ))]
    linarith only [hi', hpos, cubeRootBound (by positivity) (by positivity) (by positivity) cube]
  · have hs : (G.edgeSet.ncard : ℝ) < 4 * P.card := by exact_mod_cast lt_of_not_ge hd
    apply le_trans _ (le_add_of_nonneg_right (by positivity))
    linarith only [hi', hs]

end A056
