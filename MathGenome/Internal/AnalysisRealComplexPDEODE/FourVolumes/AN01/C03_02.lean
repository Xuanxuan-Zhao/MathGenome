import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.C02_01
import Mathlib.Analysis.SpecificLimits.Basic

namespace FourVolumes.AN01

private theorem punctured_limit_iff {K : Type*} [NormedAddCommGroup K]
    (criterion : ∀ u : ℕ → K, (∃ x : K, ∀ ε : ℝ, ε > 0 → ∃ N, ∀ n ≥ N, ‖u n - x‖ < ε) ↔
      ∀ ε : ℝ, ε > 0 → ∃ N, ∀ n ≥ N, ∀ m ≥ N, ‖u n - u m‖ < ε)
    {X : Type*} [MetricSpace X] (E : Set X) (a : X) (f : E → K)
    (ha : ∀ r : ℝ, 0 < r → ∃ x : E, 0 < dist (x : X) a ∧ dist (x : X) a < r) :
    (∃ L : K, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x : E, 0 < dist (x : X) a → dist (x : X) a < δ → ‖f x - L‖ < ε) ↔
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x y : E, 0 < dist (x : X) a → dist (x : X) a < δ →
        0 < dist (y : X) a → dist (y : X) a < δ → ‖f x - f y‖ < ε := by
  constructor
  · rintro ⟨L, hL⟩ ε hε
    obtain ⟨δ, hδ, h⟩ := hL _ (half_pos hε)
    refine ⟨δ, hδ, fun x y hx hx' hy hy' => ?_⟩
    rw [← dist_eq_norm]
    apply lt_of_le_of_lt (dist_triangle_right _ _ L)
    rw [dist_eq_norm, dist_eq_norm]
    exact (add_lt_add (h x hx hx') (h y hy hy')).trans_eq (add_halves ε)
  · intro h
    choose u hu using fun n : ℕ => ha (1 / ((n : ℝ) + 1)) (by positivity)
    have near (δ : ℝ) (hδ : 0 < δ) :
        ∃ N : ℕ, ∀ n ≥ N, dist (u n : X) a < δ := by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
          (gt_mem_nhds hδ))
      exact ⟨N, fun n hn => (hu n).2.trans (hN n hn)⟩
    have conv := (criterion (fun n => f (u n))).2
    obtain ⟨L, hL⟩ := conv (by
      intro ε hε
      obtain ⟨δ, hδ, pair⟩ := h ε hε
      obtain ⟨N, hN⟩ := near δ hδ
      exact ⟨N, fun n hn m hm =>
        pair _ _ (hu n).1 (hN n hn) (hu m).1 (hN m hm)⟩)
    refine ⟨L, fun ε hε => ?_⟩
    obtain ⟨δ, hδ, pair⟩ := h _ (half_pos hε)
    obtain ⟨N, hN⟩ := near δ hδ
    obtain ⟨M, hM⟩ := hL _ (half_pos hε)
    refine ⟨δ, hδ, fun x hx hx' => ?_⟩
    let n := max N M
    rw [← dist_eq_norm]
    apply lt_of_le_of_lt (dist_triangle _ (f (u n)) _)
    rw [dist_eq_norm, dist_eq_norm]
    exact (add_lt_add (pair x (u n) hx hx' (hu n).1 (hN n (le_max_left N M)))
      (hM n (le_max_right N M))).trans_eq (add_halves ε)

theorem real_punctured_limit_iff_small_oscillation
    {X : Type*} [MetricSpace X] (E : Set X) (a : X) (f : E → ℝ)
    (ha : ∀ r : ℝ, 0 < r → ∃ x : E, 0 < dist (x : X) a ∧ dist (x : X) a < r) :
    (∃ L : ℝ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x : E, 0 < dist (x : X) a → dist (x : X) a < δ → ‖f x - L‖ < ε) ↔
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x y : E, 0 < dist (x : X) a → dist (x : X) a < δ →
        0 < dist (y : X) a → dist (y : X) a < δ → ‖f x - f y‖ < ε :=
  punctured_limit_iff real_cauchy_criterion E a f ha

theorem complex_punctured_limit_iff_small_oscillation
    {X : Type*} [MetricSpace X] (E : Set X) (a : X) (f : E → ℂ)
    (ha : ∀ r : ℝ, 0 < r → ∃ x : E, 0 < dist (x : X) a ∧ dist (x : X) a < r) :
    (∃ L : ℂ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x : E, 0 < dist (x : X) a → dist (x : X) a < δ → ‖f x - L‖ < ε) ↔
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x y : E, 0 < dist (x : X) a → dist (x : X) a < δ →
        0 < dist (y : X) a → dist (y : X) a < δ → ‖f x - f y‖ < ε :=
  punctured_limit_iff complex_cauchy_criterion E a f ha

end FourVolumes.AN01
