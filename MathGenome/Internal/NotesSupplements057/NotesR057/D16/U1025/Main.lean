import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D16.U1025.Main
import MathGenome.Internal.NotesSupplements057.NotesR057.D16.U1025.Convex
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.TraceIdeals.WeylSumsProducts

universe u
namespace NotesR057.D16.U1025
open Finset ExpandedFA TraceIdeals CompactSpectral.SingularApproximation

private theorem bounds_of_prefix {a b : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (h : ∀ n, (∑ i ∈ range n, a i) ≤ ∑ i ∈ range n, b i) : Spec.SumBounds a b := by
  refine ⟨h, ?_, ?_⟩
  · rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat]
    apply iSup_mono
    intro n
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => ha i),
        ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hb i)]
    exact ENNReal.ofReal_le_ofReal (h n)
  · intro hs
    have bound (n : ℕ) : (∑ i ∈ range n, a i) ≤ ∑' i, b i :=
      (h n).trans (hs.sum_le_tsum _ fun i _ => hb i)
    exact ⟨summable_of_sum_range_le ha bound, Real.tsum_le_of_sum_range_le ha bound⟩

private theorem comparisons_of_products {x y : ℕ → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (ha : Antitone x)
    (h : ∀ n, (∏ i ∈ range n, x i) ≤ ∏ i ∈ range n, y i) : Spec.Comparisons x y := by
  unfold Spec.Comparisons
  suffices general : ∀ g : ℝ → ℝ, g 0 = 0 → (∀ t, 0 ≤ t → 0 ≤ g t) →
      Monotone (fun t => g (Real.exp t)) →
      ConvexOn ℝ Set.univ (fun t => g (Real.exp t)) →
      Spec.SumBounds (fun j => g (x j)) (fun j => g (y j)) by
    refine ⟨general, ?_⟩
    intro p hp
    have he : (fun t => Real.exp t ^ p) = fun t => Real.exp (p * t) := by
      funext t
      rw [← Real.exp_mul, mul_comm]
    apply general (fun t => t ^ p) (Real.zero_rpow hp.ne')
      (fun t ht => Real.rpow_nonneg ht p)
    · rw [he]
      exact fun _ _ hab => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab hp.le)
    · rw [he]
      exact convexOn_exp.comp_linearMap (LinearMap.mul ℝ ℝ p)
  intro g hg hn hm hc
  exact bounds_of_prefix (fun i => hn _ (hx i)) (fun i => hn _ (hy i))
    (fun n => log_majorization_bridge n x y (fun i _ => hx i) (fun i _ => hy i)
      (ha.antitoneOn _) (fun k _ => h k) g hg hn hm hc)

theorem complex_weyl : Spec.ComplexWeyl.{u} := by
  intro H _ _ _ T hT ev hev
  exact comparisons_of_products (fun i => norm_nonneg (ev i))
    (fun i => (singular_sequence_properties ℂ H H T hT).1 (i+1) (Nat.succ_pos i))
    hev.1 (WeylSumsProducts.eigenvalue_prefix_products T hT ev hev)

theorem real_weyl : Spec.RealWeyl.{u} := by
  intro H _ _ _ T hT ev hev
  exact comparisons_of_products (fun i => norm_nonneg (ev i))
    (fun i => (singular_sequence_properties ℝ H H T hT).1 (i+1) (Nat.succ_pos i))
    hev.1 (WeylSumsProducts.Real.weyl_prefix_products H T hT ev hev)

end NotesR057.D16.U1025
