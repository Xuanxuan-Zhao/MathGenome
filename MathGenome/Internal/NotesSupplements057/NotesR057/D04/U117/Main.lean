import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D04.U117.Main
import MathGenome.Internal.MultivariableAnalysis.D04.C09.PathsLength
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue

/-! R057-D04-117. Length under continuous bijections of closed intervals. -/
open Set
open Specs.D04.C01.EuclideanInterfaces.Model
open D04.C09
namespace NotesR057.D04.U117

theorem length_reparametrize {n : ℕ} (γ : ℝ → E n) {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (h : ℝ → ℝ)
    (hc : ContinuousOn h (Icc c d)) (hb : BijOn h (Icc c d) (Icc a b)) :
    length (γ ∘ h) c d = length γ a b := by
  rw [length_eq_variation _ hcd, length_eq_variation _ hab]
  rcases hc.strictMonoOn_of_injOn_Icc' hcd hb.injOn with hm | hm
  · rw [eVariationOn.comp_eq_of_monotoneOn γ h hm.monotoneOn, hb.image_eq]
  · rw [eVariationOn.comp_eq_of_antitoneOn γ h hm.antitoneOn, hb.image_eq]

theorem singleton_lengths {n : ℕ} (γ : ℝ → E n) (a c : ℝ) (h : ℝ → ℝ) :
    length (γ ∘ h) c c = 0 ∧ length γ a a = 0 := by
  exact ⟨length_degenerate _ _, length_degenerate _ _⟩

theorem cubic_reparametrize {n : ℕ} (γ : ℝ → E n) :
    let h := fun t : ℝ => t ^ 3
    ContinuousOn h (Icc (-1) 1) ∧ BijOn h (Icc (-1) 1) (Icc (-1) 1) ∧
      HasDerivAt h 0 0 ∧ length (γ ∘ h) (-1) 1 = length γ (-1) 1 := by
  let h := fun t : ℝ => t ^ 3
  have hc : Continuous h := continuous_id.pow 3
  have hm : StrictMono h := Odd.strictMono_pow (by decide : Odd 3)
  have hb : BijOn h (Icc (-1) 1) (Icc (-1) 1) := by
    have hi : h '' Icc (-1) 1 = Icc (-1) 1 := by
      rw [hc.image_Icc_of_strictMono hm]
      norm_num [h]
    have hbImage : BijOn h (Icc (-1) 1) (h '' Icc (-1) 1) := hm.injective.bijOn_image
    rwa [hi] at hbImage
  refine ⟨hc.continuousOn, hb, ?_, length_reparametrize γ (by norm_num) (by norm_num)
    h hc.continuousOn hb⟩
  simpa [h] using hasDerivAt_pow 3 (0 : ℝ)

end NotesR057.D04.U117
