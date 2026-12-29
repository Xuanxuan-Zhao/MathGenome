import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.Best
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.RCLike.Lemmas
import MathGenome.Internal.FourierSobolev.P102.Approximation.BestExistence

namespace JointExpansions.AN13

universe u v

theorem exists_isBest_of_finiteDimensional
    {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (V : Submodule 𝕜 X) [FiniteDimensional 𝕜 V] (f : X) :
    ∃ v, IsBest f (V : Set X) v := by
  letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  haveI : FiniteDimensional ℝ (V.restrictScalars ℝ) := FiniteDimensional.trans ℝ 𝕜 V
  obtain ⟨p, hp⟩ := P102.Approximation.exists_nearest_in_finiteDimensional_subspace
    (V.restrictScalars ℝ) f
  exact ⟨p, (isBest_iff _ _ _).2 ⟨p.property, fun w hw => hp ⟨w, hw⟩⟩⟩

theorem IsBest.unique
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [StrictConvexSpace ℝ X]
    {f : X} {S : Set X} {v w : X} (hS : Convex ℝ S)
    (hv : IsBest f S v) (hw : IsBest f S w) : v = w := by
  by_contra hne
  have he : ‖f - v‖ = ‖f - w‖ := hv.2.trans hw.2.symm
  have hlt := (norm_midpoint_lt_iff he).2 (fun h => hne (sub_right_inj.mp h))
  have hle := ((isBest_iff _ _ _).1 hv).2 _ (hS.midpoint_mem hv.1 hw.1)
  have hm : f - midpoint ℝ v w = (1 / 2 : ℝ) • ((f - v) + (f - w)) := by
    simpa only [vsub_eq_sub, invOf_eq_inv, one_div, smul_add] using
      (vsub_midpoint (R := ℝ) v w f)
  rw [hm] at hle
  exact hlt.not_ge hle

end JointExpansions.AN13
