import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Operator.Basic

open Filter Topology

namespace FourVolumeAnalysis.AN17

/-- Minty's testing form. The fallback value outside the segment is irrelevant
to the scalar limit from the right at zero. -/
def MintyTestingFormSpec : Prop :=
  ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {K : Set X} (hK : Convex ℝ K) (F : K → X →L[ℝ] ℝ),
    (∀ u v : K, 0 ≤ (F v - F u) (v.val - u.val)) →
    (∀ u v : K, Tendsto (fun t : ℝ =>
      if ht : t ∈ Set.Icc (0 : ℝ) 1 then
        F ⟨u.val + t • (v.val - u.val), hK.add_smul_sub_mem u.property v.property ht⟩
          (v.val - u.val)
      else 0) (𝓝[>] 0) (𝓝 (F u (v.val - u.val)))) →
    ∀ u : K, (∀ v : K, 0 ≤ F u (v.val - u.val)) ↔
      (∀ v : K, 0 ≤ F v (v.val - u.val))

end FourVolumeAnalysis.AN17
