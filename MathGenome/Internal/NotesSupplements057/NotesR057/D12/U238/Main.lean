import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D12.U238.Main
import Mathlib.Analysis.Real.Sqrt

namespace D12Complex.CuspExample

/-- R057-D12-238. The first coordinate controls the inverse even at the cusp. -/
lemma norm_inverseParameter (p : ℂ × ℂ) (hp : p ∈ affineCusp) :
    ‖inverseParameter p‖ = Real.sqrt ‖p.1‖ := by
  have h : inverseParameter p ^ 2 = p.1 := congrArg Prod.fst (inverse_right p hp)
  rw [← h, norm_pow, Real.sqrt_sq (norm_nonneg _)]

/-- R057-D12-238. Continuity of the inverse on the affine cusp. -/
theorem inverseParameter_continuousOn : ContinuousOn inverseParameter affineCusp := by
  intro p hp
  by_cases hx : p.1 = 0
  · have hn : ContinuousWithinAt (fun q => ‖inverseParameter q‖) affineCusp p :=
      (continuous_fst.norm.sqrt.continuousWithinAt).congr_of_mem norm_inverseParameter hp
    have hz : inverseParameter p = 0 := by
      rw [coordinates_zero hp hx, inverse_at_origin]
    rw [ContinuousWithinAt, hz, tendsto_zero_iff_norm_tendsto_zero]
    simpa only [ContinuousWithinAt, hz, norm_zero] using hn
  · have hdiv : ContinuousAt (fun q : ℂ × ℂ => q.2 / q.1) p :=
      continuousAt_snd.div continuousAt_fst hx
    refine hdiv.continuousWithinAt.congr_of_mem ?_ hp
    intro q _
    by_cases hq : q.1 = 0 <;> simp [inverseParameter, hq]

end D12Complex.CuspExample
