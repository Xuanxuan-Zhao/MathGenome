import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.D02_SYMMETRIES
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.PainleveTransfers
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.DegenerateIII
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.DegenerateV

open Filter Topology
namespace JointExpansions.AN14.Painleve

theorem symmetries : Spec.symmetries := by
  refine ⟨Transfer.geometry, Transfer.germs, Transfer.recover, ?_⟩
  intro x
  simp [Transfer.sphere, Transfer.Y, Transfer.X]

/-- Use the same cover coordinate as for V by pulling back along doubling. -/
private theorem liftIII (p : Parameters) (b : ℂ) (y : ℂ → ℂ)
    (hβ : p.β = 0) (hδ : p.δ = 0) (hy : RegularAt .III p (Complex.exp b) y) :
    ∃ f : ℂ → ℂ, Meromorphic f ∧ f =ᶠ[𝓝 b] y ∘ Complex.exp := by
  obtain ⟨_, u, _, _, _, _, _, hm, he⟩ :=
    degenerateIII p _ y hβ hδ hy (2*b) (by rw [mul_div_cancel_left₀ _ two_ne_zero])
  refine ⟨(fun t : ℂ => 1 / (Complex.exp (t/2) * u t)) ∘ (fun z => 2*z), ?_, ?_⟩
  · intro t
    exact (hm (2*t)).comp_analyticAt (g := fun z => 2*z) (by fun_prop)
  · have ht : Tendsto (fun z : ℂ => 2*z) (𝓝 b) (𝓝 (2*b)) :=
      (continuous_const.mul continuous_id).continuousAt
    filter_upwards [ht.eventually he] with t h
    have hcancel : 2 * t / 2 = t := by ring
    simpa only [Function.comp_apply, hcancel] using h

theorem integrableCases : Spec.integrableCases := by
  refine ⟨inferInstance, Complex.isCoveringMap_exp, ?_⟩
  intro q p a y hc hy b hb
  subst a
  rcases hc with ⟨rfl, h | h⟩ | ⟨rfl, hγ, hδ⟩
  · exact liftIII p b y h.1 h.2 hy
  · have hg := (Transfer.germs .iii p (Complex.exp b) y hy
      (Complex.exp_ne_zero b)).1
    obtain ⟨f, hm, he⟩ := liftIII (Transfer.params .iii p) b (Transfer.pull .iii y)
      (by simp [Transfer.params, h.1]) (by simp [Transfer.params, h.2]) hg
    refine ⟨f⁻¹, hm.inv, ?_⟩
    filter_upwards [he] with t ht
    simp [ht, Transfer.pull, Transfer.X]
  · obtain ⟨_, u, _, _, _, _, hm, he⟩ := degenerateV p b y hγ hδ hy
    exact ⟨fun t => 1 + (u t)⁻¹, hm, he⟩

end JointExpansions.AN14.Painleve
