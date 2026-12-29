import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C04_01
import MathGenome.ODEDynamics.Topics.D13Unified.Ch07

open D13Unified
open scoped Matrix.Norms.Operator
namespace FourVolumes.EQ02.C04_01

theorem initialValue : Specs.FourVolumes.EQ02.C04_01.initialValue := by
  intro 𝕂 _ n I A b s ξ h hs
  obtain ⟨_, hx, hd, hc, hu, _⟩ :=
    Ch07.VariationConstants.variation_of_constants 𝕂 n I A b s ξ hs h.2.1 h.2.2
  refine ⟨_, ⟨⟨hc, hd⟩, hs, hx⟩, ?_⟩
  intro y hy
  exact hu y hy.1.1.continuousOn hy.2.2 hy.1.2

theorem evaluationEquiv : Specs.FourVolumes.EQ02.C04_01.evaluationEquiv := by
  intro 𝕂 _ n I A s hI hA
  have data : LinearSystemData I A 0 := ⟨hI, hA, continuousOn_const⟩
  have bij : Function.Bijective (solutionEvaluation I A s) := by
    constructor
    · intro u v huv
      change u.val s = v.val s at huv
      obtain ⟨x, hx, ex⟩ := u.property
      obtain ⟨y, hy, ey⟩ := v.property
      obtain ⟨z, _, unique⟩ := initialValue I A 0 s (v.val s) data s.property
      have xz := unique x ⟨hx, s.property, (ex s).trans huv⟩
      have yz := unique y ⟨hy, s.property, ey s⟩
      apply Subtype.ext
      funext t
      exact (ex t).symm.trans ((xz t.property).trans ((yz t.property).symm.trans (ey t)))
    · intro ξ
      obtain ⟨x, hx, _⟩ := initialValue I A 0 s ξ data s.property
      exact ⟨⟨fun t => x t, x, hx.1, fun _ => rfl⟩, hx.2.2⟩
  exact ⟨LinearEquiv.ofBijective (solutionEvaluation I A s) bij, rfl⟩

end FourVolumes.EQ02.C04_01
