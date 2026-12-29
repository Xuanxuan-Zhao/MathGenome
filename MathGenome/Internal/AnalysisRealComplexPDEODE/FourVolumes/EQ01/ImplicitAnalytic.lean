import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.ImplicitAnalytic
import Mathlib.Analysis.Calculus.ImplicitContDiff

open scoped ContDiff

namespace FourVolumes.EQ01.ImplicitAnalytic

/-- Analytic implicit function theorem at an arbitrary root, over ℝ or ℂ. -/
theorem branch : Spec.branchType := by
  intro K E W F _ _ _ _ _ _ _ _ _ _ G a b hG hroot hinv
  have h : ContDiffAt K ω G (a, b) := hG.contDiffAt
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  refine ⟨h.implicitFunction hn hinv, h.implicitFunction_apply_self hn hinv,
    (h.contDiffAt_implicitFunction hn hinv).analyticAt, ?_, ?_⟩
  · exact (h.eventually_apply_implicitFunction hn hinv).mono fun _ hz => hz.trans hroot
  · exact (h.eventually_apply_eq_iff_implicitFunction hn hinv).mono fun _ hp =>
      (iff_of_eq (congrArg (Eq _) hroot.symm)).trans hp

end FourVolumes.EQ01.ImplicitAnalytic
