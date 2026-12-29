import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.SmoothData
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Canonical
import MathGenome.ODEDynamics.Topics.D13Unified.Ch06

open D13Unified D13Unified.Ch06.CkDependence
open scoped ContDiff
namespace FourVolumes.EQ02.SmoothData
universe u v

/-- Both maps use the same maximal interval at each admissible initial triple. -/
theorem finiteOrder : SmoothDataSpec.finiteOrder.{u,v} := by
  intro E _ _ _ P _ _ _ k hk F hf
  have h1 := hf.of_le (show (1 : ℕ∞ω) ≤ k by exact_mod_cast hk)
  have hl := (Canonical.parameter_lipschitz_iff F).mpr
    (F.locallyLipschitzInState_of_contDiffOn h1)
  obtain ⟨ho, hΦ⟩ := joint_ck k hk F hf
  exact ⟨hl, ho, hΦ, terminal_ck k hk F hf⟩

theorem smooth : SmoothDataSpec.smooth.{u,v} := by
  intro E _ _ _ P _ _ _ F hf
  have h1 := hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  have hl := F.locallyLipschitzInState_of_contDiffOn h1
  obtain ⟨ho, hΦ⟩ := joint_smooth F hf
  have hd := (terminal_ck 1 le_rfl F (by rw [Nat.cast_one]; exact h1)).1
  refine ⟨(Canonical.parameter_lipschitz_iff F).mpr hl, ho, hΦ, hd, ?_⟩
  -- The solution graph stays in the field domain throughout the lifetime.
  have hc := hf.comp ((contDiffOn_fst.prodMk hΦ).prodMk contDiffOn_snd.snd)
    (fun q hq => (ParameterODE.solutionValue_on_domain F hl
      q.1 q.2.1.1 q.2.1.2 q.2.2 hq).2)
  exact hc.congr (fun q hq => (hd q hq).deriv)

end FourVolumes.EQ02.SmoothData
