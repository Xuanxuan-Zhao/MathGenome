import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C06_03
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Semigroups.LaplaceResolvent

open ExpandedFA ExpandedFA.Semigroups Unbounded.OperatorDomainsSpec

namespace FourVolumeAnalysis.AN09

theorem laplace_resolvent_powers : LaplaceSpec.laplaceResolventPowers := by
  intro 𝕜 X _ _ _ _ T M ω ζ hT hζ
  have h0 : ‖ContinuousLinearMap.id 𝕜 X‖ ≤ M := by
    simpa only [T.at_zero, NNReal.coe_zero, mul_zero, Real.exp_zero, mul_one] using hT 0
  have hb : C0SemigroupSpec.exponentialBoundValue T (max M 1) ω := by
    refine ⟨le_max_right _ _, fun t => (hT t).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  obtain ⟨hρ, _, hp⟩ := LaplaceResolvent.canonical_resolvent T _ ω ζ hb hζ
  have h : Nonempty (Unbounded.ResolventInverse (C0SemigroupSpec.generatorValue T) ζ) := hρ
  refine ⟨hρ, ⟨h.some, ?_⟩, fun n =>
    ⟨LaplaceResolvent.weighted_integrability T _ ω ζ hb hζ n, (hp n).1, ?_⟩⟩
  · simp only [resolventValue, dite_eq_left h]
  · rcases subsingleton_or_nontrivial X with hs | hn
    · have hM := (norm_nonneg _).trans h0
      have hz : resolventValue ζ (C0SemigroupSpec.generatorValue T) ^ (n + 1) = 0 := by
        ext x
        exact Subsingleton.elim _ _
      rw [hz, norm_zero]
      exact div_nonneg hM (pow_nonneg (sub_pos.mpr hζ).le _)
    · rw [ContinuousLinearMap.norm_id] at h0
      simpa only [max_eq_left h0] using (hp n).2

end FourVolumeAnalysis.AN09
