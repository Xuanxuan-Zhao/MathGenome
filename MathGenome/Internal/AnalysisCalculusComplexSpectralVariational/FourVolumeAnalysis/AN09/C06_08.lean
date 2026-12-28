import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C06_08
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C06_05
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Semigroups.RelativeDissipativePerturbation

open ExpandedFA.Unbounded ExpandedFA.Semigroups

namespace FourVolumeAnalysis.AN09

theorem dissipative_relative_perturbation : RelativePerturbationSpec.generation := by
  intro 𝕜 H _ _ _ _ A B hgen hAB a c _ ha _ hdiss hbound
  let C : Operator 𝕜 H H := ⟨A.domain, B.toFun.comp (Submodule.inclusion hAB)⟩
  have hC := (lumerPhillips_hilbert C).mpr hdiss
  obtain ⟨hdom, _, hS⟩ := RelativeDissipativePerturbation.perturbation
    A C hgen hC (show A.domain ≤ C.domain from le_rfl) a c ha hbound
  have hsum : (A + B).domain = A.domain := inf_eq_left.mpr hAB
  have heq : A + C = A + B :=
    LinearPMap.ext (hdom.trans hsum.symm) (fun _ _ _ => rfl)
  rw [heq] at hS
  exact ⟨hsum, hS⟩

end FourVolumeAnalysis.AN09
