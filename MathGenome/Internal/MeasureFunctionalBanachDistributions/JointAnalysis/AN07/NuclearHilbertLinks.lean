import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.NuclearHilbertLinks
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D01_11
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.HilbertCofinal
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.NuclearCofinal

open scoped lp
namespace JointAnalysis.AN07.NuclearHilbertLinks
open TensorTopologySpec

theorem cofinalLinks : Spec.CofinalLinks := by
  intro 𝕜 E _ _ _ _ _ _ _ _ _ _ hn
  obtain ⟨e, he, _⟩ := D01_11.identification 𝕜 E ℓ¹(ℕ, 𝕜) hn
  have hi : ∀ u : Space false 𝕜 E ℓ¹(ℕ, 𝕜),
      e.symm u = (show Space true 𝕜 E ℓ¹(ℕ, 𝕜) from u) := by
    intro u
    exact e.symm_apply_eq.mpr (he u).symm
  have ht : topology true 𝕜 E ℓ¹(ℕ, 𝕜) = topology false 𝕜 E ℓ¹(ℕ, 𝕜) := by
    apply le_antisymm
    · exact continuous_id_iff_le.mp (e.continuous.congr he)
    · exact continuous_id_iff_le.mp (e.symm.continuous.congr hi)
  have hc := HilbertCofinal.cofinal ht
  refine ⟨hc, ?_⟩
  intro p hp
  obtain ⟨a, ha, hpa, hlink⟩ := (isNuclearSpace_iff 𝕜 E).mp hn p hp.1
  obtain ⟨q, hq, haq⟩ := hc a ha
  exact ⟨q, hq, hpa.trans haq, (NuclearCofinal.link_iff _).mpr
    (NuclearCofinal.nuclear_J_mono (le_refl p) hpa haq hlink)⟩

end JointAnalysis.AN07.NuclearHilbertLinks
