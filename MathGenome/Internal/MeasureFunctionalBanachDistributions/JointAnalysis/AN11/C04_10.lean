import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C04_10
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.Gagliardo
import MathGenome.Internal.FourierSobolev.P102.Fractional.Fourier
import MathGenome.Internal.FourierSobolev.P102.Fractional.EmbeddingsCompactness

open P102.Fractional
namespace JointAnalysis.AN11.C04_10
universe u

theorem banachSpace : Specs.JointAnalysis.AN11.C04_10.banachSpace.{u} := by
  constructor
  · intro d 𝕜 _ G s p _ hG hs hs' hp
    exact gagliardo_identification hG hs hs' hp
  · exact fractional_banach.{u}

theorem fourier : Specs.JointAnalysis.AN11.C04_10.fourier := by
  intro d hd s hs hs'
  obtain ⟨hpos, hfin⟩ := fractional_complete_proposition.2.2.2.1 d hd s hs hs'
  refine ⟨hpos, hfin, ?_⟩
  intro 𝕜 _ f
  exact gagliardo_seminorm_fourier hd hs hs' f

theorem boundedDomains : Specs.JointAnalysis.AN11.C04_10.boundedDomains.{u} := by
  obtain ⟨ext, sub, morrey, compactSub, _, compactCrit, compactSuper, _⟩ :=
    P102.Fractional.Embedding.full_theorem.{u}
  exact ⟨ext, sub.2, compactSub, compactCrit, morrey, compactSuper⟩

end JointAnalysis.AN11.C04_10
