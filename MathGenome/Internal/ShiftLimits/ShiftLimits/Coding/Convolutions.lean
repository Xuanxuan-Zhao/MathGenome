import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.Convolutions
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineForward
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineReverse

namespace ShiftLimits.Coding.Convolutions

open OrdinaryV89
open AffineConvolutions
open AffineConvolutionsSpec (reverseLocalCoefficient)

theorem absolutelyConvergentConvolutions :
    ConvolutionsSpec.absolutelyConvergentConvolutionsStatement := by
  intro b hb hm hdefect
  dsimp only
  obtain ⟨hh, _, hprime, hpower, hsum⟩ := AffineForward.forward_convolution b hb hm hdefect
  obtain ⟨hg, _, gsum⟩ := AffineReverse.reverse_convolution b hb hm hdefect
  obtain ⟨_, gatTwo, gatOdd⟩ := reverse_coefficient b
  refine ⟨AffineUnitPhase.unitPhase_completelyMultiplicative b hb hm,
    AffineUnitPhase.norm_unitPhase b hb hm, ?_, fun _ ↦ rfl, hh, hg, ?_, ?_,
    (forward_coefficient b).2, hprime, hpower, gatTwo, ?_,
    AffineReverse.reverse_local_bound b hb hm⟩
  · intro p hp
    exact LocalUniformity.ModelData.completeExtension_prime
      (fun n ↦ if b n = 0 then 1 else b n / (‖b n‖ : ℂ)) p hp
  · intro n hn
    obtain ⟨hforward, hreverse⟩ := convolution_identities b hm n hn
    rw [convolution_divisors _ _ n hn] at hforward hreverse
    exact ⟨hforward, hreverse⟩
  · simpa only [add_div] using hsum.add gsum
  · intro p j hp hpTwo hj
    simp only [gatOdd p _ hp hpTwo]
    conv_lhs => rw [reverseLocalCoefficient, ite_eq_right hj.ne']

end ShiftLimits.Coding.Convolutions
