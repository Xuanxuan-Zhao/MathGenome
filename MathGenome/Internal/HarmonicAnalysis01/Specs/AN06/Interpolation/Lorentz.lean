import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Interpolation.InverseDistribution
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Interpolation.LorentzEmbeddings
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Interpolation.LorentzPairing
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Interpolation.WeakLorentzBanach

/-! Proposition 8.6 of AN06 and the endpoint conventions of its section. -/

open MeasureTheory Set
open scoped ENNReal

namespace AN06.Interpolation.LorentzSpec

universe u v

/-- The weak norm written using the Hölder conjugate of `p`. -/
def WeakNormFormula : Prop :=
  ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) {p p' : ℝ} (f : X → E), p.HolderConjugate p' →
    WeakLorentzBanachSpec.normValue μ p f =
      ⨆ A : Set X, ⨆ (_ : MeasurableSet A), ⨆ (_ : 0 < μ A), ⨆ (_ : μ A < ∞),
        (μ A) ^ (-p'⁻¹) * ∫⁻ x in A, ‖f x‖ₑ ∂μ

/-- The Lebesgue identity, continuous inclusions, Hölder pairing, and complete
equivalent weak Lorentz norm on the canonical almost-everywhere classes. The
shared specifications use `dt/t` for the Lorentz expressions and the ordinary
essential supremum at the infinite primary exponent. -/
def Lorentz : Prop :=
  LorentzEmbeddingsSpec.LorentzSizeSelf.{u, v} ∧
  LorentzEmbeddingsSpec.MemLpIffLorentzSizeSelf.{u, v} ∧
  LorentzEmbeddingsSpec.LorentzSizeLeOfSecondaryLe.{u, v} ∧
  LorentzEmbeddingsSpec.LorentzSizeFiniteOfSecondaryLe.{u, v} ∧
  LorentzPairingSpec.LorentzPairing.{u, v} ∧
  WeakNormFormula.{u, v} ∧
  WeakLorentzBanachSpec.Comparison.{u, v} ∧
  WeakLorentzBanachSpec.Banach.{u, v} ∧
  WeakLorentzBanachSpec.ZeroMeasure.{u, v} ∧
  InverseDistributionSpec.LorentzSizeTopEqWeakSize.{u, v} ∧
  RearrangementSpec.LorentzEndpointSizeEqELpNorm.{u, v} ∧
  RearrangementSpec.RearrangementAntitone.{u, v} ∧
  InverseDistributionSpec.RearrangementRightContinuous.{u, v}

end AN06.Interpolation.LorentzSpec
