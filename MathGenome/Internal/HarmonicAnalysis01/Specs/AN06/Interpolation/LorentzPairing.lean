import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Interpolation.Rearrangement
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Basic.Real.ConjExponents
import Mathlib.Basic.ENNReal.Holder

/-! The product estimate in Proposition 8.6, for both real and complex scalars. -/

open MeasureTheory
open scoped ENNReal

namespace AN06.Interpolation.LorentzPairingSpec

/-- Hölder pairing for the Lorentz expressions, with constant one. The secondary
exponents are extended, so the conjugate pairs `(1, ∞)` and `(∞, 1)` are included. -/
def LorentzPairing : Prop :=
  ∀ {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    {μ : Measure X} [SigmaFinite μ] {f g : X → 𝕜}
    {p p' : ℝ} {r r' : ℝ≥0∞},
    p.HolderConjugate p' → ENNReal.HolderConjugate r r' →
    AEMeasurable f μ → AEMeasurable g μ →
    RearrangementSpec.lorentzSizeValue μ p r f < ∞ →
    RearrangementSpec.lorentzSizeValue μ p' r' g < ∞ →
    MemLp (fun x => f x * g x) 1 μ ∧
      eLpNorm (fun x => f x * g x) 1 μ ≤
        RearrangementSpec.lorentzSizeValue μ p r f *
          RearrangementSpec.lorentzSizeValue μ p' r' g

end AN06.Interpolation.LorentzPairingSpec
