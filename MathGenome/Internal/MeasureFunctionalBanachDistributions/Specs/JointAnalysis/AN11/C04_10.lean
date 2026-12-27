import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.Gagliardo
import MathGenome.Internal.FourierSobolev.Specs.P102.Fractional.Fourier
import MathGenome.Internal.FourierSobolev.Specs.P102.Fractional.EmbeddingsCompactness

open MeasureTheory P102.Fractional
open scoped ENNReal

namespace Specs.JointAnalysis.AN11.C04_10
universe u

/-- Completeness of the sum norm and identification with precisely the
finite-seminorm classes in Lp on open sets. -/
def banachSpace : Prop :=
  gagliardoIdentification.{u} ∧ Specs.P102.Fractional.banach.{u}

/-- The Plancherel identity on all L² classes, including infinite energies.
The constant uses the 2π convention and is independent of the input. -/
def fourier : Prop :=
  ∀ (d : ℕ) (hd : 0 < d) (s : ℝ), 0 < s → s < 1 →
    0 < fourierConstant d hd s ∧ fourierConstant d hd s < ∞ ∧
    ∀ (𝕜 : Type) [RCLike 𝕜] (f : Lp 𝕜 2 (volume : Measure (Domain d))),
      seminorm Set.univ s 2 f ^ (2 : ℕ) = fourierConstant d hd s * fourierMoment s f

open Specs.P102.Fractional.EmbeddingsCompactness

/-- On bounded Lipschitz open sets, fixed compact support extension and
all three regimes, including uniform compactness at Hölder exponent zero. -/
def boundedDomains : Prop :=
  Specs.P102.Fractional.Extension.extension.{u} ∧
  Specs.P102.Fractional.Subcritical.boundedDomain.{u} ∧
  subcriticalCompactness.{u} ∧ criticalInclusions.{u} ∧
  Specs.P102.Fractional.Morrey.onClosure.{u} ∧ supercriticalCompactness.{u}

end Specs.JointAnalysis.AN11.C04_10
