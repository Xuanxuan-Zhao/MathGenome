import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.Bessel
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C06_01

noncomputable section
open MeasureTheory
open scoped ENNReal NNReal
open P102.Specs.U3 (Euclidean WeakTempered)
open P102.U2.CZLpData (Exponent)
open Specs.AN06.Fourier.Tempered (regularLp)
open Specs.FourierAN06.Scales
open Specs.JointAnalysis.AN11.Bessel (JValue)

namespace Specs.JointAnalysis.AN11.BesselSquare

def inverseType : Prop :=
  ∀ {d : ℕ} (s : ℝ) (T : WeakTempered d), JValue (-s) (JValue s T) = T

/-- Graph of the linear isomorphism, with both operator bounds. -/
def isomorphismType : Prop :=
  ∀ {d : ℕ} (a : InhomogeneousResolution d) (s : ℝ) (p : Exponent),
    ∃ A B : ℝ≥0, 0 < A ∧ 0 < B ∧ ∀ T : WeakTempered d,
      (inhomogeneousTriebelLizorkinNorm a s p.val 2 T < ∞ ↔
        ∃! g : Lp ℂ p.val (volume : Measure (Euclidean d)), regularLp g = JValue s T) ∧
      ∀ g : Lp ℂ p.val (volume : Measure (Euclidean d)),
        (regularLp g = JValue s T ↔ JValue (-s) (regularLp g) = T) ∧
        (regularLp g = JValue s T →
          ‖g‖ₑ ≤ (A : ℝ≥0∞) * inhomogeneousTriebelLizorkinNorm a s p.val 2 T ∧
          inhomogeneousTriebelLizorkinNorm a s p.val 2 T ≤ (B : ℝ≥0∞) * ‖g‖ₑ)

end Specs.JointAnalysis.AN11.BesselSquare
