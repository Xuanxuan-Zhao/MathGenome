import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.RealBands

noncomputable section
open MeasureTheory JointAnalysis.AN11
open scoped ENNReal
open Specs.AN06.Fourier Specs.FourierAN06.Scales
namespace Specs.JointAnalysis.AN11.C06_04

variable {d : ℕ}

def Choice (r : InhomogeneousResolution d) (s : ℝ) (p q : ℝ≥0∞)
    (N : Tempered.Distribution d → ℝ≥0∞) : Prop :=
  N = inhomogeneousBesovNorm r s p q ∨
  p < ∞ ∧ N = inhomogeneousTriebelLizorkinNorm r s p q

def Full {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (N : Tempered.Distribution d → ℝ≥0∞) (i : X →ₗ[ℂ] Tempered.Distribution d) : Prop :=
  (∀ x, N (i x) = ‖x‖ₑ) ∧ ∀ f, N f < ∞ → ∃ x, i x = f

def interpolationType : Prop :=
  ∀ {d : ℕ} (r : InhomogeneousResolution d) (a b θ : ℝ) (p u v q : ℝ≥0∞),
  a ≠ b → 0 < θ → θ < 1 → ∀ (hp : 1 ≤ p) (_ : 1 ≤ u) (_ : 1 ≤ v) (hq : 1 ≤ q),
  ∀ N M, Choice r a p u N → Choice r b p v M →
  ∃ (X Y : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X)
    (_ : NormedAddCommGroup Y) (_ : NormedSpace ℂ Y)
    (C : RealCouple ℂ (Tempered.Distribution d) X Y),
    Full N C.left ∧ Full M C.right ∧
    (letI : Fact (1 ≤ p) := ⟨hp⟩
     letI : Fact (1 ≤ q) := ⟨hq⟩
     C.space θ q = InhomogeneousBesov r ((1-θ)*a + θ*b) p q) ∧
    EquivalentDyadicNorms (C.size θ q) (inhomogeneousBesovNorm r ((1-θ)*a + θ*b) p q)

end Specs.JointAnalysis.AN11.C06_04
