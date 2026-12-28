import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch17.ExponentCountingRank

noncomputable section
open D12Complex D12Complex.OrderDivisorDefinitions D12Complex.ExponentCountingRank
open scoped ENNReal

namespace FourVolumeAnalysis.AN04.C06_02.Spec

def constants : Prop :=
  ∀ (c : ℂ) (f : NonzeroEntireFunction), c ≠ 0 → f.toFun = (fun _ => c) → order f = 0

def polynomials : Prop :=
  ∀ (P : Polynomial ℂ) (f : NonzeroEntireFunction), P ≠ 0 → f.toFun = P.eval → order f = 0

def jensen : Prop :=
  ∀ (f : NonzeroEntireFunction) (m : ℕ) (g : ℂ → ℂ), HolomorphicOn Set.univ g →
    g 0 ≠ 0 → (∀ z, f.toFun z = z ^ m * g z) → ∀ r : ℝ, 0 < r →
      (countingFunction (zeroLocation f) r : ℝ) * Real.log 2 ≤
        Real.log (maximumModulus g (2 * r) / ‖g 0‖)

def growth : Prop :=
  ∀ f : NonzeroEntireFunction, order f ≠ ⊤ → ∀ s : ℝ, (order f).toReal < s →
    ∃ C : ℝ, 0 < C ∧ ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, R ≤ r →
      (countingFunction (zeroLocation f) r : ℝ) ≤ C * r ^ s

end FourVolumeAnalysis.AN04.C06_02.Spec
