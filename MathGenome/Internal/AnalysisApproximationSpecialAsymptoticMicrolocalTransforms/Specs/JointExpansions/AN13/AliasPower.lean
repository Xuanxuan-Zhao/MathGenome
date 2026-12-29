import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Aliasing

noncomputable section
namespace Specs.JointExpansions.AN13.Periodic

abbrev NonzeroFreq := {k : ℤ // k ≠ 0}

def energyTerm (s : ℝ) (a : ℤ → ℂ) (k : NonzeroFreq) : ℝ :=
  |(k.val : ℝ)| ^ (2 * s) * ‖a k.val‖ ^ 2

def aliasPowerType : Prop :=
  ∀ (s : ℝ), 1 / 2 < s → ∀ (a : ℤ → ℂ), Summable (energyTerm s a) →
    Summable (fun k => ‖a k‖) ∧
    ∃ f : C(Circle, ℂ), (∀ x, HasSum (fun k => a k * mode k x) (f x)) ∧
      ∀ n : ℕ, 1 ≤ n →
        ‖sampleMean n f - (∫ x, f x ∂haar)‖ ≤
          (n : ℝ) ^ (-s) * Real.sqrt (2 * ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-(2 * s))) *
            Real.sqrt (∑' k, energyTerm s a k)

def aliasPowerWitnessType : Prop :=
  ∀ (s : ℝ), 1 / 2 < s → ∀ n : ℕ, 1 ≤ n →
    let c := Real.sqrt 2 * (n : ℝ) ^ (-s)
    let f : Circle → ℂ := fun x => ↑(c * cosMode n x)
    ∃ a : ℤ → ℂ, Summable (fun k => ‖a k‖) ∧
      (∀ x, HasSum (fun k => a k * mode k x) (f x)) ∧
      HasSum (energyTerm s a) 1 ∧ sampleMean n f - (∫ x, f x ∂haar) = (c : ℂ)

end Specs.JointExpansions.AN13.Periodic
