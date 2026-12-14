import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Base

open scoped BigOperators

namespace LocalUniformity.LoglawSpec

noncomputable section

/-- Harmonic mass of the closed logarithmic window. -/
def harmonicMass (X ω : ℝ) : ℝ :=
  ∑ n ∈ logWindow X ω, (n : ℝ)⁻¹

/-- Expectation for the probability law proportional to (1/n) on the window. -/
def harmonicExpectation (X ω : ℝ) (u : ArithmeticSequence) : ℂ :=
  (∑ n ∈ logWindow X ω, u n / (n : ℂ)) / (harmonicMass X ω : ℂ)

def harmonicMassType := ℝ → ℝ → ℝ
def harmonicExpectationType := ℝ → ℝ → ArithmeticSequence → ℂ

def probabilityStatement : Prop :=
  ∀ X ω : ℝ, LogAdmissible X ω →
    0 < harmonicMass X ω ∧
      IsProbabilityWeight (logWindow X ω) (fun n => (n : ℝ)⁻¹ / harmonicMass X ω)

def massEstimateStatement : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ X ω : ℝ, LogAdmissible X ω →
    |harmonicMass X ω - Real.log ω| ≤ C

def shiftStatement : Prop :=
  ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (X ω : ℝ) (u : ArithmeticSequence),
    LogAdmissible X ω → OneBounded u →
      ‖harmonicExpectation X ω (fun n => u (n + j)) - harmonicExpectation X ω u‖ ≤
        C / harmonicMass X ω

def dilationStatement : Prop :=
  ∀ p : ℕ, 0 < p → ∃ C : ℝ, 0 ≤ C ∧ ∀ (X ω : ℝ) (u : ArithmeticSequence),
    LogAdmissible X ω → OneBounded u →
      ‖harmonicExpectation X ω (fun n => if p ∣ n then (p : ℂ) * u (n / p) else 0) -
        harmonicExpectation X ω u‖ ≤ C / harmonicMass X ω

def residueStatement : Prop :=
  ∀ (q : ℕ) [NeZero q] (r : ZMod q),
    UniformlyVanishesOn (fun x : ℝ × ℝ => LogAdmissible x.1 x.2) Prod.snd
      (fun x => ‖harmonicExpectation x.1 x.2 (fun n => if (n : ZMod q) = r then 1 else 0) -
        (q : ℂ)⁻¹‖)

def primeResiduesStatement : Prop := by
  classical
  exact ∀ {ι : Type*} [Fintype ι] (p : ι → ℕ), (∀ i, (p i).Prime) →
    Function.Injective p → ∀ (r : ∀ i, ZMod (p i)),
      UniformlyVanishesOn (fun x : ℝ × ℝ => LogAdmissible x.1 x.2) Prod.snd
        (fun x => ‖harmonicExpectation x.1 x.2
          (fun n => if ∀ i, (n : ZMod (p i)) = r i then 1 else 0) -
          ∏ i, (p i : ℂ)⁻¹‖)

end
end LocalUniformity.LoglawSpec
