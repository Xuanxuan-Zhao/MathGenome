import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticPoissonPair

namespace OrdinaryV89.SexticInitial.Spec

open LocalUniformity.Eisenstein
open SexticSieveDefs.Spec (columnsValue sieveNormValue hypothesisValue)
open SexticPoissonPair.Spec (pairSum)
open scoped BigOperators

noncomputable section

abbrev Columns (S : Set (Ideal Integer)) (B : ℝ) := columnsValue S B

def columnSum {S B} (z : Columns S B → ℂ) (x : Integer) : ℂ :=
  ∑ᶠ b, z b * sexticSymbol b.val x

def weightedEnergy {S B} (Φ : ℝ → ℝ) (A : ℝ) (z : Columns S B → ℂ) : ℝ :=
  ∑' x : Integer, Φ (normSquared (embedding x) / A) * ‖columnSum z x‖ ^ 2

def coefficientMass {S B} (z : Columns S B → ℂ) : ℝ :=
  ∑ᶠ b, ‖z b‖ ^ 2

def pairContribution {S B} (Φ : ℝ → ℝ) (A : ℝ) (z : Columns S B → ℂ)
    (b b' : Columns S B) : ℂ :=
  z b * star (z b') * pairSum Φ A b.val b'.val

def diagonal {S B} (Φ : ℝ → ℝ) (A : ℝ) (z : Columns S B → ℂ) : ℂ :=
  ∑ᶠ b, pairContribution Φ A z b b

def offDiagonal {S B} (Φ : ℝ → ℝ) (A : ℝ) (z : Columns S B → ℂ) : ℂ := by
  classical
  exact ∑ᶠ b, ∑ᶠ b', if b = b' then 0 else pairContribution Φ A z b b'

def weightedExpansion : Prop :=
  ∀ moduli S, ValidExclusions moduli S →
    ∀ Φ f CΦ, SexticIdeals.Spec.majorantValue Φ f CΦ →
    ∀ (A B : ℝ), 1 ≤ A → ∀ z : Columns S B → ℂ,
      Summable (fun x : Integer => Φ (normSquared (embedding x) / A) * ‖columnSum z x‖ ^ 2) ∧
      (∑ᶠ m : Columns S A, ‖columnSum z (normalizedGenerator m.val)‖ ^ 2) ≤
        weightedEnergy Φ A z ∧
      (weightedEnergy Φ A z : ℂ) = diagonal Φ A z + offDiagonal Φ A z

def diagonalBound : Prop :=
  ∀ moduli S, ValidExclusions moduli S →
    ∀ Φ f CΦ, SexticIdeals.Spec.majorantValue Φ f CΦ →
    ∃ K : ℝ, 0 < K ∧ ∀ (A B : ℝ), 1 ≤ A → ∀ z : Columns S B → ℂ,
      ‖diagonal Φ A z‖ ≤ K * A * coefficientMass z

def initialBound : Prop :=
  ∀ moduli S, ValidExclusions moduli S →
    SexticIdeals.Spec.sieveBoundValue (ι := ℝ × ℝ) Prod.fst Prod.snd
      (fun p => sieveNormValue S p.1 p.2) (fun p => p.1 + p.2 ^ (2 : ℕ))

def hypothesisTwo : Prop :=
  ∀ moduli S, ValidExclusions moduli S → hypothesisValue S 2

end

end OrdinaryV89.SexticInitial.Spec
