import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Controlled
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.FiniteModels
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Word

open Filter
open scoped BigOperators

namespace LocalUniformity.NetSpec

noncomputable section

def productStatement : Prop :=
  ∀ (k m : ℕ) (D M L : ℝ) (a : Fin m → IntegerSequence),
    0 ≤ D → 1 ≤ M → 1 ≤ L →
    (∀ j, ControlledSpec.HasTestBounds.{0,0} k D M L (a j)) →
    ControlledSpec.HasTestBounds.{0,0} k ((m : ℝ) * D) M ((max 1 m : ℕ) * L)
      (fun n => ∏ j, a j n)

def controlledProductStatement.{w} : Prop :=
  ∀ {ι : Type w} (l : Filter ι) (t : ι → ℝ) (k m : ℕ) (a : ι → IntegerSequence),
    Tendsto t l atTop → ControlledSpec.IsControlledProduct.{w,0,0} l t k m a →
    ControlledSpec.IsControlled.{w,0,0} l t k a

def translateStatement : Prop := ControlledSpec.translateTestStatement.{0,0}

def contractStatement : Prop := ControlledSpec.contractTestStatement.{0,0}

def reduceTaylorStatement : Prop :=
  ∀ k : ℕ, ∃ C : ℕ, ∀ (d : ℕ) (M : ℝ), 2 ≤ M →
    ∀ A : FiniteModelsSpec.Model.{0,0} k d, A.HasComplexity ⌊M⌋₊ →
      ∀ p : A.space.AdaptedPolynomial,
        ∃ c : WordSpec.TaylorCoefficients A.space.toFilteredLieGroup,
          (∀ j, ‖ChartSpec.logCoords A.basis.basis (c.coefficient j)‖ ≤
            Real.exp ((2 + (d : ℝ) + Real.log (2 * M)) ^ C)) ∧
          ∀ n : ℤ, (QuotientGroup.mk (WordSpec.taylorWord 1 c.coefficient (n : ℝ)) :
            A.space.Quotient) = QuotientGroup.mk (FilteredNilmanifold.AdaptedPolynomial.eval A.space p (n : ℝ))

def taylorContinuityStatement : Prop :=
  ∀ k : ℕ, ∃ C b : ℕ, ∀ (d : ℕ) (M R : ℝ), 2 ≤ M → 1 ≤ R →
    ∀ A : FiniteModelsSpec.Model.{0,0} k d, A.HasComplexity ⌊M⌋₊ →
      ∀ (F : A.space.Quotient → ℂ), FiniteModelsSpec.Observable A M F →
        ∀ (c c' : WordSpec.TaylorCoefficients A.space.toFilteredLieGroup),
          (∀ j, ‖ChartSpec.logCoords A.basis.basis (c.coefficient j)‖ ≤ R) →
          (∀ j, ‖ChartSpec.logCoords A.basis.basis (c'.coefficient j)‖ ≤ R) →
          ∀ ε : ℝ, 0 ≤ ε →
          (∀ j, ‖ChartSpec.logCoords A.basis.basis (c.coefficient j) -
            ChartSpec.logCoords A.basis.basis (c'.coefficient j)‖ ≤ ε) →
          ∀ (n : ℕ), ‖F (QuotientGroup.mk (WordSpec.taylorWord 1 c.coefficient (n : ℝ))) -
            F (QuotientGroup.mk (WordSpec.taylorWord 1 c'.coefficient (n : ℝ)))‖ ≤
              Real.exp ((2 + (d : ℝ) + Real.log (2 * M) + Real.log R) ^ C) *
                (1 + (n : ℝ)) ^ b * ε

/-- Lists of actual tests that cover the family on the positions r+1 through r+N. -/
def IsInternalNet (S : Set IntegerSequence) (r : ℤ) (N : ℕ) (ζ : ℝ)
    {q : ℕ} (center : Fin q → IntegerSequence) : Prop :=
  (∀ j, center j ∈ S) ∧
    ∀ a ∈ S, ∃ j : Fin q, ∀ n : Fin N,
      ‖a (r + (n : ℕ) + 1) - center j (r + (n : ℕ) + 1)‖ ≤ ζ

/-- A uniform finite-scale bound. The separate logarithm of the length preserves
the allowed entropy even for lengths polynomial in the prime scale. -/
def internalNetStatement : Prop :=
  ∀ k : ℕ, ∃ C : ℕ, ∀ (D N : ℕ) (M ζ : ℝ), 2 ≤ M → 0 < ζ → ζ ≤ 1 →
    ∀ (r : ℤ) (S : Set IntegerSequence),
      (∀ a ∈ S, ControlledSpec.HasTestBounds.{0,0} k D M M a) →
      ∃ (q : ℕ) (center : Fin q → IntegerSequence), IsInternalNet S r N ζ center ∧
        Real.log (q : ℝ) ≤
          Real.exp ((2 + (D : ℝ) + Real.log (2 * M / ζ)) ^ C) *
            (1 + Real.log (1 + (N : ℝ)))

def controlledNetStatement.{w} : Prop :=
  ∀ {ι : Type w} (l : Filter ι) (t h P ζ : ι → ℝ) (N : ι → ℕ)
    (r : ι → ℤ) (k : ℕ) (S : ι → Set IntegerSequence),
    QuantSpec.GrowthRegime l t h P →
    (∃ B : ℕ, ∀ᶠ i in l, (N i : ℝ) ≤ P i ^ B) →
    (∀ᶠ i in l, 0 < ζ i ∧ ζ i ≤ 1) →
    QuantSpec.QBound l t (fun i => (ζ i)⁻¹) →
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, ∀ a ∈ S i, ControlledSpec.IsTestAt.{0,0} k (t i) C a) →
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ i in l,
      ∃ (q : ℕ) (center : Fin q → IntegerSequence), IsInternalNet (S i) (r i) (N i) (ζ i) center ∧
        Real.log (q : ℝ) ≤ Real.exp (t i ^ E)

end

end LocalUniformity.NetSpec
