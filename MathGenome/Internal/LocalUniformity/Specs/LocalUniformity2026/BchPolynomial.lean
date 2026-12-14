import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ExpDerivative
import MathGenome.Internal.LieAlgebrasAndRepresentations.Specs.LieAlgebrasAndRepresentations.NilpotentBCH
import Mathlib.Algebra.Module.Rat

noncomputable section

namespace LocalUniformity.BchPolynomialSpec

open LieAlgebrasAndRepresentations
universe u v

/-- Restrict scalars using the canonical rational action on the real vector space. -/
scoped instance rationalLieAlgebra (L : Type u) [LieRing L] [LieAlgebra ℝ L] :
    LieAlgebra ℚ L where
  toModule := Module.compHom L (Rat.castHom ℝ)
  lie_smul q x y := by
    change ⁅x, (q : ℝ) • y⁆ = (q : ℝ) • ⁅x, y⁆
    exact lie_smul _ _ _

open scoped LocalUniformity.BchPolynomialSpec

/-- Each letter of a bracket tree is a rational linear combination of the two inputs. -/
def polynomialType := ℕ → NilpotentBCH.Polynomial ℚ (FormalBCH.Two ℚ)

noncomputable def polynomialValue : polynomialType := NilpotentBCH.truncatedPolynomial ℚ

def lawType.{w} := ∀ {L : Type w} [LieRing L] [LieAlgebra ℝ L], ℕ → L → L → L

/-- Evaluate the universal rational polynomial, including the trivial cutoff zero. -/
noncomputable def lawValue.{w} : lawType.{w} :=
  fun {_} [_] [_] => NilpotentBCH.product (k := ℚ)

def lengthStatement : Prop :=
  ∀ s, ∀ a ∈ polynomialValue s, 0 < a.2.length ∧ a.2.length ≤ s

def firstTermsStatement : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] (x y : L),
    let part := fun n =>
      (NilpotentBCH.coefficientPolynomial ℚ n).eval (NilpotentBCH.inputMap x y)
    part 0 = 0 ∧ part 1 = x + y ∧ part 2 = (2 : ℝ)⁻¹ • ⁅x, y⁆

/-- The cutoff is any upper bound on the nilpotency class. -/
def groupStatement : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] (s : ℕ),
    LieModule.lowerCentralSeries ℝ L L s = ⊥ →
    (∀ x y z : L, lawValue s (lawValue s x y) z = lawValue s x (lawValue s y z)) ∧
    (∀ x : L, lawValue s 0 x = x ∧ lawValue s x 0 = x) ∧
    (∀ x : L, lawValue s (-x) x = 0 ∧ lawValue s x (-x) = 0)

def naturalityStatement : Prop :=
  ∀ {L : Type u} {M : Type v} [LieRing L] [LieAlgebra ℝ L]
    [LieRing M] [LieAlgebra ℝ M] (s t : ℕ),
    LieModule.lowerCentralSeries ℝ L L s = ⊥ →
    LieModule.lowerCentralSeries ℝ M M t = ⊥ →
    ∀ (f : L →ₗ⁅ℝ⁆ M) (x y : L), f (lawValue s x y) = lawValue t (f x) (f y)

def exponentialStatement : Prop :=
  ∀ (N : NilpotentLieGroup.{u,v}) (s : ℕ), N.lowerCentral (s + 1) = ⊥ →
    ∀ x y : N.Algebra, N.exp (lawValue s x y) = N.exp x * N.exp y

end LocalUniformity.BchPolynomialSpec
