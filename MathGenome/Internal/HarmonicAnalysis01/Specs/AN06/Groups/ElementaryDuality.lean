import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.RealDual
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.ElementaryFactorDuals
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.ProductDual

/-! The compact-open duals and canonical biduality of elementary abelian products. -/

namespace Specs.AN06.Groups
universe u

/-- The four elementary factors, with arbitrary positive cyclic order. -/
inductive ElementaryFactor where
  | real
  | circle
  | lattice
  | cyclic (N : ℕ) (positive : 0 < N)

namespace ElementaryFactor

/-- The factor with its additive group written multiplicatively. -/
def Carrier : ElementaryFactor → Type
  | .real => Multiplicative ℝ
  | .circle => Multiplicative (AddCircle (1 : ℝ))
  | .lattice => Multiplicative ℤ
  | .cyclic N _ => Multiplicative (ZMod N)

instance (m : ElementaryFactor) : CommGroup m.Carrier := by
  cases m
  all_goals unfold Carrier; infer_instance

instance (m : ElementaryFactor) : TopologicalSpace m.Carrier := by
  cases m
  all_goals unfold Carrier; infer_instance

/-- The elementary model for the compact-open dual. -/
def dual : ElementaryFactor → ElementaryFactor
  | .real => .real
  | .circle => .lattice
  | .lattice => .circle
  | .cyclic N h => .cyclic N h

/-- A dual parameter gives a character by the positive Fourier pairing. -/
noncomputable def character (m : ElementaryFactor) :
    m.dual.Carrier →* PontryaginDual m.Carrier := by
  cases m with
  | real => exact realCharacter
  | circle => exact circleCharacter
  | lattice => exact latticeCharacter
  | cyclic N h =>
      letI : NeZero N := ⟨Nat.ne_of_gt h⟩
      exact cyclicCharacter N

end ElementaryFactor

/-- Each elementary dual is identified by its Fourier pairing, and evaluation is
an isomorphism onto the bidual. -/
def elementaryFactorDualityProp : Prop :=
  ∀ m : ElementaryFactor,
    (∃ d : m.dual.Carrier ≃ₜ* PontryaginDual m.Carrier,
      ∀ t : m.dual.Carrier, d t = m.character t) ∧
    (∃ b : m.Carrier ≃ₜ* PontryaginDual (PontryaginDual m.Carrier),
      ∀ x : m.Carrier, b x = bidualEval x)

/-- The finite product of the concrete dual models gives all product characters,
and the canonical evaluation is an isomorphism onto the bidual. -/
def elementaryProductDualityProp : Prop :=
  ∀ {ι : Type u} [Fintype ι] (m : ι → ElementaryFactor),
    (∃ d : (∀ i, (m i).dual.Carrier) ≃ₜ* PontryaginDual (∀ i, (m i).Carrier),
      ∀ (t : ∀ i, (m i).dual.Carrier) (x : ∀ i, (m i).Carrier),
        d t x = ∏ i, (m i).character (t i) (x i)) ∧
    (∃ b : (∀ i, (m i).Carrier) ≃ₜ* PontryaginDual (PontryaginDual (∀ i, (m i).Carrier)),
      ∀ x : ∀ i, (m i).Carrier, b x = bidualEval x)

end Specs.AN06.Groups
