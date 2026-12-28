import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.LowPowers

namespace JointFoundations.FND03.Valued
universe u v w
variable {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F]

/-- The first two tests apply to any degree p extension containing a root.
For the second test the radicand and root are taken after scaling. -/
def Laws.kummerTests : Prop :=
  ∀ {F : Type v} [Field F] {L : Type w} [Field L] [Algebra F L]
    {B : ValuationSubring F} {D : ValuationSubring L}
    (j : IsValuedEmbedding B D (algebraMap F L)) (p : ℕ) (_ : p.Prime)
    [CharP (Residue B) p] (_ : Module.finrank F L = p)
    (a : F) (_ : a ≠ 0) (z : L) (_ : z^p = algebraMap F L a),
    ((¬ ∃ x : F, value B (x^p) = value B a) → ramificationIndex j = p) ∧
    (value B a = 0 → (¬ ∃ x : Residue B, x^p = residue B a) → residueDegree j = p)

/-- A leading Laurent monomial is specified up to strictly higher value.
In the residue case the normalizing scalar belongs to the constant field. -/
def Laws.kummerReduce : Prop :=
  ∀ {K : Type u} [Field K] {F : Type v} [Field F] [CharZero F] [Algebra K F]
    {A : ValuationSubring K} {B : ValuationSubring F}
    (i : IsValuedEmbedding A B (algebraMap K F)) (p : ℕ) (t : F),
    ValueCoordinate i p t ∨ ResidueCoordinate i p t →
    ∀ C : F, C^(p-1) = -(p : F) → ∀ a : F, a ≠ 0 →
    ((¬ ∃ x : F, value B (x^p) = value B a) ∧ ¬ ResidueCoordinate i p t) ∨
    ∃ z : F, z ≠ 0 ∧
      ((value B (a/z^p) = 0 ∧ ¬ ∃ x : Residue B, x^p = residue B (a/z^p)) ∨
       a = z^p ∨
       ∃ b : F, a = z^p * (1+b) ∧ 0 < value B b ∧ value B b ≤ value B (C^p) ∧
        (ValueCoordinate i p t →
          ∃ (n : ℤ) (c : K), ¬ (p : ℤ) ∣ n ∧
            value B b = value B (algebraMap K F c * t^n) ∧
            value B b < value B (b - algebraMap K F c * t^n)) ∧
        (ResidueCoordinate i p t →
          ∃ c : K, value B b = value B (algebraMap K F c) ∧
            ¬ ∃ x : Residue B, x^p = residue B (b / algebraMap K F c)))
end JointFoundations.FND03.Valued
