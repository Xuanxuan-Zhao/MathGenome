import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_Filtration
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C04_05_Dimension

namespace Specs.JointGeometry.GEO02.Multiplicity

open ModuleDefs GradedPieces Filtration C04_05_Dimension
open _root_.P103.Graded
open _root_.P103.HilbertSerreDimension (fieldHilbertFunction)
open _root_.P103.HilbertSerreLength (EventuallyPolynomial)
open _root_.P103.Specs.Ch06.LinearGradedNormalization (Connected)
open scoped BigOperators

/-- Multiplicity in a fixed positive dimension, extended by zero to
Hilbert polynomials of smaller degree. -/
def multiplicityAt (d : ℕ) (P : Polynomial ℚ) : ℚ :=
  ((d - 1).factorial : ℚ) * P.coeff (d - 1)

def multiplicityAtType := ℕ → Polynomial ℚ → ℚ

/-- The associativity formula for the usual Hilbert multiplicity of a
finite graded module over the standard polynomial ring. -/
def hilbertMultiplicityType : Prop :=
  ∀ {k : Type*} [Field k] {n : ℕ} {M : Type*}
    [AddCommGroup M] [Module (Polynomial k n) M] [Module k M]
    [IsScalarTower k (Polynomial k n) M] [Module.Finite (Polynomial k n) M]
    (G : NonnegativeGrading (Polynomial k n)) (U : ModuleGrading G M) (h₀ : Connected k G),
    (∀ j, G.piece j = (polynomialPiece k n j).toAddSubgroup) →
    ∀ d : ℕ, 0 < d → Module.supportDim (Polynomial k n) M = (d : WithBot ℕ∞) →
    ∃ (P : Polynomial ℚ) (e : ℕ) (T : Finset (PrimeSpectrum (Polynomial k n)))
      (Q : PrimeSpectrum (Polynomial k n) → Polynomial ℚ),
      EventuallyPolynomial (fieldHilbertFunction k G U h₀) P ∧
      P ≠ 0 ∧ P.natDegree = d - 1 ∧ 0 < e ∧ multiplicityAt d P = (e : ℚ) ∧
      (∀ q, q ∈ T ↔ q ∈ Module.support (Polynomial k n) M ∧
        ringKrullDim (Polynomial k n ⧸ q.asIdeal) = (d : WithBot ℕ∞)) ∧
      (∀ q ∈ T, q.asIdeal.IsHomogeneous G.piece ∧ localLength (M := M) q < ⊤ ∧
        EventuallyPolynomial (standardFieldHilbertFunction q.asIdeal) (Q q) ∧
        ∃ a : ℕ, 0 < a ∧ multiplicityAt d (Q q) = (a : ℚ)) ∧
      multiplicityAt d P =
        ∑ q ∈ T, ((localLength (M := M) q).toNat : ℚ) * multiplicityAt d (Q q)

end Specs.JointGeometry.GEO02.Multiplicity
