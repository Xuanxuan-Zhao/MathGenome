import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_01_Matrix
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_03_Rational

namespace JointGeometry.GEO02_D03_03.Specs

open BoundedIdeal

/-- The general integral-data statement, including the zero-rank case. -/
def linearWitnessHeights : Prop :=
  _root_.Specs.JointGeometry.GEO02_D03_03_Rational.rational_witness_heights_type

/-- A feasible bounded-degree query over the rationals with integral input has
a witness whose individual coefficients satisfy the same height bound, using
the rank of the bounded coefficient matrix. -/
def polynomialWitnessHeights : Prop :=
  ∀ {n s : ℕ} (B : ℕ) (F : Fin s → MvPolynomial (Fin n) ℤ)
    (G : MvPolynomial (Fin n) ℤ) (H : ℝ),
    let f := fun i => MvPolynomial.map (Int.castRingHom ℚ) (F i)
    let h := MvPolynomial.map (Int.castRingHom ℚ) G
    let r := (coefficientMatrix B f).rank
    (∀ i, F i ≠ 0) → 1 ≤ H →
    (∀ i a, |((F i).coeff a : ℝ)| ≤ H) →
    (∀ a, |(G.coeff a : ℝ)| ≤ H) →
    (∃ v, IsWitness B f h v) →
    ∃ v, IsWitness B f h v ∧
      (r = 0 → v = 0) ∧
      (0 < r → ∀ i a,
        |(((v i).coeff a).num : ℝ)| ≤ (r : ℝ) ^ ((r : ℝ) / 2) * H ^ r ∧
        (((v i).coeff a).den : ℝ) ≤ (r : ℝ) ^ ((r : ℝ) / 2) * H ^ r)

/-- Multiplying each rational equation by a positive common denominator gives
integer data with the same solutions and rank. The linear height bound uses
the entry bound on this resulting integer data. -/
def clearDenominators : Prop :=
  ∀ {m n : Type} [Fintype m] [Fintype n] (Q : Matrix m n ℚ) (v : m → ℚ),
    ∃ (d : m → ℕ) (A : Matrix m n ℤ) (b : m → ℤ),
      let P : Matrix m n ℚ := A.map fun z => (z : ℚ)
      (∀ i, 0 < d i) ∧
      (∀ i j, P i j = (d i : ℚ) * Q i j) ∧
      (∀ i, (b i : ℚ) = (d i : ℚ) * v i) ∧
      P.rank = Q.rank ∧
      (∀ x : n → ℚ, P.mulVec x = (fun i => (b i : ℚ)) ↔ Q.mulVec x = v) ∧
      (∀ H : ℝ, 1 ≤ H →
        (∀ i j, |(A i j : ℝ)| ≤ H) → (∀ i, |(b i : ℝ)| ≤ H) →
        (∃ y : n → ℚ, Q.mulVec y = v) →
        ∃ x : n → ℚ, Q.mulVec x = v ∧
          (Finset.univ.filter (fun j => x j ≠ 0)).card ≤ Q.rank ∧
          (Q.rank = 0 → x = 0) ∧
          (0 < Q.rank → ∀ j,
            |((x j).num : ℝ)| ≤ (Q.rank : ℝ) ^ ((Q.rank : ℝ) / 2) * H ^ Q.rank ∧
            ((x j).den : ℝ) ≤ (Q.rank : ℝ) ^ ((Q.rank : ℝ) / 2) * H ^ Q.rank))

end JointGeometry.GEO02_D03_03.Specs
