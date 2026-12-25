import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Rank

namespace Specs.JointGeometry.GEO02_D03_03_Rational

/-- A consistent integral system over the rationals has a sparse rational solution
with bounded reduced numerators and denominators. In rank zero the solution is zero. -/
def rational_witness_heights_type : Prop :=
  ∀ (m n : Type) [Fintype m] [Fintype n]
    (A : Matrix m n ℤ) (b : m → ℤ) (H : ℝ),
    let Q : Matrix m n ℚ := A.map fun z => (z : ℚ)
    let r := Q.rank
    1 ≤ H →
    (∀ i j, |(A i j : ℝ)| ≤ H) →
    (∀ i, |(b i : ℝ)| ≤ H) →
    (∃ y : n → ℚ, Q.mulVec y = fun i => (b i : ℚ)) →
    ∃ x : n → ℚ,
      Q.mulVec x = (fun i => (b i : ℚ)) ∧
      (Finset.univ.filter (fun j => x j ≠ 0)).card ≤ r ∧
      (r = 0 → x = 0) ∧
      (0 < r → ∀ j,
        |((x j).num : ℝ)| ≤ (r : ℝ) ^ ((r : ℝ) / 2) * H ^ r ∧
        ((x j).den : ℝ) ≤ (r : ℝ) ^ ((r : ℝ) / 2) * H ^ r)

end Specs.JointGeometry.GEO02_D03_03_Rational
