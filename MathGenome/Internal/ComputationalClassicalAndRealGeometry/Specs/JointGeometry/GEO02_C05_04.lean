import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Data.Finset.Lattice.Fold

namespace Specs.JointGeometry.GEO02_C05_04

/-- For positive degree, the supremum over the lower coefficient indices
is their maximum. Integer absolute values are represented by `Int.natAbs`. -/
def integerFactorCoefficientBound : Prop :=
  ∀ (f : Polynomial ℤ), 0 < f.natDegree → f.leadingCoeff ≠ 0 →
    let R : ℕ := 1 + (Finset.range f.natDegree).sup (fun i => (f.coeff i).natAbs)
    let B : ℕ := f.leadingCoeff.natAbs * (1 + R) ^ f.natDegree
    ∀ (g : Polynomial ℤ), g ≠ 0 → g ∣ f → ∀ i : ℕ, (g.coeff i).natAbs ≤ B

end Specs.JointGeometry.GEO02_C05_04
