import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

namespace Specs.JointGeometry

open scoped BigOperators

/-- GEO02-C03-08: a nonzero linear form over the infinite coefficient field
separates the geometric points and is the last row of an invertible change
of coordinates over that field. -/
def separatingLinearCoordinates : Prop :=
  ∀ (K : Type*) [Field K] [Infinite K] (n D : ℕ) (hn : 0 < n), 0 < D →
    ∀ points : Fin D → Fin n → AlgebraicClosure K, Function.Injective points →
      ∃ c : Fin n → K, c ≠ 0 ∧
        Function.Injective (fun a : Fin D =>
          ∑ i, algebraMap K (AlgebraicClosure K) (c i) * points a i) ∧
        ∃ A : Matrix.GeneralLinearGroup (Fin n) K,
          ∀ i, (A : Matrix (Fin n) (Fin n) K) ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ i = c i

end Specs.JointGeometry
