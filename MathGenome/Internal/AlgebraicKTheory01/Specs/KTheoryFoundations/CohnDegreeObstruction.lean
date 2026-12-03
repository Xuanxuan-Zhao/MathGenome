import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ElementaryGroups
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! The total-degree obstruction for first rows of finite elementary matrices in B10. -/

universe u

namespace KTheoryFoundations.Specs.CohnDegreeObstruction

open MvPolynomial
open StableLinear ElementaryGroups

/-- At equal positive total degree, the leading homogeneous parts of the two
entries of an elementary first row are nonzero and proportional over the field. -/
def ElementaryFirstRowLeadingParts : Prop :=
  ∀ {k : Type u} [Field k] (A : FiniteGL (MvPolynomial (Fin 2) k) 2),
    A ∈ FiniteElementarySubgroup (MvPolynomial (Fin 2) k) 2 →
    ∀ (_hdeg : (A.val 0 0).totalDegree = (A.val 0 1).totalDegree)
      (_hpos : 0 < (A.val 0 0).totalDegree),
      let d := (A.val 0 0).totalDegree
      let p := homogeneousComponent d (A.val 0 0)
      let q := homogeneousComponent d (A.val 0 1)
      p ≠ 0 ∧ q ≠ 0 ∧ ∃ c : k, c ≠ 0 ∧ p = C c * q

/-- The first row of the Cohn matrix is outside the elementary orbit of `(1,0)`. -/
def CohnFirstRowNotElementary : Prop :=
  ∀ (k : Type u) [Field k],
    ¬ ∃ A : FiniteGL (MvPolynomial (Fin 2) k) 2,
      A ∈ FiniteElementarySubgroup (MvPolynomial (Fin 2) k) 2 ∧
      A.val 0 0 = 1 + X 0 * X 1 ∧ A.val 0 1 = X 0 ^ 2

end KTheoryFoundations.Specs.CohnDegreeObstruction
