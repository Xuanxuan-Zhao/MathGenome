import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_GroebnerDefs
import Mathlib.Data.List.OfFn

/-! The triangular quadratic family in GEO02-D03-04. With variables numbered
from zero, there are `n + 1` variables and the last variable has index `n`. -/

namespace Specs.JointGeometry.Groebner

open MvPolynomial

universe u

section
variable {n : ℕ} {K : Type u} [Field K]

/-- The successive quadratic relations, in variable order. -/
noncomputable def quadraticChain : List (MvPolynomial (Fin (n + 1)) K) :=
  List.ofFn fun i : Fin n => X i.castSucc - X i.succ ^ 2

/-- The triangular relations after eliminating the intermediate variables. -/
noncomputable def quadraticChainLexBasis : List (MvPolynomial (Fin (n + 1)) K) :=
  List.ofFn fun i : Fin n => X i.castSucc - X (Fin.last n) ^ (2 ^ (n - (i : ℕ)))

end

def quadraticChainFamilyType : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K], 0 < n →
    let G := quadraticChain (n := n) (K := K)
    let H := quadraticChainLexBasis (n := n) (K := K)
    let I := Ideal.span {g | g ∈ G}
    I = Ideal.span {g | g ∈ H} ∧
      isReducedGroebnerBasisValue MonomialOrder.lex I H ∧
      (∀ g ∈ G, totalDegree g = 2) ∧
      (∀ h ∈ H, totalDegree h ≤ 2 ^ n) ∧
      ∃ h ∈ H, totalDegree h = 2 ^ n

end Specs.JointGeometry.Groebner
