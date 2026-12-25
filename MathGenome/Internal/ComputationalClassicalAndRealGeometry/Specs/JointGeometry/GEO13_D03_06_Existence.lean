import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_06_Formula
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_AlgebraicDefs
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Real.Lemmas

namespace Specs.JointGeometry.GEO13_D03_06_Existence

open MvPolynomial GEO13 GEO13_D03_06_Formula
open _root_.JointGeometry.Specs (RealAlgebraic)

/-- The Archimedean hypothesis is a ball certificate with a real constant. -/
def compact_feasible_set : Prop :=
  ∀ {n k : ℕ} (g : Fin k → MvPolynomial (Fin n) ℝ),
    (∃ N : ℝ, C N - (∑ j : Fin n, X j ^ 2) ∈ generatedQuadraticModule g) →
    IsCompact (basicClosedSet g)

/-- A rational lower candidate just below the attained minimum admits a
finite certificate and a point satisfying the strict upper-gap test. -/
def exists_real_certificate : Prop :=
  ∀ {n k : ℕ} (f : RationalPolynomial n) (g : Fin k → RationalPolynomial n) (ε : ℚ),
    let fℝ := MvPolynomial.map (Rat.castHom ℝ) f
    let gℝ := fun i => MvPolynomial.map (Rat.castHom ℝ) (g i)
    let K := basicClosedSet gℝ
    K.Nonempty →
    (∃ N : ℝ, C N - (∑ j : Fin n, X j ^ 2) ∈ generatedQuadraticModule gℝ) →
    0 < ε →
    ∃ (x : Fin n → ℝ) (l : ℚ) (B : ℕ) (z : Variable n k B → ℝ),
      x ∈ K ∧ (∀ y ∈ K, eval x fℝ ≤ eval y fℝ) ∧
      eval x fℝ - (ε : ℝ) < (l : ℝ) ∧ (l : ℝ) < eval x fℝ ∧
      Realizes B f g l ε z

/-- The same finite rational feasibility test has a solution over the real
algebraic numbers exactly when it has a real solution. -/
def transfer_certificate : Prop :=
  ∀ {n k B : ℕ} (f : RationalPolynomial n) (g : Fin k → RationalPolynomial n) (l ε : ℚ),
    (∃ z : Variable n k B → RealAlgebraic, Realizes B f g l ε z) ↔
    (∃ z : Variable n k B → ℝ, Realizes B f g l ε z)

/-- The decoded algebraic squares give the identity over the real algebraic
field, and the decoded point has the required gap in the original real set. -/
def exists_algebraic_certificate : Prop :=
  ∀ {n k : ℕ} (f : RationalPolynomial n) (g : Fin k → RationalPolynomial n) (ε : ℚ),
    let fℝ := MvPolynomial.map (Rat.castHom ℝ) f
    let gℝ := fun i => MvPolynomial.map (Rat.castHom ℝ) (g i)
    let K := basicClosedSet gℝ
    K.Nonempty →
    (∃ N : ℝ, C N - (∑ j : Fin n, X j ^ 2) ∈ generatedQuadraticModule gℝ) →
    0 < ε →
    ∃ (l : ℚ) (B : ℕ) (z : Variable n k B → RealAlgebraic),
      Realizes B f g l ε z ∧
      SquareIdentity (MvPolynomial.map (Rat.castHom RealAlgebraic) f - C (l : RealAlgebraic))
        (fun i => MvPolynomial.map (Rat.castHom RealAlgebraic) (g i)) (decodedSquare z) ∧
      let a : Fin n → ℝ := fun j => (z (Sum.inr j) : ℝ)
      a ∈ K ∧ 0 ≤ eval a fℝ - (l : ℝ) ∧ eval a fℝ - (l : ℝ) < (ε : ℝ)

end Specs.JointGeometry.GEO13_D03_06_Existence
