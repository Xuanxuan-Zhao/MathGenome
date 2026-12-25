import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Cones
import Mathlib.Basic.Real.Basic

namespace Specs.JointGeometry.GEO13

open MvPolynomial
open scoped BigOperators

def HasArchimedeanPropertyType :=
  ∀ {n : ℕ}, Set (MvPolynomial (Fin n) ℝ) → Prop

/-- Every polynomial has a single positive real bound that works for both signs. -/
def HasArchimedeanProperty {n : ℕ} (M : Set (MvPolynomial (Fin n) ℝ)) : Prop :=
  ∀ a : MvPolynomial (Fin n) ℝ, ∃ N : ℝ, 0 < N ∧ C N + a ∈ M ∧ C N - a ∈ M

def archimedean_iff_ball : Prop :=
  ∀ {n : ℕ} (M : Set (MvPolynomial (Fin n) ℝ)), IsQuadraticModule M →
    (HasArchimedeanProperty M ↔
      ∃ B : ℝ, 0 < B ∧ C B - (∑ j : Fin n, X j ^ 2) ∈ M)

def squareBound_of_archimedean : Prop :=
  ∀ {n : ℕ} (M : Set (MvPolynomial (Fin n) ℝ)), IsQuadraticModule M →
    HasArchimedeanProperty M →
    ∀ a : MvPolynomial (Fin n) ℝ, ∃ B : ℝ, 0 < B ∧ C B - a ^ 2 ∈ M

end Specs.JointGeometry.GEO13
