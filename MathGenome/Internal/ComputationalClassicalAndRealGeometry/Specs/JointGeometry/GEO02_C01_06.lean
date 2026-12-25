import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C01_06_Stop
import Mathlib.Data.Rat.Defs

namespace JointGeometry.RationalReconstruction

/-- The numerator and denominator of a rational are already coprime, with positive denominator. -/
def IsReconstruction (M A B u : ℤ) (q : ℚ) : Prop :=
  |q.num| ≤ A ∧ 1 ≤ (q.den : ℤ) ∧ (q.den : ℤ) ≤ B ∧
    q.den.Coprime M.natAbs ∧ q.num ≡ u * (q.den : ℤ) [ZMOD M]

instance (M A B u : ℤ) (q : ℚ) : Decidable (IsReconstruction M A B u q) := by
  unfold IsReconstruction
  infer_instance

abbrev ReconstructType := ℤ → ℤ → ℤ → ℤ → Option ℚ

/-- Stop at the first bounded Euclidean remainder, normalize the ratio, and test it. -/
def reconstructSpec (M A B u : ℤ) : Option ℚ :=
  let p := stopRowsSpec M A (u % M)
  let q := Rat.divInt p.2.1 p.2.2
  if IsReconstruction M A B u q then some q else none

def ReconstructionUniqueSpec : Prop :=
  ∀ M A B u : ℤ, 0 < A → 0 < B → 2 * A * B < M →
    ∀ q q' : ℚ, IsReconstruction M A B u q → IsReconstruction M A B u q' → q = q'

def ReconstructionCorrectSpec : Prop :=
  ∀ M A B u : ℤ, 0 < A → 0 < B → 2 * A * B < M →
    (∀ q : ℚ, reconstructSpec M A B u = some q ↔ IsReconstruction M A B u q) ∧
    (reconstructSpec M A B u = none ↔ ¬ ∃ q : ℚ, IsReconstruction M A B u q)

end JointGeometry.RationalReconstruction
