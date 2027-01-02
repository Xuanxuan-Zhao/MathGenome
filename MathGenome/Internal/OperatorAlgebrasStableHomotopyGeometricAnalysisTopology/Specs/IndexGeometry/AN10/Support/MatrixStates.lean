import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C03.Gns
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Rank

namespace IndexGeometry.AN10.MatrixStates
open C03.States.Spec Star.Spec Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator InnerProductSpace
universe u
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Vec (n : ℕ) := EuclideanSpace ℂ (Fin n)

namespace Spec
def classification : Prop :=
  ∀ (n : ℕ) (f : Mat n →L[ℂ] ℂ), IsState _ f ↔
    ∃! r : Mat n, r.PosSemidef ∧ r.trace = 1 ∧ ∀ a, f a = trace (r * a)

def realization : Prop :=
  ∀ (n : ℕ) (r : Mat n), r.PosSemidef → r.trace = 1 →
    ∃ f : Mat n →L[ℂ] ℂ, IsState _ f ∧ ∀ a, f a = trace (r * a)

def purity : Prop :=
  ∀ (n : ℕ) (r : Mat n) (f : Mat n →L[ℂ] ℂ), r.PosSemidef → r.trace = 1 →
    (∀ a, f a = trace (r * a)) → (IsPureState _ f ↔ r.rank = 1)

def model : Prop :=
  ∀ (n : ℕ), 1 < n → ∀ (r : Mat n) (f : Mat n →L[ℂ] ℂ),
    r.PosSemidef → r.trace = 1 → (∀ a, f a = trace (r * a)) → r.rank = 1 →
    ¬ IsFaithful _ f ∧ ∃ v : Vec n, ‖v‖ = 1 ∧
      (∀ a, f a = ⟪v, (toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) a v⟫_ℂ) ∧
      Function.Surjective (fun a : Mat n => (toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) a v) ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : Representation (Mat n) H) (ξ : H), Cyclic _ _ π ξ →
        (∀ a, f a = ⟪ξ, π a ξ⟫_ℂ) →
        Function.Injective π ∧ ∃! U : H ≃ₗᵢ[ℂ] Vec n,
          U ξ = v ∧ ∀ a x, U (π a x) = (toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) a (U x)
end Spec
end IndexGeometry.AN10.MatrixStates
