import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace FourVolumeAnalysis.AN17.Specs

local notation "E" n:max => EuclideanSpace ℝ (Fin n)

def boxQuadraticDuality : Prop :=
  ∀ {n m : ℕ} (A : E n →ₗ[ℝ] E m) (b : E n) (a : Fin m → ℝ),
    (∀ i, 0 < a i) →
    let K : Set (E m) := {y | ∀ i, |y i| ≤ a i}
    (∃ x₀, A x₀ ∈ interior K) →
    let P := fun x : E n => ‖x - b‖ ^ 2 / 2
    let D := fun q : E m => inner ℝ q (A b) - ‖LinearMap.adjoint A q‖ ^ 2 / 2 -
      ∑ i, a i * |q i|
    ∃ x, (A x ∈ K ∧ ∀ y, A y ∈ K → P x ≤ P y) ∧
      (∀ y, A y ∈ K → P y = P x → y = x) ∧
      (∃ q, (∀ r, D r ≤ D q) ∧ P x = D q) ∧
      ∀ q, (∀ r, D r ≤ D q) →
        x = b - LinearMap.adjoint A q ∧ ∀ i, q i * A x i = a i * |q i|

end FourVolumeAnalysis.AN17.Specs
