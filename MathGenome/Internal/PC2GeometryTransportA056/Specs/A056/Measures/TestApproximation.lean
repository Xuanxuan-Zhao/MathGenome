import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData
import Mathlib.Analysis.Calculus.ContDiff.Basic

open scoped ContDiff
namespace A056.TestApproximation.Spec

def continuousApprox : Prop :=
  ∀ {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {U : Set (E d)}, IsOpen U →
    ∀ f : E d → V, Continuous f → HasCompactSupport f → tsupport f ⊆ U →
    ∀ ε : ℝ, 0 < ε → ∃ g : E d → V, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      tsupport g ⊆ U ∧ ((∀ x, ‖f x‖ ≤ 1) → ∀ x, ‖g x‖ ≤ 1) ∧
      ∀ x, dist (g x) (f x) < ε

def c1Approx : Prop :=
  ∀ {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {U : Set (E d)}, IsOpen U →
    ∀ f : E d → V, ContDiff ℝ 1 f → HasCompactSupport f → tsupport f ⊆ U →
    ∀ ε : ℝ, 0 < ε → ∃ g : E d → V, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      tsupport g ⊆ U ∧ ((∀ x, ‖f x‖ ≤ 1) → ∀ x, ‖g x‖ ≤ 1) ∧
      ∀ x, dist (g x) (f x) < ε ∧ dist (fderiv ℝ g x) (fderiv ℝ f x) < ε

/-- Works for every sequence of compact sets, in particular any compact exhaustion. -/
def countableApprox : Prop :=
  ∀ {d : ℕ} (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {U : Set (E d)}, IsOpen U →
    ∀ K : ℕ → Set (E d), (∀ i, IsCompact (K i)) → (∀ i, K i ⊆ U) →
    ∃ S : Set (E d → V), S.Countable ∧
      (∀ g ∈ S, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧ ∀ x, ‖g x‖ ≤ 1) ∧
      ∀ i, ∃ L : Set (E d), IsCompact L ∧ K i ⊆ interior L ∧ L ⊆ U ∧
        ∀ f : E d → V, ContDiff ℝ 1 f → tsupport f ⊆ K i → (∀ x, ‖f x‖ ≤ 1) →
        ∀ ε : ℝ, 0 < ε → ∃ g ∈ S, tsupport g ⊆ L ∧
          ∀ x, dist (g x) (f x) < ε ∧ dist (fderiv ℝ g x) (fderiv ℝ f x) < ε

end A056.TestApproximation.Spec
