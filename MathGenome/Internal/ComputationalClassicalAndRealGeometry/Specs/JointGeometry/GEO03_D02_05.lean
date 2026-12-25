import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Poncelet
import Mathlib.Dynamics.PeriodicPts.Defs

namespace JointGeometry.Specs.GEO03.Poncelet

/-- Poncelet closure for two strictly nested ellipses in an oriented real affine
plane. The affine parametrizations of the ellipses may have either orientation.
The graph condition identifies the map with the left tangent chord construction. -/
def PonceletClosure : Prop :=
  ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    (o : P ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (K C : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] P), StrictlyNested K C →
    ∃ T : boundary K → boundary K,
      (∀ p q : boundary K, LeftStep o K C p.val q.val ↔ T p = q) ∧
      (∀ (n : ℕ) (p q : boundary K),
        Function.IsPeriodicPt T n p → Function.IsPeriodicPt T n q) ∧
      (∀ (n : ℕ) (p q : boundary K), 0 < n →
        Function.minimalPeriod T p = n → Function.minimalPeriod T q = n)

end JointGeometry.Specs.GEO03.Poncelet
