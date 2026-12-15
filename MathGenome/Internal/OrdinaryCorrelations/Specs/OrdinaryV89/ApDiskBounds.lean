import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.LocalExtr

open Metric Polynomial Set

namespace OrdinaryV89.ApDiskBoundsSpec

/-- The maximum modulus on a closed disk is attained on its circle. -/
def maximumModulus : Prop :=
  ∀ {f : ℂ → ℂ} {a : ℂ} {r : ℝ}, 0 < r →
    DifferentiableOn ℂ f (ball a r) → ContinuousOn f (closedBall a r) →
    ∃ w ∈ sphere a r, ∀ z ∈ closedBall a r, ‖f z‖ ≤ ‖f w‖

/-- A local maximum of the modulus at an interior point forces constancy
throughout the connected holomorphic domain. -/
def constantOfLocalMaximum : Prop :=
  ∀ {U : Set ℂ} {f : ℂ → ℂ} {a : ℂ},
    IsOpen U → IsPreconnected U → DifferentiableOn ℂ f U → a ∈ U →
    IsLocalMax (fun z ↦ ‖f z‖) a → EqOn f (fun _ ↦ f a) U

/-- The half-plane transform is defined and satisfies the Schwarz bound
on the whole open disk, including its center. -/
def halfPlaneDiskBound : Prop :=
  ∀ {g : ℂ → ℂ} {a : ℂ} {r : ℝ}, 0 < r →
    DifferentiableOn ℂ g (ball a r) → (∀ z ∈ ball a r, 0 ≤ (g z).re) →
    0 < (g a).re → (g a).im = 0 →
    ∀ z ∈ ball a r, g z + g a ≠ 0 ∧
      ‖(g z - g a) / (g z + g a)‖ ≤ ‖z - a‖ / r

/-- Every nonconstant complex polynomial has a complex root. -/
def polynomialHasRoot : Prop :=
  ∀ {P : Polynomial ℂ}, 0 < P.natDegree → ∃ ρ : ℂ, P.eval ρ = 0

/-- Use the multiset of roots so that each root contributes with its
multiplicity and the polynomial 1 gives an empty product and sum. -/
def normalizedRootFactorization : Prop :=
  ∀ {P : Polynomial ℂ}, P.eval 0 = 1 →
    (∀ ρ ∈ P.roots, ρ ≠ 0) ∧
    (∀ z : ℂ, P.eval z = (P.roots.map fun ρ ↦ 1 - z / ρ).prod) ∧
    P.coeff 1 = -(P.roots.map fun ρ ↦ 1 / ρ).sum

end OrdinaryV89.ApDiskBoundsSpec
