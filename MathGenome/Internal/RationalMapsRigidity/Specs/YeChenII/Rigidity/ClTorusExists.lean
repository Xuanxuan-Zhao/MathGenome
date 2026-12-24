import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClLattes
import Mathlib.Algebra.BigOperators.Finsupp.Basic

namespace YeChenII.ClTorusExistsSpec

open ClFlatSpec ClLattesSpec
open DiskSpec (S sphereInfty)

/-- The square lattice has a holomorphic sign quotient of degree two.
The pole is the zero class, and the fibre divisors record actual local orders. -/
def exists_squareSignQuotient_type : Prop :=
  ∃ (Λ : FullLattice) (π : FlatTorus Λ → S) (e : FlatTorus Λ → ℕ),
    Λ.carrier = Submodule.span ℤ ({1, Complex.I} : Set ℂ) ∧
    IsFlatSignQuotient Λ π ∧
    (∀ u, π u = sphereInfty ↔ u = 0) ∧
    (∀ u, HasFlatSphereMultiplicity Λ π u (e u)) ∧
    ∀ b : S, ∃ D : FlatTorus Λ →₀ ℕ,
      (∀ u, D u ≠ 0 ↔ π u = b) ∧
      (∀ u, π u = b → D u = e u) ∧
      D.sum (fun _ n => n) = 2

end YeChenII.ClTorusExistsSpec
