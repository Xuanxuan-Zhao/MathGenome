import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GEhrhartSpan
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GEhrhartPolynomial

open scoped Pointwise
open A056.GLattice
namespace A056.Geometry.D03_08Spec

/-- The isometry identifies the direction space with Euclidean d-space.
The columns of B give a basis of the entire induced lattice in those coordinates. -/
def ehrhart : Prop :=
  ∀ {n d : ℕ} {Q : Set (E n)}, IsPolytope Q → Q.Nonempty →
    affineDim Q = d → Q.extremePoints ℝ ⊆ integerGrid →
    ∃ (p : Polynomial ℚ) (v : E n) (e : E d →ₗᵢ[ℝ] E n) (B : E d ≃ₗ[ℝ] E d),
      p.degree = d ∧
      (∀ k : ℕ, p.eval (k : ℚ) = (((k : ℝ) • Q ∩ integerGrid).ncard : ℚ)) ∧
      (∀ k : ℕ, 0 < k → (-1 : ℚ)^d * p.eval (-(k : ℚ)) =
        ((intrinsicInterior ℝ ((k : ℝ) • Q) ∩ integerGrid).ncard : ℚ)) ∧
      v ∈ Q.extremePoints ℝ ∧
      LinearMap.range e.toLinearMap = affineDirection Q ∧
      (embed e (lattice B) : Set (E n)) = integerGrid ∩ (affineDirection Q : Set (E n)) ∧
      (p.leadingCoeff : ℝ) = (spanVolume e ((fun x => x - v) '' Q) / covolume B).toReal ∧
      (d = 0 → p = 1 ∧ spanVolume e ((fun x => x - v) '' Q) / covolume B = 1)

end A056.Geometry.D03_08Spec
