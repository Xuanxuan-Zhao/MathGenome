import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GLatticeFlag
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolytopeHull

open scoped Pointwise
open A056.GLattice
namespace A056.Geometry.GEhrhartSpanSpec

def reduction : Prop :=
  ∀ {n d : ℕ} {Q : Set (E n)}, IsPolytope Q → Q.Nonempty →
    affineDim Q = d → Q.extremePoints ℝ ⊆ integerGrid →
    ∃ (v : E n) (e : E d →ₗᵢ[ℝ] E n) (B : E d ≃ₗ[ℝ] E d) (P : Set (E d)),
      v ∈ Q.extremePoints ℝ ∧
      LinearMap.range e.toLinearMap = affineDirection Q ∧
      (embed e (lattice B) : Set (E n)) = integerGrid ∩ (affineDirection Q : Set (E n)) ∧
      Q = (fun x => e (B x) + v) '' P ∧
      IsPolytope P ∧ P.Nonempty ∧ affineSpan ℝ P = ⊤ ∧ P.extremePoints ℝ ⊆ integerGrid ∧
      (∀ k : ℕ, ((k : ℝ) • Q ∩ integerGrid).ncard = ((k : ℝ) • P ∩ integerGrid).ncard) ∧
      (∀ k : ℕ, 0 < k →
        (intrinsicInterior ℝ ((k : ℝ) • Q) ∩ integerGrid).ncard =
        (intrinsicInterior ℝ ((k : ℝ) • P) ∩ integerGrid).ncard) ∧
      euclideanVolume d P = spanVolume e ((fun x => x - v) '' Q) / covolume B ∧
      (d = 0 → euclideanVolume d P = 1 ∧
        ∀ k : ℕ, ((k : ℝ) • Q ∩ integerGrid).ncard = 1 ∧
          (intrinsicInterior ℝ ((k : ℝ) • Q) ∩ integerGrid).ncard = 1)

end A056.Geometry.GEhrhartSpanSpec
