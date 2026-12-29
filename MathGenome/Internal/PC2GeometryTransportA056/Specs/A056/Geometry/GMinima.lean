import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GLatticeData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GBodies

noncomputable section
open scoped Pointwise
namespace A056.Geometry

/-- C05.04. Index i represents the (i.val + 1)-st minimum. The formula
is total, with the minima results intended for GLattice.isFull L and
origin-symmetric K with nonempty interior. A Fin n index forces n ≥ 1. -/
def successiveMinimum {n : ℕ} (K : ConvexBody (E n)) (L : Submodule ℤ (E n))
    (i : Fin n) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ i.val + 1 ≤
    Module.finrank ℝ (Submodule.span ℝ ((L : Set (E n)) ∩ t • (K : Set (E n))))}

/-- C05.05. The Euclidean successive minima sᵢ for the closed unit ball. -/
def euclideanMinimum {n : ℕ} (L : Submodule ℤ (E n)) (i : Fin n) : ℝ :=
  successiveMinimum (unitBody (E n)) L i

namespace GMinimaSpec

def successiveMinimumType :=
  ∀ {n : ℕ}, ConvexBody (E n) → Submodule ℤ (E n) → Fin n → ℝ

def successiveMinimumValue : successiveMinimumType :=
  fun {n} K L i => sInf {t : ℝ | 0 < t ∧ i.val + 1 ≤
    Module.finrank ℝ (Submodule.span ℝ ((L : Set (E n)) ∩ t • (K : Set (E n))))}

def euclideanMinimumType := ∀ {n : ℕ}, Submodule ℤ (E n) → Fin n → ℝ

def euclideanMinimumValue : euclideanMinimumType :=
  fun {n} L i => successiveMinimum (unitBody (E n)) L i

end GMinimaSpec
end A056.Geometry
