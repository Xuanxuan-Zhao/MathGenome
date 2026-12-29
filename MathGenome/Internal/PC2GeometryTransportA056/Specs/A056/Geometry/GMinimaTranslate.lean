import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GMinima

open MeasureTheory
open scoped Pointwise ENNReal
namespace A056.Geometry
open GLattice

namespace GMinimaTranslateSpec

/-- The span argument works without imposing coordinates on the attaining flag.
Indices i and j are zero-based, so i.val + 1 directions precede j. -/
def minimaTranslate : Prop :=
  ∀ {n : ℕ} [NeZero n] (K : ConvexBody (E n)),
    -(K : Set (E n)) = (K : Set (E n)) →
    (interior (K : Set (E n))).Nonempty →
    ∀ q : ℕ, 0 < q →
    let Q : Set (E n) := integerGrid ∩ {x | ∀ k, x k ∈ Set.Icc (-(q : ℝ)) q}
    let m := successiveMinimum K (lattice (LinearEquiv.refl ℝ (E n)))
    let V := fun i => volume (Q + (m i / 2) • (K : Set (E n)))
    V 0 = (2 * (q : ℝ≥0∞) + 1)^n * ENNReal.ofReal (m 0 / 2)^n * volume (K : Set (E n)) ∧
    ∀ i j : Fin n, j.val = i.val + 1 →
      ENNReal.ofReal (m j / m i)^(n - j.val) * V i ≤ V j

end GMinimaTranslateSpec
end A056.Geometry
