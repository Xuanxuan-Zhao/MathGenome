import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Coarse
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HSlim

/-! Statements of D01.03 and its uniform slimness estimate. -/

namespace Geo05.HInvarianceSpec

universe u v

/-- An affine embedding pulls back slimness, with a common Morse witness radius
depending only on the target slimness and the affine constants. -/
def uniformlySlim_of_quasiIsometricEmbeddingWith : Prop :=
  ∀ δ lam ε : ℝ, 0 ≤ δ → 1 ≤ lam → 0 ≤ ε →
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] {f : X → Y},
        SegmentSpec.Geodesic Y → HSlimSpec.UniformlySlim Y δ →
        Specs.Geo05.IsQuasiIsometricEmbeddingWith lam ε f →
        HSlimSpec.UniformlySlim X (lam * (2 * M + δ + ε))

/-- A geodesic metric space quasi-isometrically embedded in a hyperbolic space
is hyperbolic. -/
def hyperbolic_of_quasiIsometricEmbedding : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] {f : X → Y},
    SegmentSpec.Geodesic X → Specs.Geo05.IsQuasiIsometricEmbedding f →
    HSlimSpec.Hyperbolic Y → HSlimSpec.Hyperbolic X

/-- Hyperbolicity is equivalent for quasi-isometric geodesic metric spaces. -/
def hyperbolic_iff_of_quasiIsometry : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] {f : X → Y},
    SegmentSpec.Geodesic X → SegmentSpec.Geodesic Y → Specs.Geo05.IsQuasiIsometry f →
    (HSlimSpec.Hyperbolic X ↔ HSlimSpec.Hyperbolic Y)

end Geo05.HInvarianceSpec
