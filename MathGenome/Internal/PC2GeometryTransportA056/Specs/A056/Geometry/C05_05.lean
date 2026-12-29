import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GCellRadii
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.OpenBallVolumes

open MeasureTheory Metric
open scoped ENNReal
namespace A056.Geometry.C05_05Spec
open GLattice

def geometry : Prop :=
  GCellTilingSpec.shape ∧ GCellTilingSpec.tiling ∧ GCellTilingSpec.volume_eq ∧
  GCellRadiiSpec.packing_iff ∧ GCellRadiiSpec.covering_iff ∧
  GCellRadiiSpec.radius_eq ∧ GCellRadiiSpec.bounds

def mean : Prop := ∀ {n : ℕ} [NeZero n] (B : E n ≃ₗ[ℝ] E n) (r : ℝ), 0 ≤ r →
  spatialMean B r = ω n * ENNReal.ofReal r ^ n / covolume B

def packing : Prop := ∀ {n : ℕ} [NeZero n] (B : E n ≃ₗ[ℝ] E n) (r : ℝ), 0 ≤ r →
  ballPacking (lattice B) r →
  let U := ⋃ v : lattice B, closedBall v.val r
  (ballMultiplicity (lattice B) r =ᵐ[euclideanVolume n] U.indicator (fun _ => 1)) ∧
  spatialMean B r = euclideanVolume n (U ∩ cell B) / covolume B

def covering : Prop := ∀ {n : ℕ} [NeZero n] (B : E n ≃ₗ[ℝ] E n) (r : ℝ), 0 ≤ r →
  ballCovering (lattice B) r →
  (∀ x, 1 ≤ ballMultiplicity (lattice B) r x) ∧
  (∑' v : lattice B, euclideanVolume n (closedBall v.val r ∩ cell B)) / covolume B =
    spatialMean B r

end A056.Geometry.C05_05Spec
