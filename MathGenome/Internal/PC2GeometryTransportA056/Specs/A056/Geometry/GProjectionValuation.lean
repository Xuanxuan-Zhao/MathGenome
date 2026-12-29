import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GValuationData

noncomputable section
open MeasureTheory
open scoped Pointwise
namespace A056.Geometry
variable {n k : ℕ}

def projectedVolume (K : Set (E n)) (W : G n k) : ℝ :=
  volume.real ((planeSubspace W).orthogonalProjectionOnto '' K)

def meanProjectedVolume (V : G n k) (K : Set (E n)) : ℝ :=
  ∫ W, projectedVolume K W ∂ν V

namespace GProjectionValuationSpec

def projectedVolumeType := ∀ {d j : ℕ}, Set (E d) → G d j → ℝ
def projectedVolumeValue (K : Set (E n)) (W : G n k) : ℝ :=
  volume.real ((planeSubspace W).orthogonalProjectionOnto '' K)

def meanProjectedVolumeType := ∀ {d j : ℕ}, G d j → Set (E d) → ℝ
def meanProjectedVolumeValue (V : G n k) (K : Set (E n)) : ℝ :=
  ∫ W, projectedVolume K W ∂ν V

def projectedVolume_continuous : Prop :=
  ∀ {d j : ℕ} (K : Set (E d)), IsCompact K → Convex ℝ K →
    Continuous (projectedVolume K : G d j → ℝ)

def meanProjectedVolume_valuation : Prop :=
  ∀ {d j : ℕ} (V : G d j), IsContinuousInvariantValuation (meanProjectedVolume V)

def meanProjectedVolume_smul : Prop :=
  ∀ {d j : ℕ} (V : G d j) (K : Set (E d)), IsCompact K → Convex ℝ K →
    ∀ t : ℝ, 0 ≤ t → meanProjectedVolume V (t • K) = t ^ j * meanProjectedVolume V K

def meanProjectedVolume_zero : Prop :=
  ∀ {d : ℕ} (V : G d 0) (K : Set (E d)), K.Nonempty → meanProjectedVolume V K = 1

end GProjectionValuationSpec
end A056.Geometry
