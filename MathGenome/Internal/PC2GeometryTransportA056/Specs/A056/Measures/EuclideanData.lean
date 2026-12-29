import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.MeasureTheory.Measure.NullMeasurable

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace A056

/-- Euclidean coordinates in all dimensions, including zero. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- For Euclidean product domains. Joint Borel laws can use ordinary products. -/
abbrev EProd (m n : ℕ) := WithLp 2 (E m × E n)

/-- Borel volume. Evaluation on any set gives its outer volume.
Use NullMeasurableSet and AEMeasurable relative to this measure for
completed sets and functions on the original Borel space. -/
abbrev euclideanVolume (d : ℕ) : Measure (E d) := volume

/-- Explicit completion on the same underlying points. -/
abbrev lebesgueVolume (d : ℕ) : Measure (NullMeasurableSpace (E d) (euclideanVolume d)) :=
  (euclideanVolume d).completion

/-- Open unit ball mass. -/
def ω (d : ℕ) : ℝ≥0∞ := euclideanVolume d (Metric.ball 0 1)

/-- Coordinate volume on the range of an affine isometry, as an ambient measure. -/
def planeVolume {d n : ℕ} (f : E d →ᵃⁱ[ℝ] E n) : Measure (E n) :=
  (euclideanVolume d).map f

namespace EuclideanDataSpec

def EType := ℕ → Type
def EValue : EType := fun d => EuclideanSpace ℝ (Fin d)
def EProdType := ℕ → ℕ → Type
def EProdValue : EProdType := fun m n => WithLp 2 (E m × E n)
def euclideanVolumeType := (d : ℕ) → Measure (E d)
def euclideanVolumeValue : euclideanVolumeType := fun _ => volume
def lebesgueVolumeType := (d : ℕ) → Measure (NullMeasurableSpace (E d) volume)
def lebesgueVolumeValue : lebesgueVolumeType := fun d => (volume : Measure (E d)).completion
def ωType := ℕ → ℝ≥0∞
def ωValue : ωType := fun d => volume (Metric.ball (0 : E d) 1)
def planeVolumeType := ∀ {d n : ℕ}, (E d →ᵃⁱ[ℝ] E n) → Measure (E n)
def planeVolumeValue : planeVolumeType := fun {d _} f => (volume : Measure (E d)).map f

def ω_zero : Prop := ω 0 = 1
def euclideanVolume_zero : Prop := euclideanVolume 0 = Measure.dirac 0
def lebesgueVolume_apply : Prop :=
  ∀ {d : ℕ} (s : Set (E d)), lebesgueVolume d s = euclideanVolume d s
def planeVolume_apply : Prop :=
  ∀ {d n : ℕ} (f : E d →ᵃⁱ[ℝ] E n) (s : Set (E n)),
    planeVolume f s = euclideanVolume d (f ⁻¹' s)

end EuclideanDataSpec
end A056
