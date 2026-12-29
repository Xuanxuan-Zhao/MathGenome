import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GMotions

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace A056.Geometry.GMotionLawsSpec

def rotation_laws : Prop := ∀ n : ℕ, CompactSpace (SO n) ∧
  IsProbabilityMeasure (rotationHaar n) ∧ ∀ g : SO n,
  (rotationHaar n).map (g * ·) = rotationHaar n ∧
  (rotationHaar n).map (· * g) = rotationHaar n

def rotation_trivial : Prop := ∀ {n : ℕ}, n ≤ 1 → ∀ g : SO n, g = 1

def rotation_planes : Prop := ∀ {n k : ℕ} (V W : G n k),
  (∃ g : SO n, rotatePlane V g.val = W) ∧
  (rotationHaar n).map (fun g => rotatePlane V g.val) = ν W

def rotation_sphere : Prop := ∀ {n : ℕ} [NeZero n], 2 ≤ n → ∀ x : UnitSphere n,
  (∀ y : UnitSphere n, ∃ g : SO n, rotateSphere x g.val = y) ∧
  (rotationHaar n).map (fun g => rotateSphere x g.val) = σ₀ n

def integral_planes : Prop := ∀ {n k : ℕ} (V W : G n k) (f : G n k → ℝ),
  AEStronglyMeasurable f (ν W) →
  (∫ U, f U ∂ν W) = ∫ g, f (rotatePlane V g.val) ∂rotationHaar n

def integral_normals : Prop := ∀ {n k : ℕ} (V : G n k) (g : O n) (f : Set (E n) → ℝ),
  (∫ x, f (affinePlane (rotatePlane V g) x) ∂translationVolume (rotatePlane V g)) =
    ∫ x, f (g '' affinePlane V x) ∂translationVolume V

def integral_affine_planes : Prop := ∀ {n k : ℕ} (V W : G n k) (f : Set (E n) → ℝ),
  AEStronglyMeasurable (fun U => ∫ x, f (affinePlane U x) ∂translationVolume U) (ν W) →
  affineIntegral W f =
    ∫ g, ∫ x, f (g.val '' affinePlane V x) ∂translationVolume V ∂rotationHaar n

end A056.Geometry.GMotionLawsSpec
