import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KPlanes

noncomputable section

namespace Geo05.KLorentz.Spec

open KPlanes

/-- Preservation of the Lorentz product on the future unit sheet. -/
def PreservesLorentz {κ : ℝ} (e : Hyperbolic κ ≃ Hyperbolic κ) : Prop :=
  ∀ x y, KPlanes.Spec.lorentz κ (e x) (e y) = KPlanes.Spec.lorentz κ x y

/-- Boost in the plane of the time axis and the first spatial axis. -/
def HasBoostCoordinates {κ : ℝ} (r : ℝ) (e : Hyperbolic κ ≃ Hyperbolic κ) : Prop :=
  ∀ x, (e x).time = x.time * Real.cosh r + x.space 0 * Real.sinh r ∧
    (e x).space 0 = x.space 0 * Real.cosh r + x.time * Real.sinh r ∧
    (e x).space 1 = x.space 1

/-- A rotation or reflection of the transverse Euclidean plane. -/
def HasSpatialCoordinates {κ : ℝ} (A : Flat ≃ₗᵢ[ℝ] Flat)
    (e : Hyperbolic κ ≃ Hyperbolic κ) : Prop :=
  ∀ x, (e x).time = x.time ∧ (e x).space = A x.space

def boostExists : Prop :=
  ∀ (κ r : ℝ), ∃ e : Hyperbolic κ ≃ Hyperbolic κ,
    HasBoostCoordinates r e ∧ PreservesLorentz e

def spatialExists : Prop :=
  ∀ (κ : ℝ) (A : Flat ≃ₗᵢ[ℝ] Flat), ∃ e : Hyperbolic κ ≃ Hyperbolic κ,
    HasSpatialCoordinates A e ∧ PreservesLorentz e ∧
      e (KPlanes.Spec.hyperbolicPole κ) = KPlanes.Spec.hyperbolicPole κ

/-- The orbit of the pole is obtained by a nonnegative boost followed by a
spatial orthogonal transformation fixing the pole. -/
def poleOrbit : Prop :=
  ∀ (κ : ℝ) (x : Hyperbolic κ),
    ∃ (r : ℝ) (A : Flat ≃ₗᵢ[ℝ] Flat) (b s : Hyperbolic κ ≃ Hyperbolic κ),
      0 ≤ r ∧ HasBoostCoordinates r b ∧ HasSpatialCoordinates A s ∧
      PreservesLorentz b ∧ PreservesLorentz s ∧ s (b (KPlanes.Spec.hyperbolicPole κ)) = x

def transitive : Prop :=
  ∀ (κ : ℝ) (x y : Hyperbolic κ),
    ∃ e : Hyperbolic κ ≃ Hyperbolic κ, PreservesLorentz e ∧ e x = y

def oneLeLorentz : Prop :=
  ∀ (κ : ℝ) (x y : Hyperbolic κ), 1 ≤ KPlanes.Spec.lorentz κ x y

def lorentzEqOne : Prop :=
  ∀ (κ : ℝ) (x y : Hyperbolic κ), KPlanes.Spec.lorentz κ x y = 1 ↔ x = y

def polarRepresentation : Prop :=
  ∀ (κ : ℝ) (x : Hyperbolic κ), ∃ u : Direction,
    0 ≤ Real.arcosh x.time ∧ KPlanes.Spec.hyperbolicPolar κ (Real.arcosh x.time) u = x

def polarRadius : Prop :=
  ∀ (κ r : ℝ) (u : Direction), 0 ≤ r →
    Real.arcosh (KPlanes.Spec.hyperbolicPolar κ r u).time = r

def polarDirectionUnique : Prop :=
  ∀ (κ r : ℝ) (u v : Direction), 0 < r →
    KPlanes.Spec.hyperbolicPolar κ r u = KPlanes.Spec.hyperbolicPolar κ r v → u = v

def polarZero : Prop :=
  ∀ (κ : ℝ) (u : Direction),
    KPlanes.Spec.hyperbolicPolar κ 0 u = KPlanes.Spec.hyperbolicPole κ

end Geo05.KLorentz.Spec
