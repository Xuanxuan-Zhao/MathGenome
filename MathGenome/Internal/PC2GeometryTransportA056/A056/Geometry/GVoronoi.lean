import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GVoronoi

noncomputable section
open scoped ENNReal
namespace A056.Geometry.GVoronoi

abbrev voronoiCell : ∀ {n : ℕ}, Submodule ℤ (E n) → Set (E n) :=
  @A056.Geometry.voronoiCell

abbrev coveringRadius : ∀ {n : ℕ}, Submodule ℤ (E n) → ℝ :=
  @A056.Geometry.coveringRadius

abbrev ballPacking : ∀ {n : ℕ}, Submodule ℤ (E n) → ℝ → Prop :=
  @A056.Geometry.ballPacking

abbrev ballCovering : ∀ {n : ℕ}, Submodule ℤ (E n) → ℝ → Prop :=
  @A056.Geometry.ballCovering

abbrev ballMultiplicity : ∀ {n : ℕ}, Submodule ℤ (E n) → ℝ → E n → ℝ≥0∞ :=
  @A056.Geometry.ballMultiplicity

abbrev spatialMean : ∀ {n : ℕ}, (E n ≃ₗ[ℝ] E n) → ℝ → ℝ≥0∞ :=
  @A056.Geometry.spatialMean

abbrev isTriangular : Submodule ℤ (E 2) → ℝ → Prop :=
  @A056.Geometry.isTriangular

end A056.Geometry.GVoronoi
