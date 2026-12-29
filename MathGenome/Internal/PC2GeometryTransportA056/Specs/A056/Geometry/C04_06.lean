import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GValuationLaw
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GOrthogonalSlices

namespace A056.Geometry.C04_06Spec

def steinerLaws : Prop :=
  GSteinerSpec.steiner.{0} ∧ GSteinerSpec.steiner_unique.{0} ∧
  GSteinerSpec.intrinsicVolume_coeff.{0} ∧ GSteinerSpec.intrinsicVolume_zero.{0} ∧
  GSteinerSpec.intrinsicVolume_top.{0} ∧ GSteinerSpec.continuous_intrinsicVolume.{0} ∧
  GSteinerSpec.intrinsicVolume_rigidMotion.{0,0} ∧ GSteinerSpec.intrinsicVolume_smul.{0} ∧
  GSteinerSpec.intrinsicVolumeSet_empty.{0} ∧ GSteinerSpec.intrinsicVolumeSet_coe.{0} ∧
  GValuationLawSpec.intrinsicVolumeSet_valuation.{0}

def intrinsicVolume_embedding : Prop :=
  ∀ {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (e : V →ₗᵢ[ℝ] W) (b : W) (K : ConvexBody V) (L : ConvexBody W),
    (L : Set W) = (fun x => e x + b) '' (K : Set V) →
    ∀ j : ℕ, intrinsicVolume j L = intrinsicVolume j K

def intrinsicVolume_above_dim : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (K : ConvexBody V) (j : ℕ), Module.finrank ℝ (vectorSpan ℝ (K : Set V)) < j →
    intrinsicVolume j K = 0

end A056.Geometry.C04_06Spec
