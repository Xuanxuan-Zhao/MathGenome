import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GSectionProfile
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GInverseMass

open MeasureTheory Set
open scoped RealInnerProductSpace Pointwise
namespace A056.Geometry.GBMProfileStepSpec

def lowerDimensionalBM (d : ℕ) : Prop :=
  ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W],
    Module.finrank ℝ W = d → ∀ A B : ConvexBody W,
    (interior (A : Set W)).Nonempty → (interior (B : Set W)).Nonempty →
    ∀ s ∈ Ioo (0 : ℝ) 1,
    (1-s) * volume.real (A : Set W) ^ (1 / (d : ℝ)) +
      s * volume.real (B : Set W) ^ (1 / (d : ℝ)) ≤
      volume.real ((↑((1-s) • A + s • B)) : Set W) ^ (1 / (d : ℝ))

def profile_step : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V],
    1 < Module.finrank ℝ V → lowerDimensionalBM (Module.finrank ℝ V - 1) →
    ∀ K L : ConvexBody V, (interior (K : Set V)).Nonempty →
    (interior (L : Set V)).Nonempty → volume.real (K : Set V) = volume.real (L : Set V) →
    ∀ s ∈ Ioo (0 : ℝ) 1,
    let C := (1-s) • K + s • L
    volume.real (K : Set V) ≤ volume.real (C : Set V) ∧
    (volume.real (C : Set V) = volume.real (K : Set V) →
      ∃ (hk : 0 < volume (K : Set V)) (hl : 0 < volume (L : Set V)),
      ∀ u : V, ‖u‖ = 1 →
      let I := Ioo (-bodySupport K (-u)) (bodySupport K u)
      let J := Ioo (-bodySupport L (-u)) (bodySupport L u)
      let f := fun t : ℝ => volume.real {x : (ℝ ∙ u)ᗮ | t • u + (x : V) ∈ K}
      let g := fun t : ℝ => volume.real {x : (ℝ ∙ u)ᗮ | t • u + (x : V) ∈ L}
      let T := fun t : ℝ => t + ⟪volumeCentroid L hl - volumeCentroid K hk, u⟫
      StrictMonoOn T I ∧ BijOn T I J ∧
      ∀ t ∈ I, cumulativeMass J g (volume.real (L : Set V)) (T t) =
        cumulativeMass I f (volume.real (K : Set V)) t)

end A056.Geometry.GBMProfileStepSpec
