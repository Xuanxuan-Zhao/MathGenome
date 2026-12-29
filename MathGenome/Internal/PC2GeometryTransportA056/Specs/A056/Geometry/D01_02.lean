import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GFirstMixed
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C04_07

open MeasureTheory Set
namespace A056.Geometry.D01_02Spec

def wulff : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {m : ℕ}, Module.finrank ℝ V = m + 1 → 1 ≤ m →
    ∀ K W : ConvexBody V, (interior (K : Set V)).Nonempty →
    (interior (W : Set V)).Nonempty →
    let P := ∫ x, bodySupport W x.val ∂(mixedAreaMeasure (fun _ : Fin m => K) :
      Measure (Metric.sphere (0 : V) 1))
    let B := ((m+1 : ℕ) : ℝ) ^ (m+1) * volume.real (W : Set V) * volume.real (K : Set V) ^ m
    B ≤ P ^ (m+1) ∧ (B = P ^ (m+1) ↔
      ∃ a : ℝ, 0 < a ∧ ∃ b : V, (K : Set V) = (fun x : V => a • x + b) '' (W : Set V))

def isoperimetric : Prop :=
  ∀ {m : ℕ}, 1 ≤ m → ∀ K : ConvexBody (E (m+1)),
    (interior (K : Set (E (m+1)))).Nonempty →
    let P := (H (m : ℝ) (frontier (K : Set (E (m+1))))).toReal
    let B := ((m+1 : ℕ) : ℝ) ^ (m+1) * (κ (m+1)).toReal *
      volume.real (K : Set (E (m+1))) ^ m
    B ≤ P ^ (m+1) ∧ (B = P ^ (m+1) ↔
      ∃ r : ℝ, 0 < r ∧ ∃ b : E (m+1), (K : Set (E (m+1))) = Metric.closedBall b r)

def minkowski_wulff : Prop := GFirstMixedSpec.first_mixed ∧ wulff ∧ isoperimetric

end A056.Geometry.D01_02Spec
