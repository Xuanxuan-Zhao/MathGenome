import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GBodies
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open MeasureTheory MvPolynomial
universe u
namespace A056.Geometry.GVolumePolynomialSpec

def volumePolynomial : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (m : ℕ),
    ∃ P : (Fin m → ConvexBody V) → MvPolynomial (Fin m) ℝ,
      (∀ K, (P K).IsHomogeneous (Module.finrank ℝ V)) ∧
      (∀ K (t : Fin m → ℝ), (∀ i, 0 ≤ t i) →
        volume.real ((∑ i, t i • K i : ConvexBody V) : Set V) = eval t (P K)) ∧
      (∀ K (q : MvPolynomial (Fin m) ℝ), q.IsHomogeneous (Module.finrank ℝ V) →
        (∀ t : Fin m → ℝ, (∀ i, 0 < t i) →
          volume.real ((∑ i, t i • K i : ConvexBody V) : Set V) = eval t q) → q = P K) ∧
      (∀ d, Continuous (fun K => (P K).coeff d)) ∧
      (Module.finrank ℝ V = 0 → ∀ K, P K = 1) ∧
      (Module.finrank ℝ V = 1 → ∀ K, P K = ∑ i, C (volume.real (K i : Set V)) * X i)

end A056.Geometry.GVolumePolynomialSpec
