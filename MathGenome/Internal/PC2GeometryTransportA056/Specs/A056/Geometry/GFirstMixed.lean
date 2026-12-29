import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GMixedCoefficients

open MeasureTheory Set
open scoped Pointwise
namespace A056.Geometry.GFirstMixedSpec

def first_mixed : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {n : ℕ}, Module.finrank ℝ V = n → 2 ≤ n →
    ∀ (K L : ConvexBody V), (interior (K : Set V)).Nonempty →
    ∀ i : Fin n,
    let M := mixedVolume (Function.update (fun _ : Fin n => K) i L)
    let B := volume.real (K : Set V) ^ (((n : ℝ) - 1) / n) *
      volume.real (L : Set V) ^ (1 / (n : ℝ))
    B ≤ M ∧ (B = M ↔
      (∃ a : ℝ, 0 < a ∧ ∃ b : V,
        (L : Set V) = (fun x : V => a • x + b) '' (K : Set V)) ∨
      ∃ x : V, (L : Set V) = {x})

end A056.Geometry.GFirstMixedSpec
