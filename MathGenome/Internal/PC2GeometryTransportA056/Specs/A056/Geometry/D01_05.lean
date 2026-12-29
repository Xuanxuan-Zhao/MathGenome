import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolarization

open MeasureTheory
namespace A056.Geometry

/-- The first j slots are K and the remaining slots are L. -/
noncomputable def mixedTerm {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (n : ℕ) (K L : ConvexBody V) (j : ℕ) : ℝ :=
  mixedVolume (fun i : Fin n => if i.val < j then K else L)

def D01_05Spec.logConcavity : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {n : ℕ},
    Module.finrank ℝ V = n → 2 ≤ n → ∀ K L : ConvexBody V,
    let a := mixedTerm n K L
    (∀ j : ℕ, 1 ≤ j → j < n → a (j-1) * a (j+1) ≤ a j ^ 2) ∧
    volume.real (K : Set V) * a (n-2) ≤ a (n-1) ^ 2 ∧
    ((interior (K : Set V)).Nonempty → (interior (L : Set V)).Nonempty →
      (∀ j ≤ n, 0 < a j) ∧ AntitoneOn (fun j => a j / a (j-1)) (Set.Icc 1 n))

end A056.Geometry
