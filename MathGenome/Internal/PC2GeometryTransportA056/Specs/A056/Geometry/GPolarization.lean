import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GVolumePolynomial

noncomputable section
open MeasureTheory MvPolynomial
universe u
namespace A056.Geometry

def mixedVolume {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {n : ℕ} (K : (Fin n → ConvexBody V)) : ℝ :=
  let p := Classical.epsilon (fun q : MvPolynomial (Fin n) ℝ =>
    q.IsHomogeneous (Module.finrank ℝ V) ∧
    ∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i) →
      volume.real ((∑ i, t i • K i : ConvexBody V) : Set V) = eval t q)
  p.coeff (∑ i : Fin n, Finsupp.single i 1) / n.factorial

namespace GPolarizationSpec

def mixedVolumeType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {n : ℕ}, (Fin n → ConvexBody V) → ℝ
def mixedVolumeValue {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {n : ℕ} (K : (Fin n → ConvexBody V)) : ℝ :=
  let p := Classical.epsilon (fun q : MvPolynomial (Fin n) ℝ =>
    q.IsHomogeneous (Module.finrank ℝ V) ∧
    ∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i) →
      volume.real ((∑ i, t i • K i : ConvexBody V) : Set V) = eval t q)
  p.coeff (∑ i : Fin n, Finsupp.single i 1) / n.factorial

def mixedVolume_symmetric : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {n : ℕ}, Module.finrank ℝ V = n →
  ∀ (K : (Fin n → ConvexBody V)) (e : Equiv.Perm (Fin n)), mixedVolume (K ∘ e) = mixedVolume K

def mixedVolume_expansion : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {n : ℕ}, Module.finrank ℝ V = n →
  ∀ {m : ℕ} (K : Fin m → ConvexBody V) (t : Fin m → ℝ), (∀ i, 0 ≤ t i) →
    volume.real ((∑ i, t i • K i : ConvexBody V) : Set V) =
      ∑ f : Fin n → Fin m, (∏ j, t (f j)) * mixedVolume (K ∘ f)

def mixedVolume_unique : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {n : ℕ}, Module.finrank ℝ V = n →
  ∀ W : (Fin n → ConvexBody V) → ℝ,
    (∀ (K : (Fin n → ConvexBody V)) (e : Equiv.Perm (Fin n)), W (K ∘ e) = W K) →
    (∀ m : ℕ, ∀ (K : Fin m → ConvexBody V) (t : Fin m → ℝ), (∀ i, 0 ≤ t i) →
      volume.real ((∑ i, t i • K i : ConvexBody V) : Set V) =
        ∑ f : Fin n → Fin m, (∏ j, t (f j)) * W (K ∘ f)) →
    W = mixedVolume

def mixedVolume_diagonal : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {n : ℕ}, Module.finrank ℝ V = n →
  ∀ K : ConvexBody V, mixedVolume (fun _ : Fin n => K) = volume.real (K : Set V)

def continuous_mixedVolume : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {n : ℕ}, Module.finrank ℝ V = n →
  Continuous (mixedVolume : (Fin n → ConvexBody V) → ℝ)

def mixedVolume_zero : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V], Module.finrank ℝ V = 0 →
  ∀ K : Fin 0 → ConvexBody V, mixedVolume K = 1

end GPolarizationSpec
end A056.Geometry
