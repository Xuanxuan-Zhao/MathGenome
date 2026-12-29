import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolarization

noncomputable section
universe u v
namespace A056.Geometry.GMixedCoefficientsSpec

def mixedVolume_rigidMotion : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {n : ℕ}, Module.finrank ℝ V = n →
  ∀ {W : Type v} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W],
    ∀ (e : V ≃ₗᵢ[ℝ] W) (b : W) (K : Fin n → ConvexBody V) (L : Fin n → ConvexBody W),
    (∀ i, (L i : Set W) = (fun x => e x + b) '' (K i : Set V)) →
    mixedVolume L = mixedVolume K

def mixedVolume_translate : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {n : ℕ}, Module.finrank ℝ V = n →
  ∀ (K L : Fin n → ConvexBody V) (b : Fin n → V),
    (∀ i, (L i : Set V) = (fun x => x + b i) '' (K i : Set V)) →
    mixedVolume L = mixedVolume K

def mixedVolume_add : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {n : ℕ}, Module.finrank ℝ V = n →
  ∀ (K : Fin n → ConvexBody V) (i : Fin n) (A B : ConvexBody V),
    mixedVolume (Function.update K i (A + B)) =
      mixedVolume (Function.update K i A) + mixedVolume (Function.update K i B)

def mixedVolume_smul : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {n : ℕ}, Module.finrank ℝ V = n →
  ∀ (K : Fin n → ConvexBody V) (i : Fin n) (c : ℝ), 0 ≤ c →
    mixedVolume (Function.update K i (c • K i)) = c * mixedVolume K

end A056.Geometry.GMixedCoefficientsSpec
