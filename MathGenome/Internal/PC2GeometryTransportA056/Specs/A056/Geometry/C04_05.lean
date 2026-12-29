import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GMixedFaces

universe u v
namespace A056.Geometry.C04_05Spec

def mixedVolume_nonneg : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {n : ℕ}, Module.finrank ℝ V = n →
    ∀ K : Fin n → ConvexBody V, 0 ≤ mixedVolume K

def mixedVolume_mono : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {n : ℕ}, Module.finrank ℝ V = n →
    ∀ K L : Fin n → ConvexBody V, K ≤ L → mixedVolume K ≤ mixedVolume L

open GPolarizationSpec GMixedCoefficientsSpec GMixedFacesSpec in
def minkowski : Prop :=
  mixedVolume_symmetric.{u} ∧ mixedVolume_expansion.{u} ∧ mixedVolume_unique.{u} ∧
  continuous_mixedVolume.{u} ∧ mixedVolume_rigidMotion.{u,v} ∧ mixedVolume_translate.{u} ∧
  mixedVolume_add.{u} ∧ mixedVolume_smul.{u} ∧ mixedVolume_nonneg.{u} ∧
  mixedVolume_mono.{u} ∧ mixedVolume_diagonal.{u} ∧ mixedVolume_zero.{u} ∧ mixedVolume_faces.{u}

end A056.Geometry.C04_05Spec
