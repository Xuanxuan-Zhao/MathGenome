import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GMixedCoefficients
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C04_04

universe u
namespace A056.Geometry.GMixedFacesSpec

def mixedVolume_faces : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {m : ℕ}, Module.finrank ℝ V = m + 1 → 1 ≤ m →
    ∀ P : Fin m → ConvexBody V, (∀ i, IsPolytope (P i : Set V)) →
    (interior ((∑ i, P i : ConvexBody V) : Set V)).Nonempty →
    ∃ F : (w : facetNormals (∑ i, P i)) → Fin m → ConvexBody (ℝ ∙ (w : V))ᗮ,
      (∀ (w : facetNormals (∑ i, P i)) i, (F w i : Set (ℝ ∙ (w : V))ᗮ) = translatedFace (P i) w w.property.1) ∧
      (∀ (w : facetNormals (∑ i, P i)) i, IsPolytope (F w i : Set (ℝ ∙ (w : V))ᗮ)) ∧
      ∀ L : ConvexBody V, IsPolytope (L : Set V) →
        ((m + 1 : ℕ) : ℝ) * mixedVolume (Fin.cons L P) =
          ∑ᶠ w : facetNormals (∑ i, P i), bodySupport L w * mixedVolume (F w)

end A056.Geometry.GMixedFacesSpec
