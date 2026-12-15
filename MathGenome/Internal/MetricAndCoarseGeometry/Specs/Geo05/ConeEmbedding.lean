import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Cone
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Coarse

open Filter

namespace Geo05.ConeEmbeddingSpec

universe u v

/-- The coordinatewise image induces a pointed bilipschitz embedding at the
same scales and ultrafilter. Coarse surjectivity makes the induced map onto. -/
def embedding : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) (lam ε : ℝ) (o : ℕ → X) (r : ℕ → ℝ)
    (ω : Ultrafilter ℕ) (hω : FreeUltrafilter ω) (hr : ∀ i, 0 < r i)
    (hrInf : Tendsto r atTop atTop),
    Specs.Geo05.IsQuasiIsometricEmbeddingWith lam ε f →
    letI := ConeSpec.metricValue ω X o r hω hr hrInf
    letI := ConeSpec.metricValue ω Y (f ∘ o) r hω hr hrInf
    ∃ F : ConeSpec.coneValue ω X o r hω hr hrInf →
        ConeSpec.coneValue ω Y (f ∘ o) r hω hr hrInf,
      (∀ x : ConeSpec.sequenceValue X o r,
        ∃ y : ConeSpec.sequenceValue Y (f ∘ o) r,
          (∀ i, y.val i = f (x.val i)) ∧
          F (ConeSpec.mkValue ω hω hr hrInf x) = ConeSpec.mkValue ω hω hr hrInf y) ∧
      F (ConeSpec.originValue ω o hω hr hrInf) =
        ConeSpec.originValue ω (f ∘ o) hω hr hrInf ∧
      Function.Injective F ∧
      (∀ a b, dist a b / lam ≤ dist (F a) (F b) ∧ dist (F a) (F b) ≤ lam * dist a b) ∧
      (Specs.Geo05.IsCoarselySurjective f → Function.Surjective F)

end Geo05.ConeEmbeddingSpec
