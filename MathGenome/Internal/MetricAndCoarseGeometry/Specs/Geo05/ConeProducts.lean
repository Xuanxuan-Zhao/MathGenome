import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Cone
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.ProductMetric

open Filter

namespace Specs.Geo05.ConeProducts

open _root_.Geo05 (FreeUltrafilter)
open _root_.Geo05.ConeSpec
open Specs.Geo05.ProductMetric (finiteProductValue finitePointValue)

universe u v

/-- The cone of a finite square-sum product is pointed isometric to the
square-sum product of the factor cones at the same scales. On representatives
the isometry takes the class of a tuple sequence to its coordinate classes. -/
def pointedIsometryType : Prop :=
  ∀ {J : Type u} [Fintype J] {X : J → Type v} [∀ j, MetricSpace (X j)]
    (o : ℕ → ∀ j, X j) (ω : Ultrafilter ℕ) (hω : FreeUltrafilter ω)
    (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (hrInf : Tendsto r atTop atTop),
    let p := fun i => finitePointValue (o i)
    let C := fun j => coneValue ω (X j) (fun i => o i j) r hω hr hrInf
    letI := metricValue ω (finiteProductValue X) p r hω hr hrInf
    letI : ∀ j, MetricSpace (C j) :=
      fun j => metricValue ω (X j) (fun i => o i j) r hω hr hrInf
    ∃ e : coneValue ω (finiteProductValue X) p r hω hr hrInf ≃ᵢ finiteProductValue C,
      e (originValue ω p hω hr hrInf) =
        finitePointValue (fun j => originValue ω (fun i => o i j) hω hr hrInf) ∧
      ∀ x : sequenceValue (finiteProductValue X) p r,
        ∃ a : ∀ j, sequenceValue (X j) (fun i => o i j) r,
          (∀ j i, (a j).val i = x.val i j) ∧
          e (mkValue ω hω hr hrInf x) = finitePointValue (fun j => mkValue ω hω hr hrInf (a j))

end Specs.Geo05.ConeProducts
