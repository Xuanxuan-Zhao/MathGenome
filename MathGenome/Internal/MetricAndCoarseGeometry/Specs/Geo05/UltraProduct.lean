import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.ProductMetric
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.UltraFilter
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Ultralimit

/-! The finite-product clause of D02.03. -/

namespace Specs.Geo05.UltraProduct

open _root_.Geo05 (FreeUltrafilter)
open _root_.Geo05.UltraDataSpec (AdmissibleSequence)
open _root_.Geo05.UltralimitSpec
open Specs.Geo05.ProductMetric (finiteProductValue finitePointValue)

universe u v

/-- A sequence in the product is uniformly bounded from the product origin
exactly when each coordinate sequence is uniformly bounded from its origin. -/
def admissibleIffType : Prop :=
  ∀ {J : Type u} [Fintype J] {X : ℕ → J → Type v} [∀ i j, MetricSpace (X i j)]
    (o : ∀ i j, X i j) (x : ∀ i, finiteProductValue (X i)),
    (∃ B : ℝ, ∀ i, dist (x i) (finitePointValue (o i)) ≤ B) ↔
      (∀ j, ∃ B : ℝ, ∀ i, dist (x i j) (o i j) ≤ B)

/-- The isometric equivalence takes the class of a sequence of tuples to
the tuple of its coordinate classes and preserves the chosen origins.
The family of metrics is arbitrary, including metrics rescaled at common scales. -/
def pointedIsometryType : Prop :=
  ∀ {J : Type u} [Fintype J] {X : ℕ → J → Type v} [∀ i j, MetricSpace (X i j)]
    (o : ∀ i j, X i j) (ω : Ultrafilter ℕ), FreeUltrafilter ω →
    let Y := fun i => finiteProductValue (X i)
    let p : ∀ i, Y i := fun i => finitePointValue (o i)
    let U := fun j => ultralimitValue ω (fun i => X i j) (fun i => o i j)
    letI : MetricSpace (ultralimitValue ω Y p) := ultralimitMetricValue ω Y p
    letI : ∀ j, MetricSpace (U j) :=
      fun j => ultralimitMetricValue ω (fun i => X i j) (fun i => o i j)
    ∃ e : ultralimitValue ω Y p ≃ᵢ finiteProductValue U,
      e (ultralimitOriginValue ω p) =
        finitePointValue (fun j => ultralimitOriginValue ω (fun i => o i j)) ∧
      ∀ x : AdmissibleSequence Y p,
        ∃ a : ∀ j, AdmissibleSequence (fun i => X i j) (fun i => o i j),
          (∀ j i, (a j).val i = x.val i j) ∧
          e (ultralimitMkValue ω x) = finitePointValue (fun j => ultralimitMkValue ω (a j))

end Specs.Geo05.UltraProduct
