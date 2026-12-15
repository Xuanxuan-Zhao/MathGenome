import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HSlim

/-! Quantitative comparisons between the fixed-basepoint and four-point inequalities in D01.01. -/

namespace Geo05.HBaseProductSpec

universe u

/-- A product inequality at one basepoint yields a four-point bound with error (4κ). -/
def fourPoint_of_productInequality : Prop :=
  ∀ {X : Type u} [MetricSpace X] (o : X) {κ : ℝ},
    HSlimSpec.ProductInequality o κ → HSlimSpec.FourPoint X (4 * κ)

/-- The four-point error from the source's finite-tree argument. -/
def fourPoint_sixteen_of_productInequality : Prop :=
  ∀ {X : Type u} [MetricSpace X] (o : X) {κ : ℝ},
    HSlimSpec.ProductInequality o κ → HSlimSpec.FourPoint X (16 * κ)

/-- A four-point inequality gives the product inequality at every basepoint. -/
def productInequality_of_fourPoint : Prop :=
  ∀ {X : Type u} [MetricSpace X] {C : ℝ},
    HSlimSpec.FourPoint X C → ∀ o : X, HSlimSpec.ProductInequality o (C / 2)

end Geo05.HBaseProductSpec
