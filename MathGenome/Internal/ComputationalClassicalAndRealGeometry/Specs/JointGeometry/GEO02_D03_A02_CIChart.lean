import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_Interpolation
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.PowerSeries.Basic

namespace Specs.JointGeometry.GEO02.CIChart

open _root_.Specs.JointGeometry.Residual
open _root_.Specs.JointGeometry.GEO02.Interpolation
open scoped BigOperators

universe v

/-- A linear chart parameter for a one-dimensional homogeneous complete intersection
over an infinite field. -/
def existsLinearParameterType : Prop :=
  ∀ {K : Type v} [Field K] [Infinite K] {n d : ℕ} (G : List (S K n)),
    0 < d → G.length = n → (∀ g ∈ G, g.IsHomogeneous d) →
    RingTheory.Sequence.IsRegular (S K n) G →
    ringKrullDim (S K n ⧸ Ideal.ofList G) = (1 : WithBot ℕ∞) →
    ∃ u : S K n, u.IsHomogeneous 1 ∧
      Function.Injective ((quotientMap (Ideal.ofList G) u) * ·)

/-- Hilbert series of the linear section, dimension of the finite chart, and
interpolation in the complete-intersection degree bound. -/
def completeIntersectionChartType : Prop :=
  ∀ {K : Type v} [Field K] {n d : ℕ} (G : List (S K n)) (u : S K n),
    0 < d → G.length = n → (∀ g ∈ G, g.IsHomogeneous d) →
    RingTheory.Sequence.IsRegular (S K n) G →
    u.IsHomogeneous 1 → Function.Injective ((quotientMap (Ideal.ofList G) u) * ·) →
    let H := Ideal.ofList G
    let H' := Ideal.ofList (G ++ [u])
    (PowerSeries.mk fun j => (hilbertFunction (quotientMap H') j : ℤ)) =
        (((∑ i ∈ Finset.range d, Polynomial.X ^ i : Polynomial ℤ) ^ n : Polynomial ℤ) :
          PowerSeries ℤ) ∧
      Module.Finite K (chart H u) ∧ Module.finrank K (chart H u) = d ^ n ∧
      ∀ j ≥ n * (d - 1), layer H u j = (chart H u).toSubmodule

end Specs.JointGeometry.GEO02.CIChart
