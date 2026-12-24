import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.SimpleIndex
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch08.ResidueCycle
import Mathlib.Analysis.Meromorphic.Order

noncomputable section

open Set Metric D12Complex

namespace YeChenII.RtPeriodJordanSpec

/-- A coefficient of a meromorphic differential in the planar coordinate.
The closed region is the disk when the inner radius is zero. -/
structure PeriodData where
  center : ℂ
  innerRadius : ℝ
  outerRadius : ℝ
  inner_nonneg : 0 ≤ innerRadius
  radii_lt : innerRadius < outerRadius
  neighborhood : Set ℂ
  isOpen_neighborhood : IsOpen neighborhood
  region_subset : closedBall center outerRadius \ ball center innerRadius ⊆ neighborhood
  poles : Finset ℂ
  poles_interior : ∀ a ∈ poles, a ∈ ball center outerRadius ∧
    (innerRadius = 0 ∨ innerRadius < dist a center)
  coefficient : ℂ → ℂ
  holomorphic_off_poles : HolomorphicOn (neighborhood \ (poles : Set ℂ)) coefficient
  simple_pole : ∀ a ∈ poles,
    MeromorphicAt coefficient a ∧ meromorphicOrderAt coefficient a = (-1 : ℤ)
  residue_nonneg : ∀ a ∈ poles,
    0 ≤ (D12Complex.Residue.residue coefficient a).re

def PeriodData.region (d : PeriodData) : Set ℂ :=
  closedBall d.center d.outerRadius \ ball d.center d.innerRadius

/-- The outer circle is positively oriented. -/
def PeriodData.outerPeriod (d : PeriodData) : ℝ :=
  ((Specs.D12Complex.Ch04.DiskCauchyFormula.circlePath_value d.center d.outerRadius).integral
    d.coefficient).im

/-- The inner circle is negatively oriented and is absent in the disk case. -/
def PeriodData.innerPeriod (d : PeriodData) : ℝ :=
  if d.innerRadius = 0 then 0 else
    -((Specs.D12Complex.Ch04.DiskCauchyFormula.circlePath_value d.center d.innerRadius).integral
      d.coefficient).im

def boundaryResidueSum_type : Prop :=
  ∀ d : PeriodData,
    2 * Real.pi * ∑ a ∈ d.poles, (D12Complex.Residue.residue d.coefficient a).re =
      d.outerPeriod + d.innerPeriod

def jordanPeriodBound_type : Prop :=
  ∀ (d : PeriodData) (p : PiecewiseC1Path) (hp : p.IsClosed),
    SimpleIndexSpec.IsJordanLoop (WindingSpec.contourLoop p hp) →
    p.trace ⊆ d.region →
    Disjoint p.trace (d.poles : Set ℂ) →
    |(p.integral d.coefficient).im| ≤ |d.outerPeriod| + |d.innerPeriod|

end YeChenII.RtPeriodJordanSpec
