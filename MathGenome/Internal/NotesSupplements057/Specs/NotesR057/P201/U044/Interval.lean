import MathGenome.Internal.LinearPDE.P201Specs.Potential.GreenRepresentation
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! R057-P2-01-044, the component interval in dimension one. -/
open Set MeasureTheory P201Specs.GreenConstruction
noncomputable section
namespace NotesR057.P201.U044

def outward (a b x y : ℝ) : ℝ :=
  (if y = a then -1 else 1) * derivWithin (intervalKernel a b x) (Icc a b) y

def IntervalStatement : Prop :=
  ∀ (a b x : ℝ), a < x → x < b → ∀ u v w : ℝ → ℂ,
    ContinuousOn u (Icc a b) → ContinuousOn v (Icc a b) → ContinuousOn w (Icc a b) →
    (∀ y ∈ Ioo a b, HasDerivAt u (v y) y) →
    (∀ y ∈ Ioo a b, HasDerivAt v (w y) y) →
    let F := fun y => (intervalKernel a b x y : ℂ) * (-w y)
    let B := fun y => u y * (outward a b x y : ℂ)
    ContDiffOn ℝ 2 u (Icc a b) ∧
    EqOn (derivWithin u (Icc a b)) v (Icc a b) ∧
    EqOn (derivWithin v (Icc a b)) w (Icc a b) ∧
    outward a b x a = -(b-x)/(b-a) ∧ outward a b x b = -(x-a)/(b-a) ∧
    IntegrableOn F (Ioo a b) volume ∧
    IntegrableOn B ({a,b} : Set ℝ) Measure.count ∧
    u x = (∫ y in Ioo a b, F y) - (∫ y in ({a,b} : Set ℝ), B y ∂Measure.count) ∧
    u x = (∫ y in Ioo a b, F y) +
      (((b-x : ℝ) : ℂ) * u a + ((x-a : ℝ) : ℂ) * u b) / ((b-a : ℝ) : ℂ)

end NotesR057.P201.U044
