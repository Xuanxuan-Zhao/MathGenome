import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Curves
import Mathlib.Basic.Real.Sign
import Mathlib.Analysis.Real.Sqrt

open Set MeasureTheory
noncomputable section
namespace FourVolumes.EQ02.Clock

def Leaves (b : ℝ) (q : ℝ → ℝ) (s : ℝ) : Prop :=
  ∃ (I : Set ℝ) (y : ℝ → ℝ), ClassicalIVP (univ ×ˢ Icc 0 b) (fun _ => q) I y s 0 ∧
    ∃ t ∈ I, s < t ∧ 0 < y t

def Types.clock : Prop :=
  ∀ {b : ℝ} {q : ℝ → ℝ}, 0 < b → ContinuousOn q (Icc 0 b) → q 0 = 0 →
  (∀ u ∈ Ioc 0 b, 0 < q u) → ∀ s : ℝ,
  (Leaves b q s ↔ IntegrableOn (fun u => (q u)⁻¹) (Ioc 0 b)) ∧
  (IntegrableOn (fun u => (q u)⁻¹) (Ioc 0 b) → ∀ T : ℝ, s ≤ T →
    let e := T + ∫ u in (0 : ℝ)..b, (q u)⁻¹
    T < e ∧ ∃ y, ClassicalIVP (univ ×ˢ Icc 0 b) (fun _ => q) (Iic e) y s 0 ∧
      EqOn y (fun _ => 0) (Iic T) ∧ (∀ t ∈ Ioc T e, 0 < y t) ∧ y e = b)

def Types.caveat : Prop :=
  (∀ a b : ℝ, IntervalIntegrable (fun u : ℝ => |(Real.sign u * Real.sqrt |u|)⁻¹|) volume a b) ∧
  ∀ {I : Set ℝ} {y : ℝ → ℝ},
    ClassicalIVP univ (fun t u => -t * Real.sign u * Real.sqrt |u|) I y 0 0 →
    EqOn y (fun _ => 0) I

end FourVolumes.EQ02.Clock
