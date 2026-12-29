import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Modulus
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D01_01
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Set MeasureTheory
noncomputable section
namespace FourVolumes.EQ02.Osgood.Types
universe u

def uniqueness : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T I J : Set ℝ} {U : Set (ℝ × E)} {f : ℝ → E → E}
    {ω : ℝ → ℝ} {x y : ℝ → E} {s : ℝ},
    OsgoodModulus ω → LocalOsgoodBound T U f ω →
    ACSolution U f I x → ACSolution U f J y →
    s ∈ I ∩ J → x s = y s → EqOn x y (I ∩ J)

def logarithmic : Prop :=
  ∃ ω : ℝ → ℝ, OsgoodModulus ω ∧
    ∀ r ∈ Icc (0 : ℝ) 1, ω r = r * Real.log (Real.exp 1 / r)

def power : Prop :=
  ∀ {α b : ℝ}, 0 < α → α < 1 → 0 < b →
    let q := fun r : ℝ => r ^ α
    IntegrableOn (fun r => (q r)⁻¹) (Ioc 0 b) ∧
    ∀ s : ℝ, Clock.Leaves b q s ∧ ∀ T : ℝ, s ≤ T →
      let e := T + ∫ u in (0 : ℝ)..b, (q u)⁻¹
      T < e ∧ ∃ y, ClassicalIVP (univ ×ˢ Icc 0 b) (fun _ => q) (Iic e) y s 0 ∧
        EqOn y (fun _ => 0) (Iic T) ∧ (∀ t ∈ Ioc T e, 0 < y t) ∧ y e = b

end FourVolumes.EQ02.Osgood.Types
