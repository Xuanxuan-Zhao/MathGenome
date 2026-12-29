import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D01_01
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Set
noncomputable section
namespace FourVolumes.EQ02.CriticalPowers

def field (q t x : ℝ) : ℝ := q / t * min (max x 0) (t ^ q)

def autonomous (a C : ℝ) (_t x : ℝ) : ℝ := C * (max x 0) ^ a

def Types.powers : Prop :=
  ∀ q : ℝ, 1 < q →
    (∀ x, field q 0 x = 0) ∧
    ContinuousOn (Function.uncurry (field q)) (Ici 0 ×ˢ univ) ∧
    (∀ t : ℝ, 0 < t → ∀ x y, |field q t x - field q t y| ≤ q * |x-y| / t) ∧
    (∀ c ∈ Icc (0 : ℝ) 1, ClassicalIVP (Ici 0 ×ˢ univ) (field q) (Ici 0)
      (fun t => c * t ^ q) 0 0) ∧
    ∃ x y, ClassicalIVP (Ici 0 ×ˢ univ) (field q) (Ici 0) x 0 0 ∧
      ClassicalIVP (Ici 0 ×ˢ univ) (field q) (Ici 0) y 0 0 ∧
      ∀ t : ℝ, 0 < t → x t ≠ y t

def Types.critical : Prop :=
  ∀ a : ℝ, 0 < a → a < 1 →
    let p := 1 / (1 - a)
    1 < p ∧ ∀ t : ℝ, 0 < t → ∀ x y, |field p t x - field p t y| ≤ p * |x-y| ^ a

def Types.waiting : Prop :=
  ∀ a C : ℝ, 0 < a → a < 1 → 0 < C →
    Continuous (Function.uncurry (autonomous a C)) ∧
    (∀ t x y, |autonomous a C t x - autonomous a C t y| ≤ C * |x-y| ^ a) ∧
    ∀ T : ℝ, 0 ≤ T → ∃ e : ℝ, T < e ∧
      ClassicalIVP univ (autonomous a C) (Iic e) (fun _ => 0) 0 0 ∧
      ∃ y, ClassicalIVP univ (autonomous a C) (Iic e) y 0 0 ∧
        EqOn y (fun _ => 0) (Iic T) ∧ ∀ t ∈ Ioc T e, 0 < y t

end FourVolumes.EQ02.CriticalPowers
