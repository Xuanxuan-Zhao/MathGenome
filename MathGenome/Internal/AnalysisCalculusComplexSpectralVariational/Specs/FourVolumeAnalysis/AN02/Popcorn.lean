import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C04_01
import Mathlib.NumberTheory.Real.Irrational

noncomputable section
open Set Classical
namespace Specs.FourVolumeAnalysis.AN02.Popcorn
open Specs.D04.C06.DarbouxIntegral.Model

abbrev tType := ℝ → ℝ
def tValue : tType := fun x =>
  if h : ∃ q : ℚ, (q : ℝ) = x then 1 / (h.choose.den : ℝ) else 0

abbrev squareType := Box 2
def squareValue : squareType :=
  ⟨0, WithLp.toLp 2 (fun _ => 1), fun _ => zero_le_one⟩

abbrev fType := E 2 → ℝ
def fValue : fType := fun z =>
  tValue (z 0) * (if ∃ q : ℚ, (q : ℝ) = z 1 then 1 else 0)

def t_ratType : Prop := ∀ q : ℚ, tValue q = 1 / (q.den : ℝ)
def t_irrType : Prop := ∀ x : ℝ, Irrational x → tValue x = 0
def boundsType : Prop := ∀ x : ℝ, tValue x ∈ Icc (0 : ℝ) 1
def positiveType : Prop := ∀ x : ℝ, 0 < tValue x ↔ ∃ q : ℚ, (q : ℝ) = x
def finiteLevelType : Prop := ∀ ε : ℝ, 0 < ε →
  {x ∈ Icc (0 : ℝ) 1 | ε ≤ tValue x}.Finite
def continuousTType : Prop := ∀ x ∈ Icc (0 : ℝ) 1, Irrational x →
  ContinuousWithinAt tValue (Icc 0 1) x
def continuousFType : Prop := ∀ z ∈ carrier squareValue, Irrational (z 0) →
  ContinuousWithinAt fValue (carrier squareValue) z
def nullVerticalType : Prop := Integration.NullValue
  {z ∈ carrier squareValue | ∃ q : ℚ, (q : ℝ) = z 0}

end Specs.FourVolumeAnalysis.AN02.Popcorn
