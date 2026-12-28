import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.RegularCount

noncomputable section
namespace Specs.FourVolumeAnalysis.AN17.Brouwer
open _root_.D04 Forms MeasureTheory
open scoped ContDiff

def degreeType := {n : ℕ} → (E n → E n) → Set (E n) → E n → ℤ

def degreeValue : degreeType := by
  classical
  exact fun {n} F U y =>
    if U.Nonempty then
      if n = 0 then 1
      else if h : ∃ k : ℤ, ∃ G w, choiceValue F U y G w ∧
          (k : ℝ) = choiceIntegralValue U G w then h.choose else 0
    else 0

def degree_conventions : Prop :=
  ∀ {n : ℕ}, conventionsValue (n := n) degreeValue

def degree_integral : Prop :=
  ∀ {n : ℕ} {F : E n → E n} {U : Set (E n)} {y : E n}
    {G : E n → E n} {w : fieldValue n n}, choiceValue F U y G w →
    (degreeValue F U y : ℝ) = choiceIntegralValue U G w ∧
    choiceIntegralValue U G w = ∫ x in U, topValue w (G x) * (fderiv ℝ G x).det ∂volume

def degree_signed_count : Prop :=
  ∀ {n : ℕ} {F : E n → E n} {U : Set (E n)} {y : E n},
    admissibleValue F U y → 1 ≤ n → U.Nonempty →
    ∀ V, IsOpen V → closure U ⊆ V → ContDiffOn ℝ ∞ F V →
    (∀ x ∈ U, F x = y → Function.Bijective (fderiv ℝ F x)) →
    ∃ h : {x ∈ U | F x = y}.Finite,
      (degreeValue F U y : ℝ) = ∑ x ∈ h.toFinset, Real.sign (fderiv ℝ F x).det

end Specs.FourVolumeAnalysis.AN17.Brouwer
