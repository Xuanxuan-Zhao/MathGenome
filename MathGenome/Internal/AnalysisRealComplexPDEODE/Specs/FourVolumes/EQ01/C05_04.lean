import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Forms
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Spatial
import MathGenome.Internal.LinearPDE.P201Specs.Elliptic.NonsymmetricResolvent
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
namespace FourVolumes.EQ01.C05_04.Spec
open P201Specs P201Specs.Nonsymmetric MeasureTheory FourVolumes.EQ01.Forms.Spec
open scoped ENNReal

def shift {n : ℕ} (Ω : Domain n) (q : Coefficients n ℂ) (l : ℝ) : ℝ :=
  let D := lpNorm (fun x => WithLp.toLp 2 (q.2.1 x)) ∞ (domainMeasure Ω) +
    lpNorm (fun x => WithLp.toLp 2 (q.2.2.1 x)) ∞ (domainMeasure Ω)
  lpNorm q.2.2.2 ∞ (domainMeasure Ω) + D ^ 2 / (2 * l)

def Garding : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (Ω : Domain n), Bornology.IsBounded (Ω : Set (Space n)) →
    ∀ (q : Coefficients n ℂ), Bounded Ω q → ∀ l : ℝ, 0 < l → Elliptic Ω q l →
    let ω := shift Ω q l
    0 ≤ ω ∧ ∃ (a s : Form ℂ (H10 ℂ Ω) (H10 ℂ Ω)) (α : ℝ), 0 < α ∧
      (∀ u v, a u v = form Ω q u v) ∧
      (∀ u v, s u v = a u v + (ω : ℂ) * inner ℂ (hZeroUnderlying Ω v) (hZeroUnderlying Ω u)) ∧
      (∀ u, α * ‖u‖ ^ 2 ≤ (a u u).re + ω * ‖hZeroUnderlying Ω u‖ ^ 2) ∧
      ∀ f : Antidual ℂ (H10 ℂ Ω), ∃ u, s u = f ∧ ‖u‖ ≤ α⁻¹ * ‖f‖ ∧
        ∀ v, s v = f → v = u

def Sine : Prop :=
  Real.sin 0 = 0 ∧ Real.sin Real.pi = 0 ∧
  (∃ x ∈ Set.Ioo 0 Real.pi, Real.sin x ≠ 0) ∧
  ∀ x : ℝ, HasDerivAt Real.sin (Real.cos x) x ∧
    HasDerivAt Real.cos (-Real.sin x) x ∧ -deriv (deriv Real.sin) x - Real.sin x = 0
end FourVolumes.EQ01.C05_04.Spec
