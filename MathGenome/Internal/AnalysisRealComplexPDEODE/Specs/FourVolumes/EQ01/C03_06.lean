import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.HeatMax

open Set MeasureTheory
noncomputable section
namespace FourVolumes.EQ01.C03_06.Spec

abbrev Field := ℝ → ℝ → ℝ

/-- Classical derivatives needed to state the equation, with no
continuity assumptions on the individual solutions' derivatives. -/
def Solves (a b T κ : ℝ) (f u : Field) : Prop :=
  ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo a b,
    DifferentiableAt ℝ (fun s => u s x) t ∧
    DifferentiableAt ℝ (u t) x ∧
    DifferentiableAt ℝ (deriv (u t)) x ∧
    deriv (fun s => u s x) t - κ * deriv (deriv (u t)) x = f t x

def supNorm (a b : ℝ) (g : ℝ → ℝ) := ⨆ x : Icc a b, |g x|
def l2Norm (a b : ℝ) (g : ℝ → ℝ) :=
  Real.sqrt (∫ x in Ioo a b, g x ^ 2)

/-- Only the spatial first and second derivative extensions are needed.
The equation then gives an extension of the time derivative as well. -/
def Extends (a b T : ℝ) (w : Field) : Prop :=
  ∀ c d : ℝ, 0 < c → c < d → d < T →
    ∃ p q : Field,
      ContinuousOn (Function.uncurry p) (Icc c d ×ˢ Icc a b) ∧
      ContinuousOn (Function.uncurry q) (Icc c d ×ˢ Icc a b) ∧
      ∀ t ∈ Icc c d, ∀ x ∈ Ioo a b,
        p t x = deriv (w t) x ∧ q t x = deriv (deriv (w t)) x

def contractions : Prop :=
  ∀ (a b T κ : ℝ) (f u v : Field), a < b → 0 < κ →
    Solves a b T κ f u → Solves a b T κ f v →
    (∀ t ∈ Icc 0 T, u t a = v t a ∧ u t b = v t b) →
    let w := u - v
    ContinuousOn (Function.uncurry w) (Icc 0 T ×ˢ Icc a b) →
    (∀ t ∈ Icc 0 T, supNorm a b (w t) ≤ supNorm a b (w 0)) ∧
    (Extends a b T w → ∀ t ∈ Icc 0 T, l2Norm a b (w t) ≤ l2Norm a b (w 0))

end FourVolumes.EQ01.C03_06.Spec
