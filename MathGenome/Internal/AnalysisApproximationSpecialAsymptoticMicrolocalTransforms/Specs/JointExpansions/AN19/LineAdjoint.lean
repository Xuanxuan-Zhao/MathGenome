import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.PolarVolume
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory Set JointExpansions.AN16
open scoped ENNReal ContDiff ComplexConjugate
namespace JointExpansions.AN19.LineAdjoint
variable {n : ℕ}

/-- Ambient angular extension, only used off zero. Every smooth sphere
weight has such an extension by radial projection. -/
structure Weight (n : ℕ) where
  W : E n × E n → ℂ
  smooth : ContDiffOn ℝ ∞ W {p | p.2 ≠ 0}
  compact : HasCompactSupport (fun p : E n × Direction n => W (p.1, p.2.val))

def Weight.eval (w : Weight n) (x : E n) (v : Direction n) := w.W (x,v.val)

def project (v : Direction n) (x : E n) := x - dot x v.val • v.val

def transform (w : Weight n) (f : E n → ℂ) (p : Direction n × E n) :=
  ∫ t : ℝ, w.eval (p.2 + t • p.1.val) p.1 * f (p.2 + t • p.1.val)

def back (w : Weight n) (g : Direction n × E n → ℂ) (x : E n) :=
  ∫ v, conj (w.eval x v) * g (v, project v x) ∂surfaceMeasure n

def amplitude (w : Weight n) (x : E n) (v : Direction n) (t : ℝ) :=
  conj (w.eval x v) * w.eval (x + t • v.val) v

def normal (w : Weight n) (f : E n → ℂ) (x : E n) :=
  ∫ v, ∫ t : ℝ, amplitude w x v t * f (x + t • v.val) ∂volume ∂surfaceMeasure n

def kernel (w : Weight n) (a : ℝ → ℂ) (p : E n × E n) :=
  let x := p.1
  let z := p.2
  let u := ‖z‖⁻¹ • z
  ((‖z‖ : ℂ) ^ (n-1))⁻¹ *
    (a ‖z‖ * conj (w.W (x,u)) * w.W (x+z,u) +
     a (-‖z‖) * conj (w.W (x,-u)) * w.W (x+z,-u))

def Expected.hilbert : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∃ μ : Measure (Direction n × E n), SigmaFinite μ ∧
    (∀ g : Direction n × E n → ℝ≥0∞, Measurable g →
      (∫⁻ p, g p ∂μ) = lineLIntegral (fun v y => g (v,y.val))) ∧
    ∀ w : Weight n, ∃ T : Lp ℂ 2 (volume : Measure (E n)) →L[ℂ] Lp ℂ 2 μ,
      (∀ f, ⇑(T f) =ᵐ[μ] transform w f) ∧
      (∀ R B : ℝ, 0 < R → 0 ≤ B →
        (∀ x v, w.eval x v ≠ 0 → ‖x‖ ≤ R) → (∀ x v, ‖w.eval x v‖ ≤ B) →
        ∀ f, ‖T f‖ ^ 2 ≤ 2 * R * B ^ 2 * (surfaceMeasure n).real univ * ‖f‖ ^ 2) ∧
      (∀ g, ⇑(T.adjoint g) =ᵐ[volume] back w g) ∧
      (∀ f, ⇑(T.adjoint (T f)) =ᵐ[volume] normal w f)

def Expected.support : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ w : Weight n, ∃ K : Set (E n), IsCompact K ∧
    ∀ x v t, amplitude w x v t ≠ 0 → x ∈ K ∧ x + t • v.val ∈ K

def Expected.smooth : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ (w : Weight n) (a : ℝ → ℂ), ContDiff ℝ ∞ a →
    (∀ᶠ t in nhds (0 : ℝ), a t = 0) → ContDiff ℝ ∞ (kernel w a)

def Expected.substitution : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ (w : Weight n) (a : ℝ → ℂ), ContDiff ℝ ∞ a →
    (∀ᶠ t in nhds (0 : ℝ), a t = 0) →
    ∀ f : E n → ℂ, Continuous f → ∀ x : E n,
    (∫ v, ∫ t : ℝ, a t * amplitude w x v t * f (x + t • v.val) ∂volume ∂surfaceMeasure n) =
      ∫ z, kernel w a (x,z) * f (x+z)
end JointExpansions.AN19.LineAdjoint
