import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.MellinTransform

open MeasureTheory Set
open scoped ContDiff

namespace LocalUniformity.GinvSpec

noncomputable section

/-- The positive-sign Fourier transform with angular frequency. -/
def angularFourier (b : ℝ → ℂ) (w : ℝ) : ℂ :=
  ∫ t : ℝ, b t * Complex.exp ((t : ℂ) * (w : ℂ) * Complex.I)

def angularFourierType := (ℝ → ℂ) → ℝ → ℂ

/-- A smooth compactly supported function on the positive axis, extended by zero. -/
def IsMellinTest (W : ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧ tsupport W ⊆ Ioi 0

def isMellinTestType := (ℝ → ℂ) → Prop

/-- The integral of W(x) x^(s-1) on the positive real axis. -/
def mellinTransform (W : ℝ → ℂ) (s : ℂ) : ℂ := mellin W s

def mellinTransformType := (ℝ → ℂ) → ℂ → ℂ

/-- The inverse integral on the part of the line Re s = c with |Im s| ≤ Y. -/
def truncatedMellin (W : ℝ → ℂ) (c Y v : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℝ) •
    ∫ t : ℝ in Icc (-Y) Y,
      (v : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) *
        mellinTransform W ((c : ℂ) + (t : ℂ) * Complex.I)

def truncatedMellinType := (ℝ → ℂ) → ℝ → ℝ → ℝ → ℂ

def gaussianTransformStatement : Prop :=
  ∀ ε v : ℝ, 0 < ε →
    (∫ w : ℝ, Complex.exp (- (ε : ℂ) * (w : ℂ) ^ 2 +
      (v : ℂ) * (w : ℂ) * Complex.I)) =
      (Real.sqrt (Real.pi / ε) : ℂ) *
        Complex.exp (-(v : ℂ) ^ 2 / (4 * (ε : ℂ)))

def plancherelStatement : Prop :=
  ∀ b : ℝ → ℂ, HasCompactSupport b → MemLp b 2 →
    MemLp (angularFourier b) 2 ∧
      (∫ w : ℝ, ‖angularFourier b w‖ ^ 2) =
        2 * Real.pi * ∫ t : ℝ, ‖b t‖ ^ 2

def schwartzInversionStatement : Prop :=
  ∀ (f : SchwartzMap ℝ ℂ) (x : ℝ),
    Integrable (angularFourier f) ∧
    f x = (1 / (2 * Real.pi) : ℝ) •
      ∫ w : ℝ, angularFourier f w * Complex.exp (-(x : ℂ) * (w : ℂ) * Complex.I)

def mellinConvergentStatement : Prop :=
  ∀ W : ℝ → ℂ, IsMellinTest W → ∀ s : ℂ, MellinConvergent W s

def mellinInversionStatement : Prop :=
  ∀ W : ℝ → ℂ, IsMellinTest W → ∀ c : ℝ,
    Complex.VerticalIntegrable (mellinTransform W) c ∧
    ∀ v : ℝ, 0 < v → mellinInv c (mellinTransform W) v = W v

def mellinRapidDecayStatement : Prop :=
  ∀ W : ℝ → ℂ, IsMellinTest W → ∀ a b : ℝ, ∀ N : ℕ,
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖mellinTransform W s‖ ≤ C / (1 + |s.im|) ^ N

def mellinTruncationStatement : Prop :=
  ∀ W : ℝ → ℂ, IsMellinTest W → ∀ c A : ℝ, 0 ≤ A →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y v : ℝ, 1 ≤ Y → 0 < v →
      ‖W v - truncatedMellin W c Y v‖ ≤ C * Y ^ (-A) * v ^ (-c)

end

end LocalUniformity.GinvSpec
