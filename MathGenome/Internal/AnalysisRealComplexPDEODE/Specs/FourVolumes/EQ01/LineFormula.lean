import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Defs

noncomputable section
open Set
namespace FourVolumes.EQ01.LineFormula

abbrev Field := ℝ → ℝ → ℝ
def StripContinuous (T : ℝ) (f : Field) : Prop :=
  ContinuousOn (Function.uncurry f) {p | p.2 ∈ Icc 0 T}

def W (c : ℝ) (f : Field) (x t : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..t, ∫ y in x-c*(t-s)..x+c*(t-s), f y s) / (2*c)

def formula (c : ℝ) (φ ψ : ℝ → ℝ) (f : Field) (x t : ℝ) : ℝ :=
  (φ (x+c*t) + φ (x-c*t))/2 +
  (∫ y in x-c*t..x+c*t, ψ y)/(2*c) + W c f x t

/-- Interior first derivatives tested along straight lines. -/
def Jet (T : ℝ) (u ux ut : Field) : Prop :=
  ∀ x t : ℝ, t ∈ Ioo 0 T → ∀ v : ℝ,
    HasDerivAt (fun s => u (x + v*(s-t)) s) (ut x t + v*ux x t) t

/-- Only the consequences of classical regularity used for uniqueness.
The two first derivatives have continuous traces and a common mixed derivative. -/
structure Solution (c T : ℝ) (φ ψ : ℝ → ℝ) (f u ux ut : Field) : Prop where
  cont : StripContinuous T u
  contX : StripContinuous T ux
  contT : StripContinuous T ut
  first : Jet T u ux ut
  second : ∃ xx xt tt : Field, Jet T ux xx xt ∧ Jet T ut xt tt ∧
    ∀ x t, t ∈ Ioo 0 T → tt x t - c^2 * xx x t = f x t
  init : ∀ x, u x 0 = φ x
  initX : ∀ x, ux x 0 = deriv φ x
  initT : ∀ x, ut x 0 = ψ x

namespace Spec
def representation : Prop :=
  ∀ {c T : ℝ} {φ ψ : ℝ → ℝ} {f u ux ut : Field}, 0 < c →
    ContDiff ℝ 2 φ → Continuous ψ → StripContinuous T f →
    Solution c T φ ψ f u ux ut → ∀ x t, t ∈ Icc 0 T →
    u x t = formula c φ ψ f x t

def derivatives : Prop :=
  ∀ {c T : ℝ} {f : Field}, 0 < c → StripContinuous T f →
    ∀ x t, t ∈ Icc 0 T →
    HasDerivAt (fun z => W c f z t)
      ((∫ s in (0 : ℝ)..t, f (x+c*(t-s)) s - f (x-c*(t-s)) s)/(2*c)) x ∧
    HasDerivWithinAt (W c f x)
      ((∫ s in (0 : ℝ)..t, f (x+c*(t-s)) s + f (x-c*(t-s)) s)/2) (Icc 0 T) t

def estimate : Prop :=
  ∀ {c T A B D : ℝ} {φ ψ φ' ψ' : ℝ → ℝ} {f g : Field}, 0 < c →
    Continuous ψ → Continuous ψ' → StripContinuous T f → StripContinuous T g →
    (∀ x, |φ x - φ' x| ≤ A) → (∀ x, |ψ x - ψ' x| ≤ B) →
    (∀ y s, s ∈ Icc 0 T → |f y s - g y s| ≤ D) →
    ∀ x t, t ∈ Icc 0 T →
    |formula c φ ψ f x t - formula c φ' ψ' g x t| ≤ A + T*B + T^2/2*D
end Spec
end FourVolumes.EQ01.LineFormula
