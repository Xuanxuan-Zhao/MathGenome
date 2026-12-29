import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! Intrinsic weighted fractional norm of EQ01-D03-04. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal ContDiff
namespace FourVolumes.EQ01.Weighted

/-- No comparison between k and θ is needed to define the space. -/
structure Params where
  b : ℝ
  p : ℝ
  μ : ℝ
  k : ℝ
  hb : 0 < b
  hp : 1 < p
  hμ : 1 / p < μ
  hμ₁ : μ ≤ 1
  hk : 0 < k
  hk₁ : k < 1

namespace Spec
universe u

def aType := Params → ℝ

def a : aType :=
  fun q => q.p * (1 - q.μ)

def thetaType := Params → ℝ

def theta : thetaType :=
  fun q => (1 + a q) / q.p

def lpPowerType := Params → {E : Type u} → [NormedAddCommGroup E] → (ℝ → E) → ℝ≥0∞

def lpPower : lpPowerType :=
  fun q {_} [_] v =>
    ∫⁻ t in Ioo 0 q.b, (ENNReal.ofReal t) ^ (a q) * ‖v t‖ₑ ^ q.p

def semiPowerType := Params → {E : Type u} → [NormedAddCommGroup E] → (ℝ → E) → ℝ≥0∞

def semiPower : semiPowerType :=
  fun q {_} [_] v =>
    ∫⁻ t in Ioo 0 q.b, ∫⁻ s in Ioo 0 t,
      (ENNReal.ofReal s) ^ (a q) *
        (‖v t - v s‖ₑ ^ q.p / (ENNReal.ofReal (t - s)) ^ (1 + q.k * q.p))

def MemType := Params → {E : Type u} → [NormedAddCommGroup E] → (ℝ → E) → Prop

def Mem : MemType :=
  fun q {_} [_] v =>
    AEStronglyMeasurable v (volume.restrict (Ioo 0 q.b)) ∧
      lpPower q v < ⊤ ∧ semiPower q v < ⊤

/- Real values are used on Mem. Finiteness is tested before conversion. -/

def lpNormType := Params → {E : Type u} → [NormedAddCommGroup E] → (ℝ → E) → ℝ

def lpNorm : lpNormType :=
  fun q {_} [_] v => (lpPower q v ^ (1 / q.p)).toReal

def seminormType := Params → {E : Type u} → [NormedAddCommGroup E] → (ℝ → E) → ℝ

def seminorm : seminormType :=
  fun q {_} [_] v => (semiPower q v ^ (1 / q.p)).toReal

def weightedNormType := Params → {E : Type u} → [NormedAddCommGroup E] → (ℝ → E) → ℝ

def weightedNorm : weightedNormType :=
  fun q {_} [_] v => lpNorm q v + seminorm q v

def SameAEType := Params → {E : Type u} → (ℝ → E) → (ℝ → E) → Prop

def SameAE : SameAEType :=
  fun q {_} v w => v =ᵐ[volume.restrict (Ioo 0 q.b)] w

/-- Agreement at zero for a trace on finite representatives, including
representatives whose own assigned value at zero is arbitrary. -/
def AgreesOnSmoothType := (q : Params) → {E : Type u} → [NormedAddCommGroup E] →
    [NormedSpace ℝ E] → [CompleteSpace E] → ({v : ℝ → E // Mem q v} → E) → Prop

def AgreesOnSmooth : AgreesOnSmoothType :=
  fun q {E} [_] [_] [_] T =>
    ∀ (v : {v : ℝ → E // Mem q v}) (f : ℝ → E),
      ContDiffOn ℝ ∞ f (Icc 0 q.b) → SameAE q v.val f → T v = f 0

end Spec
end FourVolumes.EQ01.Weighted
