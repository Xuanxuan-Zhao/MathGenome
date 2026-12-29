import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Spatial
import Mathlib.Analysis.Calculus.ContDiff.Convolution

noncomputable section
open MeasureTheory
open scoped ContDiff ENNReal
namespace FourVolumes.EQ01.CommutatorBound
open Spatial.Spec (Space)

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def dilate (ε : ℝ) (ρ : Space n → ℝ) (z : Space n) :=
  (ε ^ n)⁻¹ * ρ (ε⁻¹ • z)

def smooth (k : Space n → ℝ) (u : Space n → E) (x : Space n) :=
  ∫ y, k (x - y) • u y

def dir (v : Space n) (f : Space n → E) (x : Space n) :=
  fderiv ℝ f x v

def act (A : Space n → E →L[ℝ] E) (u : Space n → E) (x : Space n) :=
  A x (u x)

/-- J(A ∂ᵥu) via the distributional product rule, minus A ∂ᵥ(Ju). -/
def first (k : Space n → ℝ) (v : Space n) (A : Space n → E →L[ℝ] E)
    (u : Space n → E) :=
  (dir v (smooth k (act A u)) - smooth k (act (dir v A) u)) -
    act A (dir v (smooth k u))

def lower (k : Space n → ℝ) (C : Space n → E →L[ℝ] E) (u : Space n → E) :=
  smooth k (act C u) - act C (smooth k u)

def kernel (ρ : Space n → ℝ) : Prop :=
  ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ (∀ x, 0 ≤ ρ x) ∧ (∫ x, ρ x) = 1

def moment (v : Space n) (ρ : Space n → ℝ) (z : Space n) :=
  ‖z‖ * |dir v ρ z|

def supNorm {F : Type} [Norm F] (f : Space n → F) := ⨆ x, ‖f x‖

def estimate (u w : Space n → E) (B : ℝ≥0∞) : Prop :=
  MemLp w 2 volume ∧ eLpNorm w 2 volume ≤ B * eLpNorm u 2 volume

namespace Spec
def firstBound : Prop :=
  ∀ {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ρ : Space n → ℝ}, kernel ρ → ∀ (v : Space n) {A : Space n → E →L[ℝ] E},
    ContDiff ℝ 1 A → HasCompactSupport A →
    ∀ {ε : ℝ}, 0 < ε → ∀ {u : Space n → E}, MemLp u 2 volume →
    let k := dilate ε ρ
    (∀ x, first k v A u x =
      (∫ y, dir v k (x - y) • ((A y - A x) (u y))) - smooth k (act (dir v A) u) x) ∧
    eLpNorm (moment v k) 1 volume = eLpNorm (moment v ρ) 1 volume ∧
    let B := ENNReal.ofReal (supNorm (fderiv ℝ A)) * eLpNorm (moment v ρ) 1 volume +
      ENNReal.ofReal (supNorm (dir v A))
    B < ⊤ ∧ estimate u (first k v A u) B

def lowerBound : Prop :=
  ∀ {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ρ : Space n → ℝ}, kernel ρ → ∀ {C : Space n → E →L[ℝ] E},
    Continuous C → HasCompactSupport C →
    ∀ {ε : ℝ}, 0 < ε → ∀ {u : Space n → E}, MemLp u 2 volume →
    estimate u (lower (dilate ε ρ) C u) (2 * ENNReal.ofReal (supNorm C))
end Spec
end FourVolumes.EQ01.CommutatorBound
