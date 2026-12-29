import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
open MeasureTheory Set
namespace Specs.A056.Transport.Distortion

def sType := ℝ → ℝ → ℝ
def s (κ r : ℝ) : ℝ :=
  if 0 < κ then Real.sin (Real.sqrt κ * r) / Real.sqrt κ
  else if κ = 0 then r
  else Real.sinh (Real.sqrt (-κ) * r) / Real.sqrt (-κ)

-- The formulas below are total extensions. Use this domain for σ,
-- and the same domain with κ = K/(N-1) and N > 1 for τ.
def admissibleType := ℝ → ℝ → ℝ → Prop
def admissible (κ t r : ℝ) : Prop :=
  t ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ r ∧ (0 < κ → r < Real.pi / Real.sqrt κ)

def sigmaType := ℝ → ℝ → ℝ → ℝ
def sigma (κ t r : ℝ) : ℝ := if r = 0 then t else s κ (t * r) / s κ r

def tauType := ℝ → ℝ → ℝ → ℝ → ℝ
def tau (K N t r : ℝ) : ℝ :=
  t ^ (1 / N) * sigma (K / (N - 1)) t r ^ (1 - 1 / N)

def weightType := ℝ → ℝ → ℝ → (ℝ → ℝ) → ℝ → ℝ
def weight (a b N : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  h x ^ (N - 1) / (∫ y in Icc a b, h y ^ (N - 1))

def modelMeasureType := ℝ → ℝ → ℝ → (ℝ → ℝ) → Measure ℝ
def modelMeasure (a b N : ℝ) (h : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Icc a b)).withDensity fun x => ENNReal.ofReal (weight a b N h x)

def tau_zero : Prop := ∀ (K N t : ℝ), 0 ≤ t → tau K N t 0 = t

def modelMeasure_probability : Prop :=
  ∀ (a b N : ℝ) (h : ℝ → ℝ), a < b → 1 < N → ContinuousOn h (Icc a b) →
    (∀ x ∈ Icc a b, 0 ≤ h x) → (∀ x ∈ Ioo a b, 0 < h x) →
    IsProbabilityMeasure (modelMeasure a b N h)

end Specs.A056.Transport.Distortion
