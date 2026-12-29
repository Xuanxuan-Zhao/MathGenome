import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.PNat.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open scoped ENNReal NNReal
open MeasureTheory
noncomputable section

namespace JointExpansions.AN13

/-- Exponents include infinity and the entire range below one down to, but excluding, zero. -/
abbrev ScaleExponent := {q : ℝ≥0∞ // 0 < q}

namespace ScaleDataSpec

def ellQType := ∀ {ι : Type*}, ScaleExponent → (ι → ℝ≥0∞) → ℝ≥0∞

/-- Apply to magnitudes. Dyadic scales use ι = ℕ, starting at zero. -/
def ellQ {ι : Type*} (q : ScaleExponent) (a : ι → ℝ≥0∞) : ℝ≥0∞ :=
  if q.val = ⊤ then ⨆ i, a i
  else (∑' i, (a i) ^ q.val.toReal) ^ (q.val.toReal)⁻¹

def weightedEllQType := ScaleExponent → (ℕ+ → ℝ≥0∞) → ℝ≥0∞

/-- The weight 1/n multiplies the q-th power, and drops out at infinity. -/
def weightedEllQ (q : ScaleExponent) (a : ℕ+ → ℝ≥0∞) : ℝ≥0∞ :=
  if q.val = ⊤ then ⨆ n, a n
  else (∑' n, (a n) ^ q.val.toReal / (n.val : ℝ≥0∞)) ^ (q.val.toReal)⁻¹

def scaleIntegralType := ScaleExponent → Set ℝ → (ℝ → ℝ≥0∞) → ℝ≥0∞

/-- Use (0,1] for (7.1) and (0,∞) for the full scale. The supremum is pointwise. -/
def scaleIntegral (q : ScaleExponent) (S : Set ℝ) (a : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  if q.val = ⊤ then ⨆ t ∈ S ∩ Set.Ioi 0, a t
  else (∫⁻ t in S ∩ Set.Ioi 0, (a t) ^ q.val.toReal / ENNReal.ofReal t) ^ (q.val.toReal)⁻¹

def finiteLocusType := ∀ {X : Type*}, (X → ℝ≥0∞) → Set X

def finiteLocus {X : Type*} (F : X → ℝ≥0∞) : Set X := {f | F f < ⊤}

def finiteGaugeType := ∀ {X : Type*} (F : X → ℝ≥0∞), ↥(finiteLocus F) → ℝ≥0

/-- Restrict before taking the finite value. -/
def finiteGauge {X : Type*} (F : X → ℝ≥0∞) (f : ↥(finiteLocus F)) : ℝ≥0 :=
  (F f.val).toNNReal

def scaleEquivalentType := ∀ {X : Type*}, (X → ℝ≥0∞) → (X → ℝ≥0∞) → Prop

/-- Compare on the entire ambient domain, with constants uniform in the input. -/
def scaleEquivalent {X : Type*} (F G : X → ℝ≥0∞) : Prop :=
  ∃ C D : ℝ≥0, 0 < C ∧ 0 < D ∧ ∀ f, F f ≤ C * G f ∧ G f ≤ D * F f

def quasiNormOnFiniteType :=
  ∀ (𝕜 : Type*) [NormedField 𝕜] {X : Type*} [AddCommGroup X] [Module 𝕜 X],
    (X → ℝ≥0∞) → Prop

/-- The finite locus is a linear space and the restriction satisfies the quasi-norm laws.
The two closure clauses make the domain of the restricted operations explicit. -/
def quasiNormOnFinite (𝕜 : Type*) [NormedField 𝕜] {X : Type*} [AddCommGroup X]
    [Module 𝕜 X] (F : X → ℝ≥0∞) : Prop :=
  F 0 = 0 ∧
  (∀ f ∈ finiteLocus F, F f = 0 → f = 0) ∧
  (∀ c : 𝕜, ∀ f ∈ finiteLocus F,
    c • f ∈ finiteLocus F ∧ F (c • f) = ENNReal.ofReal ‖c‖ * F f) ∧
  ∃ C : ℝ≥0, 0 < C ∧ ∀ f ∈ finiteLocus F, ∀ g ∈ finiteLocus F,
    f + g ∈ finiteLocus F ∧ F (f + g) ≤ C * (F f + F g)

end ScaleDataSpec
end JointExpansions.AN13
