import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.UniformLyapunov
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.TailMatrix
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Set MeasureTheory Filter
open scoped Matrix Matrix.Norms.Operator
noncomputable section
namespace FourVolumes.EQ02.C05_10.Types
open TailMatrix
universe u

def forward : Prop := UniformLyapunov.Types.uniformLyapunov.{u}

def rate {n : ℕ} (A Q B : ℝ → Mat n) (t : ℝ) :=
  -Q t - (A t)ᵀ * B t - B t * A t

def truncation {n : ℕ} (A Q : ℝ → Mat n) (N t : ℝ) :=
  ∫ r in t..N, kernel A Q t r

def converse : Prop :=
  ∀ {n : ℕ} (A Q : ℝ → Mat n) (C α m M : ℝ),
    ContinuousOn A (Ici 0) → BddAbove ((euclideanOperatorNorm ∘ A) '' Ici 0) →
    0 < α → (∀ s ≥ 0, ∀ r ≥ s,
      euclideanOperatorNorm (evolution ray A r s) ≤ C * Real.exp (-α * (r-s))) →
    ContinuousOn Q (Ici 0) → 0 < m →
    (∀ r ≥ 0, (Q r)ᵀ = Q r ∧ ∀ x, m * ‖x‖ ^ 2 ≤ energy (Q r) x ∧
      energy (Q r) x ≤ M * ‖x‖ ^ 2) →
    ContDiffOn ℝ 1 (P A Q) (Ici 0) ∧
    (∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ t ≥ 0, ∀ x,
      l * ‖x‖ ^ 2 ≤ energy (P A Q t) x ∧ energy (P A Q t) x ≤ u * ‖x‖ ^ 2) ∧
    (∀ t ≥ 0, HasDerivWithinAt (P A Q) (rate A Q (P A Q) t) (Ici 0) t ∧
      (P A Q t)ᵀ = P A Q t ∧ ∀ x,
        m * Real.exp (-2 * supNorm A) * ‖x‖ ^ 2 ≤ energy (P A Q t) x ∧
        energy (P A Q t) x ≤ M * C ^ 2 / (2 * α) * ‖x‖ ^ 2) ∧
    (∀ N ≥ 0, ∀ t ≥ 0, HasDerivWithinAt (truncation A Q N)
      (rate A Q (truncation A Q N) t) (Ici 0) t) ∧
    (∀ R : ℝ, TendstoUniformlyOn (truncation A Q) (P A Q) atTop (Icc 0 R) ∧
      TendstoUniformlyOn (fun N => rate A Q (truncation A Q N))
        (rate A Q (P A Q)) atTop (Icc 0 R)) ∧
    ∀ t ≥ 0, ∀ x : EuclideanSpace ℝ (Fin n),
      HasDerivWithinAt (fun r => energy (P A Q r)
        (WithLp.toLp 2 (evolution ray A r t *ᵥ x.ofLp))) (-energy (Q t) x) (Ici 0) t

def exampleDecay : Prop :=
  (∀ n : ℕ, ∀ t ≥ (0 : ℝ),
    P (fun _ => -(1 : Mat n)) (fun r => Real.exp (-r) • 1) t =
      (Real.exp (-t) / 3) • 1) ∧
  (∀ t : ℝ, 0 < Real.exp (-t)) ∧
  ∀ c : ℝ, 0 < c → ∃ t ≥ (0 : ℝ), Real.exp (-t) / 3 < c

end FourVolumes.EQ02.C05_10.Types
