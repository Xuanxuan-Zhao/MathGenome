import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Ordinary
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.MellinTransform

open scoped ContDiff

namespace LocalUniformity.SufficientEstimatesSpec

/-- The single cutoff fixed in Remark C.3. -/
def IsPrimeMajorant (Φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧
    tsupport Φ ⊆ Set.Ioo (1 / 2 : ℝ) 3 ∧
    (∀ x, 0 ≤ Φ x) ∧ ∀ x ∈ Set.Icc (1 : ℝ) 2, 1 ≤ Φ x

/-- The support permits truncation at (3P) in the sum over all primes. -/
noncomputable def primeKernel (Φ : ℝ → ℝ) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (P w : ℝ) : ℂ :=
  ∑ p ∈ primesUpTo (3 * P),
    (Φ ((p : ℝ) / P) : ℂ) * (Real.log (p : ℝ) : ℂ) *
      characterSequence χ p * archimedeanTwist w p

/-- The principal character is the identity Dirichlet character at modulus (q). -/
noncomputable def poleTerm (Φ : ℝ → ℝ) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (P w : ℝ) : ℂ := by
  classical
  exact if χ = 1 then
    let s : ℂ := 1 + (w : ℂ) * Complex.I
    (P : ℂ) ^ s * mellin (fun x => (Φ x : ℂ)) s
  else 0

noncomputable def logConductorHeight (q : ℕ) (w : ℝ) : ℝ :=
  Real.log (2 * (q : ℝ) * (3 + |w|))

noncomputable def kernelError (ρ P : ℝ) (q : ℕ) (w : ℝ) : ℝ :=
  P ^ (1 - ρ) * logConductorHeight q w + Real.sqrt P * Real.log (2 * P) ^ 2

/-- The constant is uniform in the modulus, character, prime scale and frequency. -/
def KernelEstimateOn (ρ : ℝ) (Φ : ℝ → ℝ) (region : ℕ → ℝ → ℝ → Prop) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (P w : ℝ),
    2 ≤ P → region q P w →
      ‖primeKernel Φ χ P w - poleTerm Φ χ P w‖ ≤ C * kernelError ρ P q w

def RestrictedKernelEstimate (ρ : ℝ) (Φ : ℝ → ℝ) : Prop :=
  KernelEstimateOn ρ Φ (fun q P w => logConductorHeight q w ≤ P ^ ρ)

def FullKernelEstimate (ρ : ℝ) (Φ : ℝ → ℝ) : Prop :=
  KernelEstimateOn ρ Φ (fun _ _ _ => True)

def primeMajorantExistsStatement : Prop :=
  ∃ Φ : ℝ → ℝ, IsPrimeMajorant Φ

/-- The input reduction for the same fixed cutoff, including all ordinary consequences. -/
def sufficientEstimatesStatement : Prop :=
  ∀ (ρ : ℝ), 0 < ρ → ρ ≤ 1 / 16 → ∀ Φ : ℝ → ℝ, IsPrimeMajorant Φ →
    OrdinarySpec.PsiPowerSaving ρ → RestrictedKernelEstimate ρ Φ →
    FullKernelEstimate ρ Φ ∧ OrdinarySpec.psiBoundStatement ∧ OrdinarySpec.piBoundStatement ∧
      OrdinarySpec.weightedMertensStatement ∧ OrdinarySpec.reciprocalMertensStatement ∧
      OrdinarySpec.primeProductStatement ∧
      (∃ c C P₀ : ℝ, 0 < c ∧ 0 < C ∧ 2 ≤ P₀ ∧ ∀ P : ℝ, P₀ ≤ P →
        let count := ((primesUpTo (2 * P)).filter (fun p : ℕ => P ≤ (p : ℝ))).card
        c * (P / Real.log P) ≤ (count : ℝ) ∧ (count : ℝ) ≤ C * (P / Real.log P)) ∧
      OrdinarySpec.primeTailStatement ∧ OrdinarySpec.weightedMangoldtStatement

end LocalUniformity.SufficientEstimatesSpec
