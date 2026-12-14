import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZFourier

namespace LocalUniformity.Eisenstein.ZRecursionSpec

open CuspSpec (elementNorm)
open ZSeriesSpec ZFourierSpec

noncomputable section

/-- Residue at the critical parameter of a Dirichlet series initially defined
on the convergence half-plane. -/
def IsDirichletResidue (D₀ : ℂ → ℂ) (r : ℂ) : Prop :=
  ∃ D : ℂ → ℂ, ContinuesDirichlet D₀ D r

def residueType := Character → Integer → ℂ

def deletedResidueType := Character → PrimaryPrime → Integer → ℂ

/-- The residue of the full Dirichlet series. Its specification at nonzero
indices is given by `residueStatement`. -/
def A (ν : Character) (h : Integer) : ℂ :=
  Classical.epsilon (IsDirichletResidue (dirichletSeries ν h))

/-- The residue of the Dirichlet series omitting moduli divisible by π. -/
def ADeleted (ν : Character) (π : PrimaryPrime) (h : Integer) : ℂ :=
  Classical.epsilon (IsDirichletResidue (deletedSeries ν π h))

def residueStatement : Prop :=
  (∀ (ν : Character) (h : Integer), h ≠ 0 →
    ∀ r : ℂ, IsDirichletResidue (dirichletSeries ν h) r ↔ r = A ν h) ∧
  (∀ (ν : Character) (π : PrimaryPrime) (h : Integer), h ≠ 0 →
    ∀ r : ℂ, IsDirichletResidue (deletedSeries ν π h) r ↔ r = ADeleted ν π h)

def d (ν : Character) (h : Integer) : ℂ :=
  ((elementNorm h ^ (1 / 6 : ℝ) : ℝ) : ℂ) * A ν h

def comparisonStatement : Prop :=
  ∀ (ν : Character) (π : PrimaryPrime) (h : Integer), h ≠ 0 →
    A ν h = (1 + (primeNorm π : ℂ)⁻¹) * ADeleted ν π h ∧
    (¬ π.val ∣ h → ADeleted ν π (π.val ^ 2 * h) = 0)

def recursionStatement : Prop :=
  ∀ (ν : Character) (π : PrimaryPrime) (h : Integer), h ≠ 0 →
    d ν (π.val ^ 3 * h) = (‖embedding π.val‖ : ℂ) * d ν h ∧
    (¬ π.val ∣ h →
      d ν (π.val * h) =
        (characterValue ν π.val)⁻¹ * (Real.sqrt (primeNorm π) : ℂ) /
          gaussSum h ⟨π.val, π.property.1, π.property.2.ne_zero⟩ * d ν h ∧
      d ν (π.val ^ 2 * h) = 0)

/-- The prime factors of the squarefree part and of the cube part may overlap. -/
def IsSupportedIndex (h : Integer) : Prop :=
  ∃ (u : Integerˣ) (m : ℕ) (n b : Integer),
    IsPrimary n ∧ Squarefree n ∧ IsPrimary b ∧
    h = (u : Integer) * ramifiedInteger ^ m * n * b ^ 3

def supportStatement : Prop :=
  (∀ (ν : Character) (h : Integer), h ≠ 0 → ¬ IsSupportedIndex h → d ν h = 0) ∧
  ∃ C : ℝ, 0 ≤ C ∧
    (∀ (ν : Character) (u : Integerˣ) (m : ℕ),
      ‖d ν ((u : Integer) * ramifiedInteger ^ m)‖ ≤ C * (3 : ℝ) ^ (m / 6 : ℝ)) ∧
    ∀ (ν : Character) (u : Integerˣ) (m : ℕ) (n b : Integer),
      IsPrimary n → Squarefree n → IsPrimary b →
      ‖d ν ((u : Integer) * ramifiedInteger ^ m * n * b ^ 3)‖ ≤
        C * (3 : ℝ) ^ (m / 6 : ℝ) * ‖embedding b‖

end
end LocalUniformity.Eisenstein.ZRecursionSpec
