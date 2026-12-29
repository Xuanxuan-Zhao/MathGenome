import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Linear

noncomputable section
open D13Unified Set MeasureTheory
open scoped Matrix Matrix.Norms.Operator
namespace FourVolumes.EQ02.TailMatrix

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def ray : TimeInterval := ⟨Ici 0, nonempty_Ici, ordConnected_Ici⟩

variable {n : ℕ}
scoped instance matContinuousENorm : ContinuousENorm (Mat n) :=
  (fun (E : Type) [NormedAddCommGroup E] => (inferInstance : ContinuousENorm E)) (Mat n)

def energy (B : Mat n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  x.ofLp ⬝ᵥ (B *ᵥ x.ofLp)

def kernel (A Q : ℝ → Mat n) (t r : ℝ) : Mat n :=
  (evolution ray A r t)ᵀ * Q r * evolution ray A r t

def P (A Q : ℝ → Mat n) (t : ℝ) : Mat n :=
  ∫ r in Ici t, kernel A Q t r

def supNorm (A : ℝ → Mat n) : ℝ :=
  sSup ((euclideanOperatorNorm ∘ A) '' Ici 0)

def statement : Prop :=
  ∀ {d : ℕ} (A Q : ℝ → Mat d) (C α m M : ℝ),
    ContinuousOn A (Ici 0) → BddAbove ((euclideanOperatorNorm ∘ A) '' Ici 0) →
    0 < α → (∀ s ≥ 0, ∀ r ≥ s,
      euclideanOperatorNorm (evolution ray A r s) ≤ C * Real.exp (-α * (r-s))) →
    ContinuousOn Q (Ici 0) → 0 < m →
    (∀ r ≥ 0, (Q r)ᵀ = Q r ∧ ∀ x, m * ‖x‖ ^ 2 ≤ energy (Q r) x ∧
      energy (Q r) x ≤ M * ‖x‖ ^ 2) →
    ∀ t ≥ 0, Integrable (kernel A Q t) (volume.restrict (Ici t)) ∧
      (P A Q t)ᵀ = P A Q t ∧ ∀ x,
        m * Real.exp (-2 * supNorm A) * ‖x‖ ^ 2 ≤ energy (P A Q t) x ∧
        energy (P A Q t) x ≤ M * C ^ 2 / (2 * α) * ‖x‖ ^ 2

end FourVolumes.EQ02.TailMatrix
