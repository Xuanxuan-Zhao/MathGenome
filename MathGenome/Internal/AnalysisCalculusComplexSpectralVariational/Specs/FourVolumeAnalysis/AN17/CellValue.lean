import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D01_QC_DEF

/-! AN-17, Theorem 6.8. The exponent and the two constants constrain the
integrand but do not enter the formula for its cell value. -/
noncomputable section
open MeasureTheory
open VariationalNotes.Sobolev (Domain VectorTest domainMeasure)
open VariationalNotes.Sobolev.MinorDivergence (classicalGradient)

namespace FourVolumeAnalysis.AN17.CellSpecs

def GrowthType := {m n : ℕ} → [NeZero m] → [NeZero n] →
  (Gradient m n → ℝ) → ℝ → ℝ → ℝ → Prop

def growth : GrowthType :=
  fun {_ _} [_] [_] f p α C =>
    1 < p ∧ 0 < α ∧ Continuous f ∧
    ∀ A, α * ‖A‖ ^ p - C ≤ f A ∧ f A ≤ C * (1 + ‖A‖ ^ p)

def CostType := {m n : ℕ} → [NeZero m] → [NeZero n] →
  (Gradient m n → ℝ) → Gradient m n → VectorTest (unitCube n) m → ℝ

def cost : CostType :=
  fun {m n} [_] [_] f A φ =>
    ∫ x, f (A + classicalGradient (φ : Domain n → State m) x) ∂domainMeasure (unitCube n)

def ValueType := {m n : ℕ} → [NeZero m] → [NeZero n] →
  (Gradient m n → ℝ) → Gradient m n → ℝ

def value : ValueType :=
  fun {_ _} [_] [_] f A => sInf (Set.range (cost f A))

def FiniteType := {m n : ℕ} → [NeZero m] → [NeZero n] →
  (Gradient m n → ℝ) → Gradient m n → Prop

/-- Excludes both a default Bochner integral and a default unbounded real infimum. -/
def finite : FiniteType :=
  fun {m n} [_] [_] f A =>
    (∀ φ : VectorTest (unitCube n) m,
      Integrable (fun x => f (A + classicalGradient (φ : Domain n → State m) x))
        (domainMeasure (unitCube n))) ∧
    IsGLB (Set.range (cost f A)) (value f A)

end FourVolumeAnalysis.AN17.CellSpecs
