import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.SignLaw
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D01_TYPE_DEF

noncomputable section
open scoped ENNReal
namespace JointAnalysis.AN08.Rademacher
universe u

def quadraticMean {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {N : ℕ} (x : Fin N → X) : ℝ :=
  SignLaw.moment 2 (SignLaw.signSum x)

def listNorm {X : Type u} [NormedAddCommGroup X] {N : ℕ}
    (p : ℝ) (x : Fin N → X) : ℝ :=
  (∑ i, ‖x i‖ ^ p) ^ (1 / p)

/-- The supremum in the nonnegative reals has empty value zero. -/
def cotypeNorm {X : Type u} [NormedAddCommGroup X] {N : ℕ}
    (q : ℝ≥0∞) (x : Fin N → X) : ℝ :=
  if q = ⊤ then ↑(Finset.univ.sup fun i => ‖x i‖₊)
  else listNorm q.toReal x

def hasType (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] (p T : ℝ) : Prop :=
  p ∈ Set.Icc (1 : ℝ) 2 ∧
    ∀ {N : ℕ} (x : Fin N → X), quadraticMean x ≤ T * listNorm p x

def hasCotype (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (q : ℝ≥0∞) (C : ℝ) : Prop :=
  2 ≤ q ∧ ∀ {N : ℕ} (x : Fin N → X), cotypeNorm q x ≤ C * quadraticMean x

@[simp] theorem cotypeNorm_top_empty {X : Type u} [NormedAddCommGroup X]
    (x : Fin 0 → X) : cotypeNorm ⊤ x = 0 := by
  simp [cotypeNorm]

end JointAnalysis.AN08.Rademacher
