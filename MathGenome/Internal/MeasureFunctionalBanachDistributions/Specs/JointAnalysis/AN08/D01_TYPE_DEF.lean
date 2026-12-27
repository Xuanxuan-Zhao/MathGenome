import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.SignLaw
import Mathlib.Basic.ENNReal.Real
import Mathlib.Data.Finset.Lattice.Fold

noncomputable section
open scoped ENNReal
namespace Specs.JointAnalysis.AN08.Rademacher
universe u

def quadraticMeanType := ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {N : ℕ}, (Fin N → X) → ℝ

def quadraticMean {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {N : ℕ} (x : Fin N → X) : ℝ :=
  SignLaw.moment 2 (SignLaw.signSum x)

def listNormType := ∀ {X : Type u} [NormedAddCommGroup X] {N : ℕ},
  ℝ → (Fin N → X) → ℝ

def listNorm {X : Type u} [NormedAddCommGroup X] {N : ℕ}
    (p : ℝ) (x : Fin N → X) : ℝ :=
  (∑ i, ‖x i‖ ^ p) ^ (1 / p)

def cotypeNormType := ∀ {X : Type u} [NormedAddCommGroup X] {N : ℕ},
  ℝ≥0∞ → (Fin N → X) → ℝ

/-- The supremum in the nonnegative reals has empty value zero. -/
def cotypeNorm {X : Type u} [NormedAddCommGroup X] {N : ℕ}
    (q : ℝ≥0∞) (x : Fin N → X) : ℝ :=
  if q = ⊤ then ↑(Finset.univ.sup fun i => ‖x i‖₊)
  else listNorm q.toReal x

def hasTypeType := ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X],
  ℝ → ℝ → Prop

def hasType (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] (p T : ℝ) : Prop :=
  p ∈ Set.Icc (1 : ℝ) 2 ∧
    ∀ {N : ℕ} (x : Fin N → X), quadraticMean x ≤ T * listNorm p x

def hasCotypeType := ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X],
  ℝ≥0∞ → ℝ → Prop

def hasCotype (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (q : ℝ≥0∞) (C : ℝ) : Prop :=
  2 ≤ q ∧ ∀ {N : ℕ} (x : Fin N → X), cotypeNorm q x ≤ C * quadraticMean x

end Specs.JointAnalysis.AN08.Rademacher
