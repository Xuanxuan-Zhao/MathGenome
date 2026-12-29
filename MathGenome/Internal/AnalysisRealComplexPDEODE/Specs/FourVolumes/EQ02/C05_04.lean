import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Linear

namespace FourVolumes.EQ02.C05_04

/-- For real matrices, positive definiteness includes symmetry. -/
def equivalenceType : Prop :=
  ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ),
    RealHurwitz A ↔ ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosDef →
      ∃! P : Matrix (Fin n) (Fin n) ℝ, P.PosDef ∧ A.transpose * P + P * A = -Q

def converseType : Prop :=
  ∀ {n : ℕ} (A P Q : Matrix (Fin n) (Fin n) ℝ),
    P.PosDef → Q.PosDef → A.transpose * P + P * A = -Q → RealHurwitz A

end FourVolumes.EQ02.C05_04
