import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C02_DIVISION
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace FourVolumes.AN05.Expected

/-- Evaluation presents the analytic quotient, retaining all prior coefficient relations. -/
def divisionModuloIdeal : Prop :=
  ∀ {n m : ℕ} (P : Polynomial (Rn n)) (J : Ideal (Rn n)), 1 ≤ m → Distinguished P m →
    let K := Ideal.span {evalLast n P} ⊔ J.map (adjoinLast n)
    let f := (Ideal.Quotient.mk K).comp (evalLast n)
    Function.Surjective f ∧ RingHom.ker f = Ideal.span {P} ⊔ J.map Polynomial.C

end FourVolumes.AN05.Expected
