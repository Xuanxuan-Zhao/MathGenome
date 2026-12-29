import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Germs
import Mathlib.Algebra.Polynomial.Degree.Defs

namespace FourVolumes.AN05.Expected

def weierstrassDivision : Prop :=
  ∀ {n d : ℕ} (P : Polynomial (Rn n)) (g : Rn (n+1)), 1 ≤ d → Distinguished P d →
    ∃! qr : Rn (n+1) × Polynomial (Rn n),
      qr.2.degree < (d : WithBot ℕ) ∧ g = evalLast n P * qr.1 + evalLast n qr.2

end FourVolumes.AN05.Expected
