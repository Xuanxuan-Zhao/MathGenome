import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C02_DIVISION

namespace FourVolumes.AN05.Expected

def weierstrassPreparation : Prop :=
  ∀ {n d : ℕ} (f : Rn (n+1)), 1 ≤ d → RegularInLast f d →
    (∃! up : Rn (n+1) × Polynomial (Rn n),
      IsUnit up.1 ∧ Distinguished up.2 d ∧ f = up.1 * evalLast n up.2) ∧
    ∀ g : Rn (n+1), ∃! qr : Rn (n+1) × Polynomial (Rn n),
      qr.2.degree < (d : WithBot ℕ) ∧ g = f * qr.1 + evalLast n qr.2

end FourVolumes.AN05.Expected
