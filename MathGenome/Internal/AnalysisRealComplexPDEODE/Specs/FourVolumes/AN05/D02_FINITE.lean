import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Branches

namespace FourVolumes.AN05.Expected

def finiteProjectionAlgebra : Prop :=
  ∀ {n : ℕ} (P : Ideal (Rn n)) [P.IsPrime],
    ∃ (d : ℕ) (b : ProjectionBase P d), Nonempty (ProjectionData b)

end FourVolumes.AN05.Expected
