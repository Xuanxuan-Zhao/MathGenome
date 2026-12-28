import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.IdealHolder
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.BasisTrace

namespace FourVolumeAnalysis.AN09.Specs
universe u v w i

def idealTrace_conjugate : Prop :=
  ∀ {H : Type u} {K : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : H →L[ℂ] K) (B : K →L[ℂ] H) {p q : ℝ},
    1 = 1 / p + 1 / q → MemSchattenValue p A → MemSchattenValue q B →
    MemSchattenValue 1 (B.comp A) ∧ MemSchattenValue 1 (A.comp B) ∧
    idealTraceValue (B.comp A) = idealTraceValue (A.comp B)

/-- The four exponent cases, the diagonal formula and bound, and cyclicity
for finite conjugate exponents and for either trace-class endpoint. -/
def productHolderAndTrace : Prop :=
  schattenHolder.{u,v,w} ∧ schattenHolderLeftInfty.{u,v,w} ∧
  schattenHolderRightInfty.{u,v,w} ∧ schattenHolderInfty.{u,v,w} ∧
  idealTrace_basis.{u,i} ∧ idealTrace_bound.{u} ∧
  idealTrace_conjugate.{u,v} ∧ idealTrace_cyclic.{u,v}

end FourVolumeAnalysis.AN09.Specs
