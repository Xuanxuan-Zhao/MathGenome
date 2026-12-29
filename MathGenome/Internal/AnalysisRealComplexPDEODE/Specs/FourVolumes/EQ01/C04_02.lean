import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Fundamental

namespace FourVolumes.EQ01.C04_02.Spec
open Fundamental.Spec

def malgrangeEhrenpreisType (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ {n : ℕ} (P : MvPolynomial (Fin n) 𝕜), P ≠ 0 →
    ∃ E : WholeDist n 𝕜, IsFundamentalSolution P E

def complexType : Prop := malgrangeEhrenpreisType ℂ
def realType : Prop := malgrangeEhrenpreisType ℝ

end FourVolumes.EQ01.C04_02.Spec
