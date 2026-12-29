import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.QProducts

namespace JointExpansions.AN14.Specs

def durfeeIdentity : Prop :=
  ∀ {Q : ℂ}, ‖Q‖ < 1 →
    HasSum (fun k : ℕ => Q ^ (k ^ 2) / (qProd Q Q k) ^ 2) (1 / qProdInf Q Q) ∧
    Summable (fun k : ℕ => ‖Q ^ (k ^ 2) / (qProd Q Q k) ^ 2‖)

end JointExpansions.AN14.Specs
