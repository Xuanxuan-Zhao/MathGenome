import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.QProducts

namespace JointExpansions.AN14.Specs

def eulerProduct : Prop :=
  ∀ {Q : ℂ}, ‖Q‖ < 1 → ∀ x : ℂ,
    HasSum (fun k : ℕ => Q ^ (k * (k - 1) / 2) * x ^ k / qProd Q Q k)
      (qProdInf (-x) Q) ∧
    Summable (fun k : ℕ => ‖Q ^ (k * (k - 1) / 2) * x ^ k / qProd Q Q k‖) ∧
    HasSum (fun k : ℕ => Q ^ (k ^ 2) / (qProd Q Q k) ^ 2) (1 / qProdInf Q Q) ∧
    Summable (fun k : ℕ => ‖Q ^ (k ^ 2) / (qProd Q Q k) ^ 2‖)

end JointExpansions.AN14.Specs
