import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.QProducts

namespace JointExpansions.AN14.Specs

def qBinomial : Prop :=
  ∀ {q : ℂ}, 0 < ‖q‖ → ‖q‖ < 1 → ∀ (a z : ℂ), ‖z‖ < 1 →
    HasSum (fun n : ℕ => qProd a q n / qProd q q n * z ^ n)
      (qProdInf (a * z) q / qProdInf z q)

def qBinomialFinite : Prop :=
  ∀ {q : ℂ}, 0 < ‖q‖ → ‖q‖ < 1 → ∀ (m : ℕ) (z : ℂ),
    (∑ n ∈ Finset.range (m+1), qProd (q^m)⁻¹ q n / qProd q q n * z^n) =
      ∏ k ∈ Finset.range m, (1 - z * (q^(k+1))⁻¹)

end JointExpansions.AN14.Specs
