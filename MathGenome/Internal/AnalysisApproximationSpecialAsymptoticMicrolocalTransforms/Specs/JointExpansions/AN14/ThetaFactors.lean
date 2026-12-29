import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.ThetaSeries
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C04_EULER_PRODUCT

noncomputable section
open Complex Filter
namespace JointExpansions.AN14

def thetaX (z : ℂ) := exp (2 * I * z)

def tripleFactor (q x : ℂ) (n : ℕ) :=
  (1 - q^(2*n+2)) * (1 + q^(2*n+1)*x) * (1 + q^(2*n+1)*x⁻¹)

def sineFactor (q x : ℂ) (n : ℕ) :=
  (1 - q^(2*n+2)) * (1 - q^(2*n+2)*x) * (1 - q^(2*n+2)*x⁻¹)

namespace Specs

def tripleLaurent : Prop := ∀ {q : ℂ}, q ≠ 0 → ‖q‖ < 1 →
  ∀ {x : ℂ}, x ≠ 0 →
    HasSum (fun j : ℤ => q^(j^2) * x^j) (∏' n, tripleFactor q x n)

def uniqueLaurent : Prop := ∀ {q : ℂ}, q ≠ 0 → ‖q‖ < 1 →
  ∀ c : ℤ → ℂ, (∀ x : ℂ, x ≠ 0 →
    HasSum (fun j : ℤ => c j * x^j) (∏' n, tripleFactor q x n)) →
    c 0 = 1 ∧ ∀ j, c j = q^(j^2)

def theta3Product : Prop := ∀ {τ : ℂ}, 0 < τ.im →
  HasProdLocallyUniformlyOn (fun n z => tripleFactor (nome τ) (thetaX z) n)
    (theta3 τ) Set.univ

def theta1Product : Prop := ∀ {τ : ℂ}, 0 < τ.im →
  HasProdLocallyUniformlyOn (fun n z => sineFactor (nome τ) (thetaX z) n)
    (fun z => ∏' n, sineFactor (nome τ) (thetaX z) n) Set.univ ∧
  ∀ z, theta1 τ z = 2 * quarterNome τ * sin z * ∏' n, sineFactor (nome τ) (thetaX z) n

end Specs
end JointExpansions.AN14
