import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SobolevCore
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.TemperedTransform

noncomputable section
open MeasureTheory P102.Specs.U3.TemperedFourier
namespace JointExpansions.AN19.WeakSobolev
open SobolevCore
variable {n : ℕ}

def step : Option (Fin n) → Tempered n → Tempered n
  | none => id
  | some j => derivative_value j

/-- Sum over ordered strings of k operators from id, ∂₁,...,∂ₙ.
Every derivative through order k occurs, with finite multiplicities. -/
def weakSum : ℕ → Tempered n → ℝ → Prop
  | 0, u, r => ∃ f : Hilbert n, u = regularLp_value f ∧ r = ‖f‖
  | k+1, u, r => ∃ a : Option (Fin n) → ℝ,
      (∀ i, weakSum k (step i u) (a i)) ∧ r = ∑ i, a i

def Expected.equivalence : Prop := ∀ n k : ℕ, ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
  ∀ u : Tempered n, (memSobolev k u ↔ ∃ r, weakSum k u r) ∧
    ∀ (h : memSobolev k u) (r : ℝ), weakSum k u r →
      sobolevNorm (s := k) ⟨u,h⟩ ≤ A * r ∧ r ≤ B * sobolevNorm (s := k) ⟨u,h⟩
end JointExpansions.AN19.WeakSobolev
