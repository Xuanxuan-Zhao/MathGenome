import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.MomentConditions
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

noncomputable section
open MeasureTheory JointExpansions.AN19 Complex
namespace JointExpansions.AN16

def offsetFourier {n : ℕ} (g : Direction n → ℝ → ℂ) (ω : Direction n) (σ : ℝ) :=
  ∫ s : ℝ, exp (-I * ↑(s * σ)) * g ω s ∂offsetVolume

def polarRemainder {n : ℕ} (b : Direction n → ℝ → ℂ) (P : ℕ → E n → ℂ)
    (N : ℕ) (ω : Direction n) (r : ℝ) :=
  b ω r - ∑ j ∈ Finset.range (N+1), (-I)^j * P j ω.val / (j.factorial : ℂ) * (r : ℂ)^j

namespace OffsetJets.Expected

def regular : Prop := ∀ {n : ℕ} (g : Direction n → ℝ → ℂ),
  uniformSchwartzHyperplane g → uniformSchwartzHyperplane (offsetFourier g)

def jets : Prop := ∀ {n : ℕ} (g : Direction n → ℝ → ℂ),
  uniformSchwartzHyperplane g → hyperplaneRangeConditions g →
  (∀ ω σ, offsetFourier g (-ω) (-σ) = offsetFourier g ω σ) ∧
  ∃ P : ℕ → E n → ℂ, ∀ j,
    isHomogeneousPolynomial j (P j) ∧ ∀ ω : Direction n,
      (∫ s : ℝ, (s : ℂ)^j * g ω s ∂offsetVolume) = P j ω.val ∧
      iteratedDeriv j (offsetFourier g ω) 0 = (-I)^j * P j ω.val

def remainder : Prop := ∀ {n : ℕ} (b : Direction n → ℝ → ℂ) (P : ℕ → E n → ℂ),
  uniformSchwartzHyperplane b →
  (∀ j, isHomogeneousPolynomial j (P j) ∧ ∀ ω : Direction n,
    iteratedDeriv j (b ω) 0 = (-I)^j * P j ω.val) →
  onAngularCover fun c K => ∀ N a k : ℕ, k ≤ N+1 → ∃ C : ℝ, ∀ x ∈ K,
    ∀ r : ℝ, 0 < r → r ≤ 1 →
      ‖iteratedFDeriv ℝ a (fun y => iteratedDeriv k
        (polarRemainder b P N (angularParam c y)) r) x‖ ≤ C * r^(N+1-k)

end OffsetJets.Expected
end JointExpansions.AN16
