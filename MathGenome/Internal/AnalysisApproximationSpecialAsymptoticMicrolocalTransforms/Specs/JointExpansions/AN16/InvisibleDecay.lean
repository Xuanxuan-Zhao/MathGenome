import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.MixedDataNorm

noncomputable section
open MeasureTheory JointExpansions.AN19
open scoped ContDiff
namespace JointExpansions.AN16.InvisibleDecay
variable {n : ℕ}

def masked (a : Direction n → ℂ) (ν : Direction n) (φ : E n → ℂ) (t : ℝ) :=
  fun w p => a w * R (fun x => Complex.exp (Complex.I * (dot x (t • ν.val) : ℂ)) * φ x) w p

namespace Expected

def equivalent : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
    (P : AngularPartition n ι) (Q : AngularPartition n κ) (M : ℕ),
    ∃ C : ℝ, 0 < C ∧ ∀ g : Direction n → ℝ → ℂ,
      smoothHyperplaneData g → uniformCompactHyperplane g →
      mixedDataNorm P M g ≤ C * mixedDataNorm Q M g

def separation : Prop :=
  ∀ {n : ℕ} (a : Direction n → ℂ) (ν : Direction n),
    ν ∉ tsupport a → -ν ∉ tsupport a →
    ∃ c : ℝ, 0 < c ∧ ∀ w ∈ tsupport a, ∀ σ t : ℝ, 1 ≤ t →
      c * (|σ| + t) ≤ ‖σ • w.val - t • ν.val‖

def partialDecay : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ {ι : Type} [Fintype ι] (P : AngularPartition n ι)
    (a : Direction n → ℂ), (∀ c, ContDiff ℝ ∞ (a ∘ angularParam c)) →
    ∀ ν : Direction n, ν ∉ tsupport a → -ν ∉ tsupport a →
    ∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ M L : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → ∀ i (k : ℕ), k ≤ M →
      ∀ (b : Fin k → Fin (Module.finrank ℝ (perp (P.pole i)) + 1)) (w : Direction n) (σ : ℝ),
        ‖∫ p : ℝ, Complex.exp (-Complex.I * ((p * σ : ℝ) : ℂ)) *
          localizedPartial P (masked a ν φ t) i b (w,p) ∂offsetVolume‖ ≤
            C * (1 + |σ|) ^ M / (1 + |σ| + t) ^ L

def decay : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ {ι : Type} [Fintype ι] (P : AngularPartition n ι)
    (a : Direction n → ℂ), (∀ c, ContDiff ℝ ∞ (a ∘ angularParam c)) →
    ∀ ν : Direction n, ν ∉ tsupport a → -ν ∉ tsupport a →
    ∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ M N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      mixedDataNorm P M (masked a ν φ t) ≤ C / t ^ N

end Expected
end JointExpansions.AN16.InvisibleDecay
