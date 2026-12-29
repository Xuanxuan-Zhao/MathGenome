import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.GevreyData

namespace JointExpansions.AN15.FlatSpec
noncomputable section

/-- The estimate inside UniformGevreyOne with its witnesses fixed. -/
def Bound (S : Set ℂ) (F : ℂ → ℂ) (a : ℕ → ℂ) (C D r : ℝ) : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ z ∈ S, 0 < ‖z‖ → ‖z‖ < r →
    ‖F z - ∑ n ∈ Finset.range N, a n * z ^ n‖ ≤
      C * D ^ N * (N.factorial : ℝ) * ‖z‖ ^ N

def Decays (S : Set ℂ) (E : ℂ → ℂ) : Prop :=
  ∃ K c δ : ℝ, 0 < K ∧ 0 < c ∧ 0 < δ ∧
    ∀ z ∈ S, 0 < ‖z‖ → ‖z‖ < δ → ‖E z‖ ≤ K * Real.exp (-c / ‖z‖)

def gevreyCoeff : Prop :=
  ∀ (S : Set ℂ) (F : ℂ → ℂ) (a : ℕ → ℂ) (C D r : ℝ),
    0 < C → 0 < D → 0 < r → Bound S F a C D r →
    (∀ ε : ℝ, 0 < ε → ∃ z ∈ S, 0 < ‖z‖ ∧ ‖z‖ < ε) →
    ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * D ^ n * (n.factorial : ℝ)

def gevreyTruncate : Prop :=
  ∀ (S : Set ℂ) (F : ℂ → ℂ) (a : ℕ → ℂ) (C D r : ℝ),
    0 < C → 0 < D → 0 < r → Bound S F a C D r →
    Decays S (fun z => F z - ∑ n ∈ Finset.range ⌊1 / (2 * D * ‖z‖)⌋₊, a n * z ^ n)

def gevreyDifference : Prop :=
  ∀ (S T : Set ℂ) (F G : ℂ → ℂ) (a : ℕ → ℂ),
    GevreySpec.UniformGevreyOne S F a → GevreySpec.UniformGevreyOne T G a →
    Decays (S ∩ T) (fun z => F z - G z)

def gevreyExp : Prop :=
  ∀ γ : ℝ, 0 ≤ γ → γ < Real.pi / 2 →
    0 < 1 / Real.cos γ ∧
    Bound {z | |Complex.arg z| ≤ γ} (fun z => Complex.exp (-1 / z))
      (fun _ => 0) 1 (1 / Real.cos γ) 1 ∧
    GevreySpec.UniformGevreyOne {z | |Complex.arg z| ≤ γ}
      (fun z => Complex.exp (-1 / z)) (fun _ => 0)

end
end JointExpansions.AN15.FlatSpec
