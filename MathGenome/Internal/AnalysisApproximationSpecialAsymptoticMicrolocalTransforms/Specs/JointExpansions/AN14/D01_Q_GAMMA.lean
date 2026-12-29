import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

open Filter Set Topology
namespace JointExpansions.AN14.Specs
noncomputable section

def qGammaType := ℝ → ℝ → ℝ

def qBracket (q x : ℝ) := (1 - q ^ x) / (1 - q)

def qGamma (q x : ℝ) :=
  (1 - q) ^ (1 - x) *
    (∏' j : ℕ, (1 - q * q ^ j)) / (∏' j : ℕ, (1 - q ^ x * q ^ j))

def positiveQGamma : Prop :=
  (∀ q : ℝ, 0 < q → q < 1 →
    (∀ x : ℝ, 0 < x → 0 < qGamma q x) ∧
    ConvexOn ℝ (Ioi 0) (Real.log ∘ qGamma q) ∧
    qGamma q 1 = 1 ∧
    ∀ x : ℝ, 0 < x → qGamma q (x + 1) = qBracket q x * qGamma q x) ∧
  ∀ x : ℝ, 0 < x → Tendsto (fun q => qGamma q x) (𝓝[<] 1) (𝓝 (Real.Gamma x))

end
end JointExpansions.AN14.Specs
