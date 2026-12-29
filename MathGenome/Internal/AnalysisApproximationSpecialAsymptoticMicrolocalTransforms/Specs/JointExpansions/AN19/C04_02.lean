import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ConeConvolution

open TopologicalSpace
namespace JointExpansions.AN19.C04_02.Expected

def shrink : Prop :=
  ∀ {n : ℕ} (v : DistributionSpace (n := n) ⊤) (h : IsCompact (relativeSupport v))
    (ψ : TestSpace (n := n) ⊤) (Γ Δ : Set (E n)), JointAnalysis.AN11.IsOpenCone Γ →
    (∀ ξ ∈ Δ, ∀ t : ℝ, 0 < t → t • ξ ∈ Δ) →
    closure (Δ ∩ Metric.sphere 0 1) ⊆ Γ →
    (∀ s : ℝ, weightedSquareFiniteOn s (compactFourier v h) Γ →
      weightedSquareFiniteOn s (localizedFourier v ψ) Δ) ∧
    ((∀ s : ℝ, weightedSquareFiniteOn s (compactFourier v h) Γ) →
      rapidOn (localizedFourier v ψ) Δ)

def changeCutoff : Prop :=
  ∀ {n : ℕ} {Ω : Opens (E n)} (u : DistributionSpace Ω) (χ a : TestSpace Ω),
    (∀ x ∈ tsupport a, χ x ≠ 0) →
    ∃ b : TestSpace (n := n) ⊤, (∀ x, b x = a x / χ x) ∧
      localizedFourier u a = localizedFourier (JointAnalysis.AN11.localize u χ) b ∧
      ∀ Γ Δ : Set (E n), JointAnalysis.AN11.IsOpenCone Γ →
      (∀ ξ ∈ Δ, ∀ t : ℝ, 0 < t → t • ξ ∈ Δ) →
      closure (Δ ∩ Metric.sphere 0 1) ⊆ Γ →
      (∀ s : ℝ, weightedSquareFiniteOn s (localizedFourier u χ) Γ →
        weightedSquareFiniteOn s (localizedFourier u a) Δ) ∧
      ((∀ s : ℝ, weightedSquareFiniteOn s (localizedFourier u χ) Γ) →
        rapidOn (localizedFourier u a) Δ)

end JointExpansions.AN19.C04_02.Expected
