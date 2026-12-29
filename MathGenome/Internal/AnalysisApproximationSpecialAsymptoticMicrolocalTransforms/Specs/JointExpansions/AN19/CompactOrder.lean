import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SobolevData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.CompactTransform

open TopologicalSpace
open P102.U4 (testToSchwartz coefficientTestProduct)
namespace JointExpansions.AN19.CompactOrder.Expected

def compact : Prop :=
  ∀ {n : ℕ} (u : DistributionSpace (n := n) ⊤) (h : IsCompact (relativeSupport u))
    (C M : ℝ), (∀ ξ, ‖compactFourier u h ξ‖ ≤ C * rho ξ ^ M) →
    ∃ T : Tempered n, (∀ φ, T (testToSchwartz n ℂ φ) = u φ) ∧
      ∀ N : ℝ, M + n / 2 < N →
        isSobolevRepresentative (-N) T (compactFourier u h) ∧ memSobolev (-N) T

def localized : Prop :=
  ∀ {n : ℕ} {Ω : Opens (E n)} (u : DistributionSpace Ω) (χ : TestSpace Ω),
    ∃ K : ℕ, ∃ T : Tempered n,
      (∀ ψ, T ψ = u (coefficientTestProduct ⟨ψ, ψ.smooth'.contDiffOn⟩ χ)) ∧
      ∀ N : ℝ, K ≤ N →
        isSobolevRepresentative (-N) T (localizedFourier u χ) ∧ memSobolev (-N) T

def patches : Prop :=
  ∀ {ι : Type} [Finite ι] {n : ι → ℕ} {Ω : ∀ i, Opens (E (n i))}
    (u : ∀ i, DistributionSpace (Ω i)) (χ : ∀ i, TestSpace (Ω i)),
    ∃ K : ℕ, ∀ i, ∃ T : Tempered (n i),
      (∀ ψ, T ψ = u i (coefficientTestProduct ⟨ψ, ψ.smooth'.contDiffOn⟩ (χ i))) ∧
      ∀ N : ℝ, K ≤ N →
        isSobolevRepresentative (-N) T (localizedFourier (u i) (χ i)) ∧ memSobolev (-N) T

end JointExpansions.AN19.CompactOrder.Expected
