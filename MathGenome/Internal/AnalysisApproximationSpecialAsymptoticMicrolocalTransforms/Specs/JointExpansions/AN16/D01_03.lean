import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.HarmonicConvergence

noncomputable section
open MeasureTheory Set JointExpansions.AN19
open scoped ContDiff
namespace JointExpansions.AN16.Expected

def sphericalHarmonicExpansion : Prop :=
  harmonicDimension ∧ HarmonicBasis.dimension ∧ SphereCalculus.eigenvalue ∧
  ∃ h : IsHilbertSum ℂ (fun l => harmonicL2 l) (fun l => (harmonicL2 l).subtypeₗᵢ),
    ∀ u : SphereL2,
    let v := fun l => (h.linearIsometryEquiv u l).val
    let rapid := ∀ N : ℕ, ∃ C : ℝ, ∀ l : ℕ, ((l : ℝ) + 1)^N * ‖v l‖ ≤ C
    HasSum v u ∧
    ((∃ F : Direction 3 → ℂ, ⇑u =ᵐ[sphereAreaProb] F ∧
      ContDiffOn ℝ ∞ (radialExtension F) {0}ᶜ) ↔ rapid) ∧
    (rapid → ∀ f : ℕ → Direction 3 → ℂ, (∀ l, f l ∈ sphericalHarmonics l) →
      (∀ l, ⇑(v l) =ᵐ[sphereAreaProb] f l) →
      ∃ F : Direction 3 → ℂ, ⇑u =ᵐ[sphereAreaProb] F ∧
        ContDiffOn ℝ ∞ (radialExtension F) {0}ᶜ ∧
        (∀ x, HasSum (fun l => f l x) (F x)) ∧
        ∀ (d : ℕ) (q : E d → E 3) (U : Set (E d)), IsOpen U →
          ContDiffOn ℝ ∞ q U → (∀ x ∈ U, q x ≠ 0) →
          ∀ k : ℕ, (∀ K ⊆ U, IsCompact K → ∃ b : ℕ → ℝ, Summable b ∧
            ∀ l x, x ∈ K → ‖iteratedFDeriv ℝ k (radialExtension (f l) ∘ q) x‖ ≤ b l) ∧
            ∀ x ∈ U, HasSum (fun l => iteratedFDeriv ℝ k (radialExtension (f l) ∘ q) x)
              (iteratedFDeriv ℝ k (radialExtension F ∘ q) x))

end JointExpansions.AN16.Expected
