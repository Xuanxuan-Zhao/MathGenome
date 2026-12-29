import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.HarmonicBasis

noncomputable section
open MeasureTheory Set JointExpansions.AN19
open scoped ContDiff
namespace JointExpansions.AN16.Expected

/-- Normal convergence of every rotation series and every derivative in smooth
parametrizations. Taking q to be a sphere chart inverse gives chart convergence,
and the identity gives convergence of radial extensions off zero. -/
def harmonicConvergence : Prop :=
  ∀ (f : ℕ → Direction 3 → ℂ) (u : ℕ → SphereL2),
    (∀ l, f l ∈ sphericalHarmonics l) →
    (∀ l, ⇑(u l) =ᵐ[sphereAreaProb] f l) →
    (∀ N : ℕ, ∃ C : ℝ, ∀ l : ℕ, ((l : ℝ) + 1)^N * ‖u l‖ ≤ C) →
    ∃ (F : Direction 3 → ℂ) (v : SphereL2),
      HasSum u v ∧ ⇑v =ᵐ[sphereAreaProb] F ∧
      ContDiffOn ℝ ∞ (radialExtension F) {0}ᶜ ∧
      (∀ js : List (Fin 3),
        (∃ b : ℕ → ℝ, Summable b ∧ ∀ l x, ‖js.foldr rotationDeriv (f l) x‖ ≤ b l) ∧
        ∀ x, HasSum (fun l => js.foldr rotationDeriv (f l) x) (js.foldr rotationDeriv F x)) ∧
      ∀ (d : ℕ) (q : E d → E 3) (U : Set (E d)), IsOpen U →
        ContDiffOn ℝ ∞ q U → (∀ x ∈ U, q x ≠ 0) →
        ∀ k : ℕ, (∀ K ⊆ U, IsCompact K → ∃ b : ℕ → ℝ, Summable b ∧
          ∀ l x, x ∈ K → ‖iteratedFDeriv ℝ k (radialExtension (f l) ∘ q) x‖ ≤ b l) ∧
          ∀ x ∈ U, HasSum (fun l => iteratedFDeriv ℝ k (radialExtension (f l) ∘ q) x)
            (iteratedFDeriv ℝ k (radialExtension F ∘ q) x)

end JointExpansions.AN16.Expected
