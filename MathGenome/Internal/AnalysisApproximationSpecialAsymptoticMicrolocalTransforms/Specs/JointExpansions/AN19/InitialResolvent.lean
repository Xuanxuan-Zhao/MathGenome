import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D04_06

open MeasureTheory Filter Topology
namespace JointExpansions.AN19.Expected

/-- The initial open set for the perturbed resolvent. We allow complex
potentials and arbitrary bounded measurable B. Any cutoff supported in B
is covered since the comparison holds on all zero-extended data. -/
def initialResolvent : Prop :=
  ∀ (B : Set (E 3)), MeasurableSet B → Bornology.IsBounded B →
  ∀ (V : E 3 → ℂ), AEStronglyMeasurable V volume →
    (∃ C : ℝ, ∀ᵐ x ∂volume, ‖V x‖ ≤ C) →
    (∀ᵐ x ∂volume, x ∉ B → V x = 0) →
    ∃ M : restrictedL2 B →L[ℂ] restrictedL2 B,
      (∀ f, ∀ᵐ x ∂volume.restrict B, M f x = V x * f x) ∧
      ∀ᶠ τ : ℝ in atTop, ∀ᶠ k : ℂ in 𝓝 ((τ : ℂ) * Complex.I),
        (∃ R : spaceL2 →L[ℂ] spaceL2, isFreeInverse k R ∧ ‖R‖ ≤ (k.im ^ 2)⁻¹) ∧
        ∃ S : spaceL2 →L[ℂ] spaceL2, isSchrodingerInverse V k S ∧
          ∀ K : restrictedL2 B →L[ℂ] restrictedL2 B, isRestrictedGreen B k K →
            ‖K‖ ≤ (k.im ^ 2)⁻¹ ∧
            ∃ U : (restrictedL2 B →L[ℂ] restrictedL2 B)ˣ,
              ↑U = 1 + K * M ∧
              ∀ (f : restrictedL2 B) (F : spaceL2),
                ⇑F =ᵐ[volume] B.indicator (⇑f) →
                ⇑(S F) =ᵐ[volume.restrict B] ⇑((↑(U⁻¹) : restrictedL2 B →L[ℂ] restrictedL2 B) (K f))

end JointExpansions.AN19.Expected
