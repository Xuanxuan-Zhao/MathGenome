import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.InitialResolvent
import Mathlib.Analysis.Meromorphic.Basic

open MeasureTheory Filter Topology
namespace JointExpansions.AN19

/-- A Laurent expansion on a deleted neighborhood. Zero principal parts
are allowed, including at removable singularities of a cutoff. -/
def finitePrincipalParts {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (F : ℂ → X →L[ℂ] X) : Prop :=
  MeromorphicOn F Set.univ ∧ ∀ a : ℂ,
    ∃ (m : ℕ) (c : ℕ → X →L[ℂ] X) (H : ℂ → X →L[ℂ] X),
      AnalyticAt ℂ H a ∧ (∀ k < m, FiniteDimensional ℂ (c k).range) ∧
      ∀ᶠ z in 𝓝[≠] a, F z = H z +
        ∑ k ∈ Finset.range m, ((z - a) ^ (k+1))⁻¹ • c k

def Expected.fredholmContinuation : Prop :=
  ∀ (B : Set (E 3)), MeasurableSet B → Bornology.IsBounded B →
  ∀ (V : E 3 → ℂ), AEStronglyMeasurable V volume →
    (∃ C : ℝ, ∀ᵐ x ∂volume, ‖V x‖ ≤ C) →
    (∀ᵐ x ∂volume, x ∉ B → V x = 0) →
  ∀ (χ : E 3 → ℂ), MemLp χ ⊤ volume → (∀ᵐ x ∂volume, x ∉ B → χ x = 0) →
    ∃ (K : ℂ → restrictedL2 B →L[ℂ] restrictedL2 B)
      (M : restrictedL2 B →L[ℂ] restrictedL2 B)
      (R : spaceL2 →L[ℂ] restrictedL2 B) (L : restrictedL2 B →L[ℂ] spaceL2),
      (∀ z, isRestrictedGreen B z (K z)) ∧ AnalyticOnNhd ℂ K Set.univ ∧
      (∀ f, ∀ᵐ x ∂volume.restrict B, M f x = V x * f x) ∧
      (∀ f, ∀ᵐ x ∂volume.restrict B, R f x = χ x * f x) ∧
      (∀ f, ∀ᵐ x ∂volume, L f x = χ x * f x) ∧
      let F := fun z => 1 + K z * M
      let G := fun z => Ring.inverse (F z)
      let T := fun z => L.comp ((G z).comp ((K z).comp R))
      finitePrincipalParts G ∧ finitePrincipalParts T ∧
      ∀ᶠ τ : ℝ in atTop, ∀ᶠ z : ℂ in 𝓝 ((τ : ℂ) * Complex.I),
        IsUnit (F z) ∧ ∃ S : spaceL2 →L[ℂ] spaceL2, isSchrodingerInverse V z S ∧
          ∀ f g : spaceL2, (∀ᵐ x ∂volume, g x = χ x * f x) →
            ∀ᵐ x ∂volume, T z f x = χ x * S g x

end JointExpansions.AN19
