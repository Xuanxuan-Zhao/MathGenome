import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.FredholmContinuation

open MeasureTheory Filter Topology
namespace JointExpansions.AN19

abbrev ResolventOp := spaceL2 →L[ℂ] spaceL2

def actsBy (v : E 3 → ℂ) (M : ResolventOp) : Prop :=
  ∀ f, ∀ᵐ x ∂volume, M f x = v x * f x

def cutContinuation (V ψ : E 3 → ℂ) (T : ℂ → ResolventOp) : Prop :=
  finitePrincipalParts T ∧
  ∀ᶠ τ : ℝ in atTop, ∀ᶠ z : ℂ in 𝓝 ((τ : ℂ) * Complex.I),
    ∃ S : ResolventOp, isSchrodingerInverse V z S ∧
      ∀ f g : spaceL2, (∀ᵐ x ∂volume, g x = ψ x * f x) →
        ∀ᵐ x ∂volume, T z f x = ψ x * S g x

/-- Nonremovability of the punctured meromorphic germ. -/
def cutPole (T : ℂ → ResolventOp) (a : ℂ) : Prop :=
  ¬ ∃ H : ℂ → ResolventOp, AnalyticAt ℂ H a ∧ T =ᶠ[𝓝[≠] a] H

def Expected.cutResolvent : Prop :=
  ∀ (V : E 3 → ℂ), AEStronglyMeasurable V volume →
    (∃ C : ℝ, ∀ᵐ x ∂volume, ‖V x‖ ≤ C) →
  ∀ (s : Set (E 3)), IsCompact s → (∀ᵐ x ∂volume, x ∉ s → V x = 0) →
  ∀ ψ : E 3 → ℂ, Continuous ψ → HasCompactSupport ψ →
    (∃ T, cutContinuation V ψ T) ∧
    (∀ B : Set (E 3), MeasurableSet B → Bornology.IsBounded B →
      s ⊆ B → tsupport ψ ⊆ B →
      ∃ (K : ℂ → restrictedL2 B →L[ℂ] restrictedL2 B)
        (M : restrictedL2 B →L[ℂ] restrictedL2 B)
        (R : spaceL2 →L[ℂ] restrictedL2 B) (L : restrictedL2 B →L[ℂ] spaceL2),
        (∀ z, isRestrictedGreen B z (K z)) ∧
        (∀ f, ∀ᵐ x ∂volume.restrict B, M f x = V x * f x) ∧
        (∀ f, ∀ᵐ x ∂volume.restrict B, R f x = ψ x * f x) ∧
        (∀ f, ∀ᵐ x ∂volume, L f x = ψ x * f x) ∧
        cutContinuation V ψ (fun z =>
          L.comp ((Ring.inverse (1 + K z * M)).comp ((K z).comp R)))) ∧
    (∀ T U, cutContinuation V ψ T → cutContinuation V ψ U →
      ∀ a : ℂ, T =ᶠ[𝓝[≠] a] U) ∧
    ∀ χ : E 3 → ℂ, Continuous χ → HasCompactSupport χ →
      (∀ᵐ x ∂volume, χ x * V x = V x) →
      ∀ T U, cutContinuation V ψ T → cutContinuation V χ U →
      (∃ (P W : ResolventOp) (A D F J : ℂ → ResolventOp),
        actsBy ψ P ∧ actsBy V W ∧
        AnalyticOnNhd ℂ A Set.univ ∧ AnalyticOnNhd ℂ D Set.univ ∧
        AnalyticOnNhd ℂ F Set.univ ∧ AnalyticOnNhd ℂ J Set.univ ∧
        (∀ z R, isFreeInverse z R → A z = P * R * P ∧
          D z = P * R * W ∧ F z = W * R * P ∧ J z = P * R * W * R * P) ∧
        ∀ a : ℂ, ∀ᶠ z in 𝓝[≠] a,
          T z = A z - J z + D z * U z * F z) ∧
      (∀ a, cutPole T a → cutPole U a) ∧
      ((∀ᵐ x ∂volume, ψ x * V x = V x) → ∀ a, cutPole T a ↔ cutPole U a)

end JointExpansions.AN19
