import MathGenome.Internal.VariationalMethods.Specs.VariationalNotes.Flux.LpDuality

open MeasureTheory
open scoped ENNReal

namespace NotesR057.P106.U014

/-- R057-P1-06-014. Native Lp uses the restricted measure directly, so equality
of restrictions identifies the entire pairing, including its domain and codomain. -/
def Statement : Prop :=
  ∀ (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))), volume Ω < ∞ →
    ∀ (p : ℝ) (hp : 1 < p),
    let E := EuclideanSpace ℝ (Fin d)
    let μ := volume.restrict Ω
    let P := ENNReal.ofReal p
    let Q := ENNReal.ofReal (p / (p - 1))
    letI : ENNReal.HolderConjugate P Q :=
      (Real.HolderConjugate.conjExponent hp).ennrealOfReal
    letI : Fact (1 ≤ P) := ⟨ENNReal.HolderConjugate.one_le P Q⟩
    letI : Fact (1 ≤ Q) := ⟨ENNReal.HolderConjugate.one_le Q P⟩
    (∀ Ω' : Set E, Ω =ᵐ[volume] Ω' → μ = volume.restrict Ω' ∧ volume Ω' < ∞) ∧
    (d = 0 → Subsingleton E) ∧
    (d = 0 ∨ volume Ω = 0 →
      Subsingleton (Lp E P μ) ∧ Subsingleton (Lp E Q μ) ∧
      Subsingleton (Lp E P μ →L[ℝ] ℝ)) ∧
    ∃ T : Lp E Q μ ≃ₗᵢ[ℝ] (Lp E P μ →L[ℝ] ℝ),
      (∀ (σ : Lp E Q μ) (v : Lp E P μ),
        Integrable (fun x => inner ℝ (σ x) (v x)) μ ∧
        T σ v = ∫ x, inner ℝ (σ x) (v x) ∂μ) ∧
      (∀ L : Lp E P μ →L[ℝ] ℝ, ∃! σ : Lp E Q μ,
        (∀ v : Lp E P μ, L v = ∫ x, inner ℝ (σ x) (v x) ∂μ) ∧ ‖σ‖ = ‖L‖) ∧
      (∀ σ τ : Lp E Q μ,
        (∀ v : Lp E P μ, (∫ x, inner ℝ (σ x) (v x) ∂μ) =
          ∫ x, inner ℝ (τ x) (v x) ∂μ) ↔ (σ : E → E) =ᵐ[μ] (τ : E → E))

end NotesR057.P106.U014
