import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpTorsion
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.KernelDefs

open Filter
open scoped Topology

namespace OrdinaryV89.SpectralDenominatorSpec

open LocalUniformity SpRecordsSpec SpTorsionSpec

universe u v w z s

/-- Companion Appendix E.2 at the width adopted in Section 28, along a family of split graphs with diverging scale.
The nilmanifold is chosen at each index and the filtration degrees have a
fixed bound. The conclusion counts records with their original multiplicities. -/
def spectralDenominatorStatement : Prop :=
  ∀ k : ℕ, ∃ K : ℕ,
    ∀ (D : ℕ) (C : PositionBounds) (bg BT : ℝ) (Bsplit : ℕ),
    SpScaleSpec.IsGraphExponent D OrdinaryV89.delta0 bg →
    ∀ (ι : Type s) (l : Filter ι)
      (N : ι → NilpotentLieGroup.{u,v}) (k' d : ι → ℕ)
      (X : ∀ i, FilteredNilmanifold (N i) (k' i))
      (V : ι → Type w) (E : ι → Type z)
      [∀ i, Fintype (V i)] [∀ i, Fintype (E i)] [∀ i, Nonempty (V i)]
      (G : ∀ i, ComparisonGraph (X i) (d i) (V i) (E i) C)
      (A : ∀ i, Lift (G i)) (ρ : ∀ i, V i → ℝ → (N i).G) (m : ∀ i, V i → ℕ)
      (δ : ι → ℝ),
      let scale i := SpScaleSpec.N (G i).Y (G i).windows.length
      let S i := Real.log (scale i)
      (∀ i, k' i ≤ k) →
      Tendsto scale l atTop →
      (∀ᶠ i in l, (S i) ^ bg ≤ (G i).T ∧ (G i).T ≤ (S i) ^ BT ∧ 0 < δ i ∧
        SplitSamples (G i) (A i) (ρ i) (m i) ∧
        (∀ a, (m i a : ℝ) ≤ (scale i) ^ Bsplit) ∧
        ∀ a, δ i * (primeCount (G i).T : ℝ) ^ 2 ≤
          (edgeCount (G i).incidence {a} Finset.univ : ℝ)) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ i in l,
        ((G i).J₀ : ℝ) ≤ (S i) ^ ε ∧ (δ i)⁻¹ ≤ (S i) ^ ε) →
      Tendsto (fun i => GramSpec.kappa OrdinaryV89.delta0 (scale i) (G i).T *
        (S i) ^ (2 * (SpScaleSpec.A1 D : ℝ))) l (𝓝 0) →
      ∀ᶠ i in l, ∃ root : V i,
        (∀ a, m i a ≤ m i root) ∧ (m i root : ℝ) ≤ (S i) ^ K ∧
        (∀ e, Retained (G i).incidence (m i root) e →
          Retained (G i).incidence (m i root) ((G i).incidence.reverse e)) ∧
        ∀ a : Component (G i).incidence (m i root) root,
          m i a.val = m i root ∧
          δ i * (primeCount (G i).T : ℝ) ^ 2 / 2 ≤
            (retainedDegree (G i).incidence (m i root) a.val : ℝ)

end OrdinaryV89.SpectralDenominatorSpec
