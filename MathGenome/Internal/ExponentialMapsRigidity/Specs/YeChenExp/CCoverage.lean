import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CNesting

noncomputable section

open Filter Function Set
open scoped Topology

namespace Specs.YeChenExp.CCoverage

open CAnnulusDef CReturnDef

/-- Lemma 4.3(ii). A graph is taken on the prescribed bounded vertical interval
and then intersected with the test rectangle. Each member of its finite closed
interval cover admits a smooth representative up to its endpoints. -/
def annulusCoverage_type : Prop :=
  ∀ {ι : Type} {l : Ultrafilter ι} {f : ℂ → ℂ} {I : Set ℝ}
    {chart : ι → ℂ → ℂ} {p q : ι → ℕ} {a b α γ : ℝ},
    ReturnData l f I chart p q a b → IsAnnulusInterval I α γ →
    ∃ (U V : ι → Set ℂ) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧
      ∀ x ∈ Ioo α γ, ∀ C > (0 : ℝ), ∀ s t : ℝ, α < s → s ≤ t → t < γ →
        ∀ R > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ i in l.toFilter,
          ∀ (u : ℕ), (u : ℝ) ≤ C * (returnTime (p i) (q i) : ℝ) →
          ∀ j : ℤ,
            let H := returnHeight (p i) (q i) a b
            let B := annulusBaseHeight (p i) (q i) a b j
            let Φ := annulusPhi f (chart i) (U i) (V i) (p i) (q i) a b
            let Ψ := fun x y => (f^[u]) (Φ x y)
            let Ξ := fun z => (f^[u]) (annulusIterateChart f (chart i) (p i) (q i) j z)
            let D := annulusInnerDisk Φ
            let A := annulusInnerDisk Ψ
            let K := returnRectangle s t (-R) R
            Topology.IsEmbedding (annulusCylinderMap Ψ α γ) ∧
            IsAnnulusInwardSign α γ D σ ∧ IsAnnulusInwardSign α γ A σ ∧
            (∀ z ∈ K, ∃ (X Y : ℝ), X ∈ Ioo α γ ∧
              |X - z.re| < ε ∧ |Y - z.im| < ε ∧ Ψ X (↑(B + Y) : AddCircle H) = Ξ z) ∧
            (∃ g : ℝ → ℝ, ContinuousOn g (Icc (-R) R) ∧
              (∀ y ∈ Icc (-R) R, |g y - x| < ε ∧
                Ξ ⟨g y, y⟩ ∈ annulusCrossSection Ψ x) ∧
              (∃ (n : ℕ) (lo hi : Fin n → ℝ) (branch : Fin n → ℝ → ℝ),
                (∀ y ∈ Icc (-R) R, ∃ k, y ∈ Icc (lo k) (hi k)) ∧
                (∀ k, Icc (lo k) (hi k) ⊆ Icc (-R) R ∧
                  EqOn (branch k) g (Icc (lo k) (hi k)) ∧
                  ∀ y ∈ Icc (lo k) (hi k),
                    ContDiffAt ℝ 1 (branch k) y ∧ |deriv (branch k) y| < ε)) ∧
              ∀ z ∈ K, Ξ z ∈ annulusCrossSection Ψ x ↔ z.re = g z.im) ∧
            ∀ z ∈ K,
              ε ≤ σ * (z.re - x) → Ξ z ∈ (f^[u]) '' D x

end Specs.YeChenExp.CCoverage
