import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CCoverage

noncomputable section

open Filter Function Set

namespace Specs.YeChenExp.CAnnulus

open CAnnulusDef CReturnDef CNesting

/-- Rectangle coverage, the section graph, and the positive inward margin in
the iterated annulus. -/
def AnnulusChartOn {H : ℝ} (Φ : ℝ → AddCircle H → ℂ) (F Ξ : ℂ → ℂ)
    (B α γ σ x s t R ε : ℝ) : Prop :=
  let Ψ := fun X y => F (Φ X y)
  let K := returnRectangle s t (-R) R
  (∀ z ∈ K, ∃ (X Y : ℝ), X ∈ Ioo α γ ∧ |X - z.re| < ε ∧ |Y - z.im| < ε ∧
    Ψ X (↑(B + Y) : AddCircle H) = Ξ z) ∧
  (∃ g : ℝ → ℝ, ContinuousOn g (Icc (-R) R) ∧
    (∀ y ∈ Icc (-R) R, |g y - x| < ε ∧ Ξ ⟨g y, y⟩ ∈ annulusCrossSection Ψ x) ∧
    (∃ (n : ℕ) (lo hi : Fin n → ℝ) (branch : Fin n → ℝ → ℝ),
      (∀ y ∈ Icc (-R) R, ∃ k, y ∈ Icc (lo k) (hi k)) ∧
      (∀ k, Icc (lo k) (hi k) ⊆ Icc (-R) R ∧
        EqOn (branch k) g (Icc (lo k) (hi k)) ∧
        ∀ y ∈ Icc (lo k) (hi k), ContDiffAt ℝ 1 (branch k) y ∧ |deriv (branch k) y| < ε)) ∧
    ∀ z ∈ K, Ξ z ∈ annulusCrossSection Ψ x ↔ z.re = g z.im) ∧
  ∀ z ∈ K, ε ≤ σ * (z.re - x) → Ξ z ∈ F '' annulusInnerDisk Φ x

/-- The embedded annulus lemma. The branches and inward sign work on the
prescribed compact interval and its restrictions. Both fixed sections in the
disk inclusion may lie at the ends of the prescribed interval. -/
def annulus_type : Prop :=
  ∀ {ι : Type} {l : Ultrafilter ι} {f : ℂ → ℂ} {I : Set ℝ}
    {chart : ι → ℂ → ℂ} {p q : ι → ℕ} {a b α₀ γ₀ : ℝ},
    ReturnData l f I chart p q a b → IsAnnulusInterval I α₀ γ₀ →
    ∃ (U V : ι → Set ℂ) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧
      let Φ := fun i => annulusPhi f (chart i) (U i) (V i) (p i) (q i) a b
      (∀ C > (0 : ℝ), ∀ᶠ i in l.toFilter,
        ∀ u : ℕ, (u : ℝ) ≤ C * returnTime (p i) (q i) →
          AnnulusNestingOn (Φ i) (f^[u]) α₀ γ₀ σ) ∧
      (∀ α γ : ℝ, Icc α γ ⊆ Icc α₀ γ₀ →
        ∀ x ∈ Ioo α γ, ∀ C > (0 : ℝ), ∀ s t : ℝ, α < s → s ≤ t → t < γ →
          ∀ R > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ i in l.toFilter,
            ∀ u : ℕ, (u : ℝ) ≤ C * returnTime (p i) (q i) → ∀ j : ℤ,
              AnnulusChartOn (Φ i) (f^[u])
                (fun z => (f^[u]) (annulusIterateChart f (chart i) (p i) (q i) j z))
                (annulusBaseHeight (p i) (q i) a b j) α γ σ x s t R ε) ∧
      (∀ α γ : ℝ, Icc α γ ⊆ Icc α₀ γ₀ →
        ∀ s t : ℝ, α < s → s ≤ t → t < γ →
          ∀ C > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ i in l.toFilter,
            ∀ u : ℕ, (u : ℝ) ≤ C * returnTime (p i) (q i) →
              returnGCD (p i) (q i) ∣ u →
              ∀ x ∈ Icc s t, ∀ y : AddCircle (returnHeight (p i) (q i) a b),
                ∃ X ∈ Ioo α γ, ∃ Y : AddCircle (returnHeight (p i) (q i) a b),
                  |X - x| < ε ∧ Φ i X Y = (f^[u]) (Φ i x y)) ∧
      (∀ x ∈ Icc α₀ γ₀, ∀ x' ∈ Icc α₀ γ₀, 0 < σ * (x' - x) →
        ∀ C > (0 : ℝ), ∀ᶠ i in l.toFilter,
          ∀ u : ℕ, (u : ℝ) ≤ C * returnTime (p i) (q i) →
            returnGCD (p i) (q i) ∣ u →
            (f^[u]) '' closure (annulusInnerDisk (Φ i) x') ⊆ annulusInnerDisk (Φ i) x)

end Specs.YeChenExp.CAnnulus
