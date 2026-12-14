import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.OperatorIdentities

open Filter

namespace LocalUniformity.ChangeOfScaleSpec

open DownSpec QuantSpec WeightMomSpec PairingSpec

noncomputable section

/-- One change of scale (§7.2), uniformly over the input vector and test.
The output range enlarges the normalized interval at each end by
(C m_* u) in logarithmic coordinates. -/
def oneChangeOfScaleStatement.{w} : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∃ C : ℝ, 0 ≤ C ∧
    ∀ {ι : Type w} (l : Filter ι) (t h P X Y R : ι → ℝ)
      (band old : ι → Finset ℕ) (ν μ : ι → ℕ → ℝ) (useOld : Bool)
      (α : ι → ℕ → ℂ) (A B : ℝ)
      {G : NilpotentLieGroup.{0,0}} {k d : ℕ} {M : FilteredNilmanifold G k}
      (basis : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ),
      AtomSpec.IsFixedObservable basis F →
      LocalScale l t h P X band ν →
      (useOld = true → PreviousPrimeBand l t h R old μ) →
      (∀ᶠ i in l, bandLaw (t i) (P i) (band i) (ν i) ∧ ∀ p ∈ band i, ‖α i p‖ ≤ 1) →
      0 < A → A ≤ B →
      (∀ᶠ i in l, 0 < Y i) →
      (∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in l,
        X i * Real.log (X i) ^ (-K) ≤ Y i ∧ Y i ≤ X i * Real.log (X i) ^ K) →
      ∀ᶠ i in l,
        let θ := h i / Y i
        let W := previousGridWeight (oldLaw useOld old μ i)
        let D : Representative → Representative := down (band i) (ν i) (α i)
        let Δ := C * wordBudget (t i) * bandWidth (t i)
        ∀ f₀ a : Representative,
          finiteNorm θ W f₀ →
          sampleNorm θ W f₀ ≤ t i ^ (1 / 100 : ℝ) →
          isUnitTest F θ (Y i) (P i) 1 A B a →
          (1 / 2 : ℝ) * t i ^ (-1 / 100 : ℝ) ≤ ‖pairing θ W f₀ (D a)‖ →
          ∃ b : Representative,
            isUnitTest F θ (Y i) (P i) s (A * Real.exp (-Δ)) (B * Real.exp Δ) b ∧
              Real.exp (-(t i ^ (1 / 4 : ℝ))) ≤ ‖pairing θ W f₀ (D^[s] b)‖

end
end LocalUniformity.ChangeOfScaleSpec
