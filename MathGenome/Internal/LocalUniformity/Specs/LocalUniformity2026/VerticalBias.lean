import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Fiber
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvSize
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Quant
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.VerticalModels
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvVertical

open MeasureTheory

namespace LocalUniformity.VerticalBiasSpec

universe u v
noncomputable section

open StateSpec FiberSpec InvSizeSpec

/-- The translated local integer window from (6.4). -/
def gridSamples (T : TranslatedGrids) (p : ↑T.labels) : Finset ℤ := by
  classical
  exact (Finset.Icc 0 (T.N : ℤ)).filter (gridWindow T p)

/-- The residual pairing in (6.4), without the previous-band arithmetic weight.
The prime law is the law of the full band, and the sum is restricted to the
labels on which the family is defined. -/
def residualPairing {G G' : NilpotentLieGroup.{u,v}} {k l d Q₀ : ℕ}
    {X : FilteredNilmanifold G k} {X' : FilteredNilmanifold G' l}
    {T : TranslatedGrids} {B : AdaptedIntegralBasis X d}
    {F : X.Quotient → ℂ} {a : ↑T.labels → IntegerSequence}
    (A : Family T B F a Q₀) (L : Cover A)
    (μ : @Measure (Fibre L) (borel _)) (ν : ℕ → ℝ)
    (Φ : X'.Quotient → ℂ) (g' : X'.AdaptedPolynomial) : ℂ :=
  ∑ p : ↑T.labels, ((ν p.val * (p.val : ℝ) / T.V : ℝ) : ℂ) *
    ∑ m ∈ gridSamples T p, (a p m - averagedAtom A L.star L.plus L.samples μ p m) *
      conjugate (Φ (QuotientGroup.mk
        (FilteredLieGroup.AdaptedPolynomial.eval g' (gridSubstitution T p m))))

open VerticalModelsSpec InvVerticalSpec InvPolySpec

/-- The first point of the retained integer progression is `offset + step`. -/
def progressionIndex (offset : ℤ) (step : ℕ) {n : ℕ} (j : Fin n) : ℤ :=
  offset + (step : ℤ) * ((j.val : ℤ) + 1)

/-- Extract a biased central character on a quotient in the prescribed tower.
The second test and both original trajectories are evaluated at the actual
retained indices, with only the first trajectory projected to the quotient. -/
def biasStatement : Prop :=
  ∀ k l a₀ : ℕ, ∃ c b : ℕ, ∀ τ : ℝ, 2 ≤ τ →
    ∀ {G G' : NilpotentLieGroup.{u,v}} {d f M Q₀ Q₁ : ℕ}
      {X : FilteredNilmanifold G k} {X' : FilteredNilmanifold G' l}
      {T : TranslatedGrids} (B : AdaptedIntegralBasis X d) (B' : AdaptedIntegralBasis X' f)
      (F : X.Quotient → ℂ) (Φ : X'.Quotient → ℂ) (g' : X'.AdaptedPolynomial)
      (a : ↑T.labels → IntegerSequence),
    1 ≤ M → Q₀ ≤ M → ControlledCount τ a₀ d → ControlledCount τ a₀ f →
    (M : ℝ) ≤ Q τ a₀ → (Q₁ : ℝ) ≤ Q τ a₀ →
    ChartSpec.RationalBasis B.basis M → ChartSpec.RationalBasis B'.basis M →
    (∀ x, ‖F x‖ ≤ 1) → (∀ x y, ‖F x - F y‖ ≤ (M : ℝ) * B.quotientDistance x y) →
    (∀ x, ‖Φ x‖ ≤ 1) → (∀ x y, ‖Φ x - Φ y‖ ≤ (M : ℝ) * B'.quotientDistance x y) →
    |(T.N : ℝ) - T.V| ≤ 1 → Q τ b ≤ T.P → τ ^ b ≤ Real.log (T.V / T.P) →
    ∀ (band : Finset ℕ) (ν : ℕ → ℝ), T.labels ⊆ band →
    QuantSpec.PrimeBandLaw T.P band ν → T.P / Q τ a₀ ≤ (band.card : ℝ) →
    ∀ (A : Family T B F a Q₀) (L : Cover A),
    (L.period : ℝ) ≤ Q τ a₀ →
    ∀ (D : IntrinsicModel A.model L.star Q₁) (C : CentralTower D.basis A.K Q₁)
      (μ : @Measure (Fibre L) (borel _)), FibreProbability (Intersection L) A.K μ →
    precision τ a₀ ≤ ‖residualPairing A L μ ν Φ g'‖ →
    ∃ S : Finset ↑T.labels, T.P / Q τ c ≤ (S.card : ℝ) ∧
      ∀ p ∈ S, ∃ (i : Fin k) (offset : ℤ) (step n : ℕ),
        let W := C.quotient i
        0 < step ∧ (step : ℝ) ≤ Q τ c ∧ 0 < n ∧
        (T.V / T.P) / Q τ c ≤ (n : ℝ) ∧ |(offset : ℝ)| ≤ Q τ c * (T.V / T.P) ∧
        (∀ j : Fin n, progressionIndex offset step j ∈ gridSamples T p) ∧
        ControlledCount τ c W.dim ∧ W.basis.structureConstantsHeightAtMost (Q τ c) ∧
        ∃ (z : W.centralSpace) (m : ℤ) (U : W.Z.Quotient → ℂ),
          m ≠ 0 ∧ |(m : ℝ)| ≤ Q τ c ∧
          HasCentralFrequency W.Z (z : W.R.Algebra) m U ∧
          (∀ j, RationalEntryHeightAtMost (W.basis.basis.repr (z : W.R.Algebra) j) (Q τ c)) ∧
          ObservableBounds W.basis 1 (Q τ c) U ∧
          precision τ c ≤ ‖weightedMean
            (fun j : Fin n => QuotientGroup.mk (W.proj
              (FilteredLieGroup.AdaptedPolynomial.eval (A.h p) (progressionIndex offset step j))))
            (fun j : Fin n => conjugate (Φ (QuotientGroup.mk
              (FilteredLieGroup.AdaptedPolynomial.eval g'
                (gridSubstitution T p (progressionIndex offset step j)))))) U‖

end
end LocalUniformity.VerticalBiasSpec
