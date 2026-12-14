import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZFirstPoissonGrouped

namespace LocalUniformity.Eisenstein.FirstPoissonSpec

open scoped BigOperators ContDiff
open Set
open CoeffSpec RowsSpec FixedSpec

noncomputable section

/-- The common fixed radial weight and its Fourier bandwidth. -/
def BandlimitedMajorant (Φ : ℝ → ℝ) (f : SchwartzMap ℂ ℂ) (CΦ : ℝ) : Prop :=
  0 < CΦ ∧ ContDiffOn ℝ ∞ Φ (Ici 0) ∧
  (∀ s ∈ Ici 0, 0 ≤ Φ s) ∧ (∀ s ∈ Icc 0 1, 1 ≤ Φ s) ∧
  (∀ z, f z = (Φ (normSquared z) : ℂ)) ∧
  Ici 0 ∩ tsupport (RadialSpec.profile (fourier f)) ⊆ Icc 0 CΦ

abbrev outerPairs := FirstPoissonGroupedSpec.outerPairs

abbrev inclusionDivisors := FirstPoissonGroupedSpec.inclusionDivisors

abbrev columnScale := FirstPoissonGroupedSpec.columnScale

abbrev poissonFactor := FirstPoissonGroupedSpec.poissonFactor

def dualScale (cI totalScale H L F : ℝ) (C d : NonzeroIdeal) : ℝ :=
  cI * totalScale * L * F * idealNorm d / (H * (idealNorm C : ℝ) ^ 2)

abbrev columnFactorType := FirstPoissonGroupedSpec.columnFactorType

abbrev columnFactorValue : columnFactorType := @FirstPoissonGroupedSpec.columnFactorValue

def quadraticFormType :=
  ∀ {M : NonzeroIdeal} {hm : M.val ≤ principal 3},
    Set (Ideal Integer) → Character M hm → (ℝ → ℝ) → (ℝ → ℂ) →
      ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ

/-- Compact support of the test in `[u/2, 2v]` permits a finite column cutoff
at `2vℓ`. The row sum is over all elements, including zero. -/
def quadraticFormValue : quadraticFormType :=
  fun S ξ Φ U v cI totalScale H L F =>
    ∑ᶠ Ct : outerPairs S v L, ∑ᶠ d : inclusionDivisors Ct.val.1,
      poissonFactor H L F Ct.val.1 d.val *
        ∑' y : Integer,
          Φ (PairSpec.integralNorm y / dualScale cI totalScale H L F Ct.val.1 d.val) *
            ‖∑ᶠ x : columnIndices S (2 * v * columnScale L Ct.val.1 Ct.val.2)
                (fun _ => True),
              columnFactorValue ξ Ct.val.1 Ct.val.2 d.val y x.val *
                U ((idealNorm x.val : ℝ) / columnScale L Ct.val.1 Ct.val.2)‖ ^ 2

/-- The unit derivative ball formulation uses `HasCjBound`, which
bounds the maximum of the derivatives of orders zero through `j`. -/
def transferStatement : Prop :=
  ∀ (I : CompactRatios) (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer))
    (M : NonzeroIdeal) (hm : M.val ≤ principal 3),
    ValidExclusions moduli S → AdmissibleModulus moduli S M →
    ∀ (Φ : ℝ → ℝ) (f : SchwartzMap ℂ ℂ) (CΦ cI C₀ : ℝ),
    BandlimitedMajorant Φ f CΦ → max 1 (4 * CΦ * I.upper ^ 2) ≤ cI →
    1 ≤ C₀ → ∀ (j : ℕ) (ε : ℝ), 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ (D H L F totalScale : ℝ), 2 ≤ D → 1 ≤ H → 1 ≤ L → 1 ≤ F →
        H ≤ totalScale → L * F ≤ totalScale → totalScale ≤ D ^ C₀ →
      ∀ (M₁ : ℝ),
        (∀ (ξ₁ : Character M hm) (U : ℝ → ℂ),
          ContDiff ℝ ∞ U → Function.support U ⊆ Icc (I.lower / 2) (2 * I.upper) →
          HasCjBound j univ U 1 →
          quadraticFormValue S ξ₁ Φ U I.upper cI totalScale H L F ≤ M₁) →
      ∀ (ξ : Character M hm) (W : ℝ → ℂ) (B : ℝ),
        ContDiff ℝ ∞ W → Function.support W ⊆ Icc I.lower I.upper → 0 ≤ B → HasCjBound (2 * j + 4) univ W B →
        energyValue S ξ W I.upper H L F ≤ K * D ^ ε * (H + M₁) * B ^ 2

end
end LocalUniformity.Eisenstein.FirstPoissonSpec
