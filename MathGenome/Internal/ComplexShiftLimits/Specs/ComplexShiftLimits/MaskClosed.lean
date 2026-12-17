import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MaskAdmissibility

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.MaskClosedSpec
noncomputable section

open ResidueSpec AbstractMaskSpec MaskAdmissibilitySpec TopCoordinatesSpec

/-- Bound a radius without identifying any two radii. -/
def boundedRadius (M : ResidueMask) (z : ProfiniteInt) : ℝ :=
  (M.radius z : ℝ) / (1 + (M.radius z : ℝ))

/-- A continuous test for equality of the translated radii almost everywhere. -/
def radiusComparison (M₁ M₂ : ResidueMask) (a : ProfiniteInt) : ℝ :=
  ∫ z, |boundedRadius M₁ z - boundedRadius M₂ (z + a)| ∂residueHaar

abbrev radiusComparisonType := type_of% @radiusComparison

def l1TranslationStatement : Prop :=
  ∀ (f : ProfiniteInt → ℂ), Integrable f residueHaar →
    ∀ a : ProfiniteInt,
      Tendsto (fun b : ProfiniteInt => ∫ z, ‖f (z + b) - f (z + a)‖ ∂residueHaar)
        (𝓝 a) (𝓝 0)

def radiusComparisonZeroStatement : Prop :=
  ∀ (M₁ M₂ : ResidueMask) (a : ProfiniteInt),
    radiusComparison M₁ M₂ a = 0 ↔ ∀ᵐ z ∂residueHaar, M₁.radius z = M₂.radius (z + a)

def continuousRadiusComparisonStatement : Prop :=
  ∀ (M₁ M₂ : ResidueMask), Continuous (radiusComparison M₁ M₂)

def uniformWindowBoundStatement : Prop :=
  ∀ (k : ℕ) (M₁ M₂ : ResidueMask) (a b : ProfiniteInt)
    (t u : Circle) (n : ℕ) (z : ProfiniteInt) (l : Fin k → Circle),
      |maskWindowError M₁ M₂ a n z (maskedPolynomial t l) -
        maskWindowError M₁ M₂ b n z (maskedPolynomial u l)| ≤
        ∑ h ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          (‖(maskPhase M₂ (translate h (z + a)) : ℂ) -
              (maskPhase M₂ (translate h (z + b)) : ℂ)‖ +
            ‖((t ^ signedBinomial h k : Circle) : ℂ) -
              ((u ^ signedBinomial h k : Circle) : ℂ)‖)

def finiteCostBoundStatement : Prop :=
  ∀ (k : ℕ) (M₁ M₂ : ResidueMask) (a b : ProfiniteInt) (t u : Circle)
    (n : ℕ) (z : ProfiniteInt),
      |maskWindowMinimum k M₁ M₂ a t n z - maskWindowMinimum k M₁ M₂ b u n z| ≤
        ∑ h ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          (‖(maskPhase M₂ (translate h (z + a)) : ℂ) -
              (maskPhase M₂ (translate h (z + b)) : ℂ)‖ +
            ‖((t ^ signedBinomial h k : Circle) : ℂ) -
              ((u ^ signedBinomial h k : Circle) : ℂ)‖)

def continuousFiniteCostStatement : Prop :=
  ∀ (k : ℕ) (M₁ M₂ : ResidueMask) (n : ℕ),
    Continuous (fun p : ProfiniteInt × Circle => maskFiniteCost k M₁ M₂ p.1 p.2 n)

def admissibleIffFiniteCostsStatement : Prop :=
  ∀ (k : ℕ) (M₁ M₂ : ResidueMask) (a : ProfiniteInt) (t : Circle),
    maskAdmissible k M₁ M₂ a t ↔
      (∀ᵐ z ∂residueHaar, M₁.radius z = M₂.radius (z + a)) ∧
      ∀ n : ℕ, 1 ≤ n → maskFiniteCost k M₁ M₂ a t n = 0

def isClosedAdmissibleStatement : Prop :=
  ∀ (k : ℕ) (M₁ M₂ : ResidueMask),
    IsClosed {p : ProfiniteInt × Circle | maskAdmissible k M₁ M₂ p.1 p.2}

def admissibleReflStatement : Prop :=
  ∀ (k : ℕ) (M : ResidueMask), maskAdmissible k M M 0 1

def admissibleCompStatement : Prop :=
  ∀ {k : ℕ} {M₁ M₂ M₃ : ResidueMask} {a b : ProfiniteInt} {t u : Circle},
    maskAdmissible k M₁ M₂ a t → maskAdmissible k M₂ M₃ b u →
      maskAdmissible k M₁ M₃ (a + b) (t * u)

def admissibleInvStatement : Prop :=
  ∀ {k : ℕ} {M₁ M₂ : ResidueMask} {a : ProfiniteInt} {t : Circle},
    maskAdmissible k M₁ M₂ a t → maskAdmissible k M₂ M₁ (-a) t⁻¹

def admissibleSubgroupStatement : Prop :=
  ∀ (k : ℕ) (M : ResidueMask),
    ∃ J : Subgroup (Multiplicative ProfiniteInt × Circle),
      ∀ (a : ProfiniteInt) (t : Circle),
        (Multiplicative.ofAdd a, t) ∈ J ↔ maskAdmissible k M M a t

def admissibleCosetStatement : Prop :=
  ∀ {k : ℕ} {M₁ M₂ : ResidueMask} {a₀ : ProfiniteInt} {t₀ : Circle},
    maskAdmissible k M₁ M₂ a₀ t₀ →
      ∀ (a : ProfiniteInt) (t : Circle),
        (maskAdmissible k M₁ M₂ a t ↔ maskAdmissible k M₁ M₁ (a - a₀) (t / t₀)) ∧
        (maskAdmissible k M₁ M₂ a t ↔ maskAdmissible k M₂ M₂ (a - a₀) (t / t₀))

end
end ComplexShiftLimits.MaskClosedSpec
