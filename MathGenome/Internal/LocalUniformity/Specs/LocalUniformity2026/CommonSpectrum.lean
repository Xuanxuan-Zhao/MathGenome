import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Loc8
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpDivide
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpReconstruct

open Filter MeasureTheory Set

namespace LocalUniformity.CommonSpectrumSpec

open SpecdefSpec SpScaleSpec Loc8Spec SpDivideSpec SpReconstructSpec

noncomputable section

/-- The surviving windows and their common spectrum at one scale. The
coefficient table may depend on both the window and the partition piece. -/
def HasCommonSpectrum (X Y h Wloss lo hi lengthLo lengthHi error : ℝ)
    (C C₁ : ℕ) (W : ℕ → ℝ) (ρ : ArithmeticSequence) : Prop :=
  let M := Nat.ceil (L X ^ C)
  ∃ (h' : ℝ) (m : ℕ) (I : Fin m → ShortInterval) (A : Fin m → IntegerSequence)
    (Q : ℕ) (Ω : Finset ℝ) (coeff : Fin m → Fin M → ZMod Q → ℝ → ℂ),
    0 < h' ∧ lengthLo * h ≤ h' ∧ h' ≤ lengthHi * h ∧
    (Y / h) / Wloss ≤ (m : ℝ) ∧
    Pairwise (fun i j => Disjoint (I i).points (I j).points) ∧
    0 < Q ∧ (Q : ℝ) ≤ L X ^ C ∧ (Ω.card : ℝ) ≤ L X ^ C ∧
    (∀ τ ∈ Ω, |τ| ≤ Y ^ C₁) ∧
    ∀ i, lo * Y ≤ (I i).v ∧ (I i).v ≤ hi * Y ∧ (I i).length = h' ∧
      OneBoundedOnIntegers (A i) ∧ HasTerminalBias Wloss (I i) W ρ (A i) ∧
      ∀ j : Fin M,
        (∀ b : ZMod Q, ∀ t : ℝ, 0 < t → ‖spectralValue Ω (coeff i j) b t‖ ≤ 1) ∧
        (∀ b : ZMod Q, ∀ τ ∈ Ω, ‖coeff i j b τ‖ ≤ 1) ∧
        ∀ n ∈ (piece (I i) M j).integers,
          ‖spectralValue Ω (coeff i j) (n : ZMod Q) (n : ℝ) -
            conjugate (A i n)‖ ≤ error * (L X ^ (2 : ℕ))⁻¹

/-- The surviving windows and their common spectrum at one scale. The
coefficient table may depend on both the window and the partition piece. -/
def HasCommonSpectrumReal (X Y h Wloss lo hi lengthLo lengthHi error : ℝ)
    (C : ℝ) (C₁ : ℕ) (W : ℕ → ℝ) (ρ : ArithmeticSequence) : Prop :=
  let M := Nat.ceil (L X ^ C)
  ∃ (h' : ℝ) (m : ℕ) (I : Fin m → ShortInterval) (A : Fin m → IntegerSequence)
    (Q : ℕ) (Ω : Finset ℝ) (coeff : Fin m → Fin M → ZMod Q → ℝ → ℂ),
    0 < h' ∧ lengthLo * h ≤ h' ∧ h' ≤ lengthHi * h ∧
    (Y / h) / Wloss ≤ (m : ℝ) ∧
    Pairwise (fun i j => Disjoint (I i).points (I j).points) ∧
    0 < Q ∧ (Q : ℝ) ≤ L X ^ C ∧ (Ω.card : ℝ) ≤ L X ^ C ∧
    (∀ τ ∈ Ω, |τ| ≤ Y ^ C₁) ∧
    ∀ i, lo * Y ≤ (I i).v ∧ (I i).v ≤ hi * Y ∧ (I i).length = h' ∧
      OneBoundedOnIntegers (A i) ∧ HasTerminalBias Wloss (I i) W ρ (A i) ∧
      ∀ j : Fin M,
        (∀ b : ZMod Q, ∀ t : ℝ, 0 < t → ‖spectralValue Ω (coeff i j) b t‖ ≤ 1) ∧
        (∀ b : ZMod Q, ∀ τ ∈ Ω, ‖coeff i j b τ‖ ≤ 1) ∧
        ∀ n ∈ (piece (I i) M j).integers,
          ‖spectralValue Ω (coeff i j) (n : ZMod Q) (n : ℝ) -
            conjugate (A i n)‖ ≤ error * (L X ^ (2 : ℕ))⁻¹

/-- Proposition 8.1 along a sequence tending to infinity. Frequent occurrence
on the natural numbers expresses existence of a subsequence. The structural
exponents precede the geometry, weights, sequence and incoming loss. -/
def commonSpectrumStatement.{u,v} : Prop :=
  ∀ (D k : ℕ) (Δ : ℝ), StructuralParametersAdmissible D k Δ →
    Δ ≤ WidthSpec.delta →
    ∃ (bg : ℝ) (C C₁ : ℕ), 2 ≤ bg ∧ 2 ≤ C ∧ 2 ≤ C₁ ∧
    ∀ (Cpieces : ℝ), (C : ℝ) ≤ Cpieces →
    ∀ (r : ℕ), r ≤ D →
    ∀ (G : NilpotentLieGroup.{u,v}) (M : FilteredNilmanifold G k)
      (basis : AdaptedIntegralBasis M r) (F : M.Quotient → ℂ),
      AtomSpec.IsFixedObservable basis F →
    ∀ (X Y h P : ℕ → ℝ) (ν : ℕ → ℕ → ℝ)
      (a b B : ℝ) (s : ℕ) (second : Option (ℝ × ℝ)),
      bg + 2 ≤ b →
      IsTerminalWeightData atTop a b B s second X P ν →
      IsTerminalScale atTop B X Y h →
    ∀ (ρ α : ℕ → ArithmeticSequence),
      (∀ᶠ i in atTop, OneBounded (ρ i) ∧
        PrimeRelation (logPrimeBand (X i) b B) (ρ i) (α i)) →
    ∀ (proportional : Bool) (lo hi c : ℝ), 0 < lo → lo ≤ hi → 0 < c →
      let W := fun i => terminalWeight (X i) (P i) (ν i) s b B second
      (∀ᶠ i in atTop, (spectralEnvelope c (X i))⁻¹ ≤
        ∫ y in Icc (lo * Y i) (hi * Y i),
          hullCorrelation F (W i) (ρ i) (movingWindow proportional (Y i) (h i) y) / y) →
      ∃ (c' lo' hi' lengthLo lengthHi error : ℝ),
        c ≤ c' ∧ 0 < lo' ∧ lo' ≤ hi' ∧ 0 < lengthLo ∧ lengthLo ≤ lengthHi ∧
        0 < error ∧ ∃ᶠ i in atTop,
          HasCommonSpectrumReal (X i) (Y i) (h i) (spectralEnvelope c' (X i))
            lo' hi' lengthLo lengthHi error Cpieces C₁ (W i) (ρ i)

end

end LocalUniformity.CommonSpectrumSpec
