import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingRecenter
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingSelections
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingSeed
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingMixing

open Filter MeasureTheory
open scoped BigOperators ENNReal

namespace OrdinaryV89.CodingCollisionsSpec

open CodingModelSpec CodingObservableSpec CodingDrawsSpec CodingHitsSpec CodingRiskSpec
  CodingSelectionsSpec CodingSeedSpec

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Pool primes hitting the given integer translate, including the primes dividing b. -/
def poolHits (H : ℕ) (C : ℝ) (z : ProfiniteInt) (j : ℤ) : Finset (PoolPrime H C) := by
  classical
  exact Finset.univ.filter fun p => ProfiniteInt.Divides p.val.val (z + (j : ProfiniteInt))

/-- The residue event used to bound the prime set of each score group. -/
def largeHitEvent (H : ℕ) (C : ℝ) : Set ProfiniteInt :=
  {z | ∃ j ∈ Finset.Icc (-(H : ℤ)^2) ((H : ℤ)^2),
    logHeight H ^ 2 < ((poolHits H C z j).card : ℝ)}

/-- The weighted error caused by both targets being charged at the same step. -/
def collisionIntegrand {P : PrefixModel Ω} {O : Observable P} {η : ℝ} (s : Seed O η)
    (H : ℕ) (C D : ℝ) (b : ℕ+) (i i' : Fin s.n)
    (X : Ω × ℕ × Marks H C × ℝ) : ℝ :=
  let d := CodingPosteriorSpec.positiveScale X.2.1
  let w := X.2.2.1
  let ξ := X.2.2.2
  let y := upperSample P b d X.1
  selectionWeight P H C D w b d s.n y * lowerWeight P s.π₀ s.wIn i X.1 *
    ∑ r ∈ scoreLevels P H C w y ξ,
      targetDrop O H C w b d i y ξ r *
        hitIndicator P H C w b d i y ξ r * hitIndicator P H C w b d i' y ξ r

def largeHitBoundStatement : Prop :=
  ∀ C D : ℝ, 1 < D → D + 20 < C → ∀ n : ℕ,
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ H : ℕ in atTop,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : PrefixModel Ω) (b : ℕ+),
        AdmissibleMultiplier H C b.val →
        let μ := sampleLaw P H C D
        let E := {X : Ω × ℕ × Marks H C × ℝ |
          P.z (upperSample P b (CodingPosteriorSpec.positiveScale X.2.1) X.1) ∈ largeHitEvent H C}
        let W := fun X : Ω × ℕ × Marks H C × ℝ =>
          let d := CodingPosteriorSpec.positiveScale X.2.1
          selectionWeight P H C D X.2.2.1 b d n (upperSample P b d X.1)
        let bound := K * (H : ℝ)^2 * Real.exp (-(logHeight H)^2 / 2)
        μ E ≤ ENNReal.ofReal bound ∧
          (∫⁻ X, E.indicator (fun X => ENNReal.ofReal (W X)) X ∂μ) ≤ ENNReal.ofReal bound

/-- The initial data and target pair are fixed before taking the height to infinity. -/
def collisionStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω} {O : Observable P}
    {η : ℝ} (s : Seed O η) (i i' : Fin s.n), i ≠ i' →
    ∀ C D : ℝ, 1 < D → D + 20 < C →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop, ∀ b : ℕ+,
      AdmissibleMultiplier H C b.val →
      |∫ X, collisionIntegrand s H C D b i i' X ∂sampleLaw P H C D| ≤ ε

end

end OrdinaryV89.CodingCollisionsSpec
