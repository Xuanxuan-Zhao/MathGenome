import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineTwoReadings
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineGates

open Filter MeasureTheory OrdinaryV89
open scoped Topology

namespace ComplexShiftLimits.Companion.TwoReadingsSpec

open AffineRecords AffineModelSpec AffineCentreSpec AffineGroupsSpec
open AffineRecordCodeSpec AffineRecordAccessSpec AffineTwoReadingsSpec

noncomputable section

universe u

/-- The address and tested argument in each of the two rows of the example. -/
def addressesStatement : Prop := AffineTwoReadingsSpec.addressesStatement

/-- For a divisible shifted sample, read downstairs or at the corresponding
address upstairs, in the row with the original slope. -/
def reportsStatement : Prop := AffineTwoReadingsSpec.reportsStatement

/-- A usable division makes both addresses available in the finite record.
In particular the centre index may equal the right endpoint `n`. -/
def recordedStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} {A : Model v} (R : ReadingFamily A 2),
    R.forms = forms false →
    ∀ (lam Y : ℝ) (T₀ : CodingModelSpec.Cutoff) (n i : ℕ), i ≤ n →
      ∀ (partition : PrimePartition (primeWindow lam Y) 2 (extraCount lam))
        (e : ℕ+) (y : PositiveRecord k),
        usable R lam Y T₀ partition e (i : ℤ) y →
        ∀ l, address e (i : ℤ) l ∈ rowPositions T₀ n (R.forms l) ∧
          RecordsAt R lam Y l (address e (i : ℤ) l) y

/-- All `K` primes in the centre divisor divide each tested argument. -/
def factorsStatement : Prop := AffineTwoReadingsSpec.factorsStatement

/-- Identify the target residues and the collision criterion in each row. -/
def residuesStatement : Prop := AffineTwoReadingsSpec.residuesStatement

/-- Uniform conditional two-hit bounds, both in one group and across the full
partition. The Boolean parameter allows the two readings to use the same form. -/
def twoHitStatement : Prop := AffineTwoReadingsSpec.twoHitStatement

/-- The sampling bounds for fixed tests in the two-reading example,
including when the second reading copies the first. -/
def samplingLawsStatement : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 10 →
    ∃ Λ : ℝ, 10 < Λ ∧
      ∀ lam : ℝ, Λ ≤ lam → ∀ massConstant : ℝ, 0 < massConstant →
        ∀ {Ω : Type u} [MeasurableSpace Ω] (model : CodingModelSpec.PrefixModel Ω)
          (repeatFirst : Bool)
          (partitions : ∀ Y : ℝ, PrimePartition (primeWindow lam Y) 2 (extraCount lam)),
          (∀ g, Tendsto (fun Y => reciprocalSum ((partitions Y).groups g)) atTop
            (𝓝 (beta lam 2))) →
          let c := gateConstant lam 2
          let μ := model.M ⟨1, by norm_num⟩
          (∀ ε : ℝ, 0 < ε → ∀ᶠ Y in atTop, ∀ T₀ : ℝ,
            AffineGatesSpec.intervalMassBound massConstant lam Y T₀ →
            let P := primeWindow lam Y
            let E := divisorSet P (productLength Y) T₀
            let b := cutoffCount lam
            (∫ z in {z | gateAverage (partitions Y) (forms repeatFirst) E b z < c / 2},
              centreWeight E P b z ∂ProfiniteInt.haar) ≤ η / 10 + ε) ∧
          (∀ F : Ω → ℝ, AEMeasurable F μ →
            (∃ C : ℝ, ∀ᵐ x ∂μ, ‖F x‖ ≤ C) →
            Tendsto (fun Y => ∫ x, F x * gate (partitions Y) (forms repeatFirst) (model.z x) ∂μ)
              atTop (𝓝 (c * ∫ x, F x ∂μ))) ∧
          (∀ F : Ω → ℂ, AEMeasurable F μ →
            (∃ C : ℝ, ∀ᵐ x ∂μ, ‖F x‖ ≤ C) →
            Tendsto
              (fun Y => ∫ x, F x * (gate (partitions Y) (forms repeatFirst) (model.z x) : ℂ) ∂μ)
              atTop (𝓝 ((c : ℂ) * ∫ x, F x ∂μ)))

/-- A positive slope smaller than the tested prime cannot cause a hit at
zero intercept when the prime does not divide the shifted centre. -/
def zeroInterceptStatement : Prop :=
  ∀ (a : ℕ+) (p : Nat.Primes) (z : ProfiniteInt),
    a.val < p.val → ¬ primeDivides p z →
      ¬ primeDivides p ((a.val : ProfiniteInt) * z)

end

end ComplexShiftLimits.Companion.TwoReadingsSpec
