import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CRowData
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CTables
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingCommon

open Filter MeasureTheory ProbabilityTheory OrdinaryV89
open scoped Topology BigOperators

namespace ArithmeticShiftLaws.C1CommonSpecs

open CodingModelSpec (PrefixModel)
open CodingLiftSpec (Auxiliary auxiliaryLaw)
open CodingCommonSpec (background shortLaw shortMessage)
open CodingInvariantSpec (ConstantConditionalLaw)

noncomputable section

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {M : PrefixModel Ω} {κ : ℝ} {N : ℕ+}

abbrev ShortWord (a : CTablesSpecs.TableValue κ N.val) :=
  Fin (CRowDataSpecs.starredLengthValue (CTablesSpecs.scaleValue a) N.val) → ℝ

/-- The word and its information on the short sample. The sample law is the
product of the auxiliary draw law and the prefix law at half the scale.
Readability is with respect to the background joined with the message field,
with the null-set convention of the prefix model. -/
structure Predictor (D : BCodingDataSpecs.blockValue M N)
    (V : BPrefixModelSpecs.observableValue M) (B : ℕ)
    (a : CTablesSpecs.TableValue κ N.val) (hκ : 0 < κ) where
  G : Auxiliary a D.law × Ω → ShortWord (N := N) a
  auxiliary_probability : IsProbabilityMeasure (auxiliaryLaw a D.law)
  contains_prior :
    MeasurableSpace.prod (⊥ : MeasurableSpace (Auxiliary a D.law))
      (M.toPrefixData.lowPrimeInformation (N.val : ℝ)) ≤ background D a
  phase_law :
    letI := CodingLiftSpec.auxiliaryMeasurableSpace a D.law
    ConstantConditionalLaw (shortLaw D a) (background D a)
      (CTablesSpecs.testPhasesValue M.toPrefixData B a ∘ Prod.snd)
      (Measure.pi fun p : ↥(CTablesSpecs.testPrimesAtValue B a) =>
        uniformOn (Set.univ : Set (Fin p.val.val)))
  message_measurable :
    letI := CodingLiftSpec.auxiliaryMeasurableSpace a D.law
    NullMeasurable (shortMessage D V a hκ) (shortLaw D a)
  message_mem : ∀ x, shortMessage D V a hκ x ∈ CTablesSpecs.alphabetValue V a hκ
  readable :
    letI := CodingLiftSpec.auxiliaryMeasurableSpace a D.law
    EventuallyMeasurable
      (background D a ⊔ MeasurableSpace.comap (shortMessage D V a hκ) inferInstance)
      (ae ((auxiliaryLaw a D.law).prod M.toPrefixData.reference)) G
  bounded : ∀ x i, |G x i| ≤ 1

/-- Average the expected starred error uniformly over the given family of
primes. The row step for a prime `v` and dilate `d` is `d * v`, and both the
letters and the row phase use the original sample under the short law. -/
def familyError (D : BCodingDataSpecs.blockValue M N)
    (V : BPrefixModelSpecs.observableValue M) (a : CTablesSpecs.TableValue κ N.val)
    (B : ℕ) (F : TestFamily) (d : ℕ+) (G : Auxiliary a D.law × Ω → ShortWord (N := N) a) : ℝ :=
  let P := CTablesSpecs.scaleValue a
  let L := CRowDataSpecs.starredLengthValue P N.val
  letI : NeZero L := ⟨by
    change CodingTableSpec.scale a * N.val.sqrt ≠ 0
    exact Nat.mul_ne_zero (by unfold CodingTableSpec.scale; positivity)
      (Nat.sqrt_pos.mpr N.property).ne'⟩
  let A := CTablesSpecs.testPrimesValue B P F
  ∑ v : ↥A, (A.card : ℝ)⁻¹ *
    (∫ x, (let s := d.val * v.val.val
           letI : NeZero s := ⟨Nat.mul_ne_zero d.ne_zero v.val.property.ne_zero⟩
           CRowDataSpecs.starredRowAverageValue ℝ P N.val s (M.z x.2) fun i =>
             |BPrefixModelSpecs.letterValue V (i.val : ℤ) x.2 - G x i|) ∂shortLaw D a)

/-- MC.1. One choice of scale, background, finite message and predictor
serves both prime families and every specified dilate. -/
def commonStatement : Prop :=
  ∀ (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, CTablesSpecs.validBaseValue B →
    ∀ E : Finset ℕ, ∀ hE : CTablesSpecs.validDilatesValue E,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {M : PrefixModel Ω}
        (V : BPrefixModelSpecs.observableValue M),
        ∃ K : ℝ, 0 < K ∧
        ∀ {length : ℕ → ℕ+} (D : ∀ n, BCodingDataSpecs.blockValue M (length n)),
          BCodingDataSpecs.absoluteCodeValue V D κ →
          ∃ (n₀ : ℕ) (a : ∀ n, n₀ ≤ n → CTablesSpecs.TableValue κ (length n).val)
            (g : ∀ n h, Predictor (D n) V B (a n h) hκ) (c C : ℝ),
            0 < c ∧ 0 < C ∧
            (∀ n h,
              let P := CTablesSpecs.scaleValue (a n h)
              let N := ((length n : ℕ) : ℝ)
              let H := Real.log ((CTablesSpecs.alphabetValue V (a n h) hκ).card : ℝ)
              CTablesSpecs.dyadicValue P ∧
              c * Real.log N ^ 5 ≤ Real.log (P : ℝ) ∧
              Real.log (P : ℝ) ≤ C * Real.log N ^ 5 ∧
              H ≤ K * P * N ^ (-24 : ℝ) ∧ H ≤ K * P * N ^ (-12 : ℝ)) ∧
            Tendsto (fun n => if h : n₀ ≤ n then
              familyError (D n) V (a n h) B .q 1 (g n h).G +
                ∑ d : ↥E, familyError (D n) V (a n h) B .r ⟨d.val, hE.2 _ d.property⟩
                  (g n h).G
              else 0) atTop (𝓝 0) ∧
            Tendsto (fun n => if h : n₀ ≤ n then
              Real.log ((CTablesSpecs.alphabetValue V (a n h) hκ).card : ℝ) *
                Real.log (CTablesSpecs.scaleValue (a n h) : ℝ) / CTablesSpecs.scaleValue (a n h)
              else 0) atTop (𝓝 0)

end

end ArithmeticShiftLaws.C1CommonSpecs
