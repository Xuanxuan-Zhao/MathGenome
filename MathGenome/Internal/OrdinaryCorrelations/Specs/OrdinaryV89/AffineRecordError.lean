import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineRecordAccess
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineThinning

open Filter MeasureTheory
open scoped Topology

namespace OrdinaryV89.AffineRecordErrorSpec

open AffineRecords AffineModelSpec AffineRecordCodeSpec AffineRecordAccessSpec
  AffineCentreSpec AffineGroupsSpec CodingModelSpec CodingSeedSpec

noncomputable section

variable {k r : ℕ} {v : Factors k} {A : Model v}

/-- The square loss of the bounded conditional reconstruction at a single site. -/
def squareLoss (O : Observable A) (R : ReadingFamily A r) (lam Y : ℝ)
    (B T : Cutoff) (n : ℕ) (F : ℝ) (i : Fin n) (y : PositiveRecord k) : ℝ :=
  |O.V (AffineFieldsSpec.shiftAt A (i.val : ℤ) y) -
    reconstruction O R lam Y B T n F y i| ^ 2

/-- Conditional variance of the input at a site, under the common completed prefix. -/
def conditionalLoss (O : Observable A) (R : ReadingFamily A r) (lam Y : ℝ)
    (B T : Cutoff) (n : ℕ) (F : ℝ) (i : Fin n) : PositiveRecord k → ℝ :=
  condExp (information R lam Y T n F)
    (completedPrefix A.prefixModel.toPrefixData (scaledCutoff B T))
    (squareLoss O R lam Y B T n F i)

/-- The weighted conditional least-squares estimate and the split at half
the limiting gate density, before the two sampling limits are taken. -/
def weightedLossStatement : Prop :=
  ∀ {k r : ℕ} {v : Factors k} {A : Model v} (O : Observable A)
    (R : ReadingFamily A r) (B T : Cutoff) (lam Y F : ℝ)
    (part : PrimePartition (primeWindow lam Y) r (extraCount lam))
    (q : ℕ+) (ε : ℝ) (f : PositiveRecord k → ℝ),
    0 < gateConstant lam r →
    Covers (primeWindow lam Y) q F → IsApproximant O R B q ε f →
    let P := primeWindow lam Y
    let E := divisorSet P (productLength Y) T.val
    let b := cutoffCount lam
    let c := gateConstant lam r
    let ρ := centreWeight E P b
    let L := gateAverage part R.forms E b
    let μ := completedPrefix A.prefixModel.toPrefixData (scaledCutoff B T)
    let d := ∫ x, gate part R.forms (A.prefixModel.z x) * |O.V x - f x| ^ 2 ∂A.prefixModel.M B
    ∀ (n : ℕ) (i : Fin n),
      let zᵢ := shiftedResidue A (i.val : ℤ)
      let Rᵢ := conditionalLoss O R lam Y B T n F i
      (∀ᵐ y ∂μ, Rᵢ y ∈ Set.Icc 0 1) ∧
      (∫ y, ρ (zᵢ y) * L (zᵢ y) * Rᵢ y ∂μ) ≤ (5 / 4 : ℝ) * d ∧
      (∫ y, ρ (zᵢ y) * squareLoss O R lam Y B T n F i y ∂μ) ≤
        (∫ z in {z | L z < c / 2}, ρ z ∂ProfiniteInt.haar) + (2 / c) * ((5 / 4) * d)

/-- With the readings and approximant fixed before the prime window, the
error estimate holds uniformly over all word lengths and sites. -/
def uniformLossStatement : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 10 →
    ∃ Λ : ℝ, 10 < Λ ∧
    ∀ {k r : ℕ} {v : Factors k} {A : Model v} (O : Observable A)
      (R : ReadingFamily A r) (B : Cutoff) (q : ℕ+) (f : PositiveRecord k → ℝ),
      0 < r → IsApproximant O R B q (η / 20) f →
      ∀ lam : ℝ, Λ ≤ lam → ∀ massConstant : ℝ, 0 < massConstant →
      ∀ (parts : ∀ Y : ℝ, PrimePartition (primeWindow lam Y) r (extraCount lam)),
        (∀ j, Tendsto (fun Y => reciprocalSum ((parts Y).groups j)) atTop (𝓝 (beta lam r))) →
        ∀ δ : ℝ, 0 < δ → ∀ᶠ Y in atTop, ∀ (T : Cutoff) (F : ℝ),
          AffineGatesSpec.intervalMassBound massConstant lam Y T.val →
          Covers (primeWindow lam Y) q F →
          ∀ (n : ℕ) (i : Fin n),
            let ρ := centreWeight (divisorSet (primeWindow lam Y) (productLength Y) T.val)
              (primeWindow lam Y) (cutoffCount lam)
            let μ := completedPrefix A.prefixModel.toPrefixData (scaledCutoff B T)
            let err := ∫ y, ρ (shiftedResidue A (i.val : ℤ) y) *
              squareLoss O R lam Y B T n F i y ∂μ
            err ≤ η / 10 + (5 / 2 : ℝ) *
              A.prefixModel.toPrefixData.expectation B (fun x => |O.V x - f x| ^ 2) + δ ∧
            err < η

end
end OrdinaryV89.AffineRecordErrorSpec
