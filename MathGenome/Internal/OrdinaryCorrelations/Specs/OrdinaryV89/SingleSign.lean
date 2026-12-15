import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.PredictionDefs

open Filter
open scoped Topology

namespace OrdinaryV89.SingleSignSpec

universe u
noncomputable section

abbrev Magnitude := Set.Icc (0 : ℝ) 1
abbrev SignedUnit := Set.Icc (-1 : ℝ) 1

private theorem norm_zeroExtend_le_one (b : ArithmeticSequence) (hb : OneBounded b)
    (t : ℤ) : ‖zeroExtend b t‖ ≤ 1 := by
  change ‖LocalUniformity.zeroExtend b t‖ ≤ 1
  unfold LocalUniformity.zeroExtend
  split
  · rename_i ht
    exact hb _ (by omega)
  · simp

def magnitudePoint (b : ArithmeticSequence) (hb : OneBounded b) (t : ℤ) : Magnitude :=
  ⟨‖zeroExtend b t‖, norm_nonneg _, norm_zeroExtend_le_one b hb t⟩

def signedPoint (b : ArithmeticSequence) (hb : OneBounded b) (t : ℤ) : SignedUnit :=
  ⟨(zeroExtend b t).re, abs_le.mp
    ((Complex.abs_re_le_norm _).trans (norm_zeroExtend_le_one b hb t))⟩

def positivePoint (r : Magnitude) : SignedUnit :=
  ⟨r.val, (by linarith [r.property.1]), r.property.2⟩

def negative (x : SignedUnit) : SignedUnit :=
  ⟨-x.val, (by linarith [x.property.2]), (by linarith [x.property.1])⟩

/-- Piecewise prediction with the target's own magnitude among the inputs. -/
def magnitudePredictionStatement : Prop :=
  ∀ (b : ArithmeticSequence) (hb : OneBounded b), Multiplicative b → E b →
    ∀ (k : ℕ) (F : ExternalObservations k) (L : AffineForm),
      (∀ j, L.ratio ≠ (F.forms j).ratio) →
      ∀ (Y : Type u) [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
        (T : Y → Y), Continuous T → LocalUniformity.HasZeroOrbitBallEntropy T →
        ∀ (Φ : C(Magnitude × ((Fin k → ↥K) × Y), ℂ))
          (a : ArithmeticSequence), BoundedPeriodic a →
          ∀ (partitions : (N : ℕ) → IntervalPartition N), SublinearPartitionCount partitions →
            Tendsto (fun N => piecewiseAverage T a
              (fun n y => zeroExtend b (L.eval n) *
                Φ (magnitudePoint b hb (L.eval n), F.point n, y))
              (partitions N)) atTop (𝓝 (0 : ℝ))

/-- The one-target instance of sign symmetrization on all piecewise data. -/
def signSymmetryStatement : Prop :=
  ∀ (b : ArithmeticSequence) (hb : OneBounded b), Multiplicative b → E b →
    (∀ n : ℕ, 0 < n → (b n).im = 0) →
    ∀ (k : ℕ) (F : ExternalObservations k) (L : AffineForm),
      (∀ j, L.ratio ≠ (F.forms j).ratio) →
      ∀ (Y : Type u) [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
        (T : Y → Y), Continuous T → LocalUniformity.HasZeroOrbitBallEntropy T →
        ∀ (Φ : C(SignedUnit × ((Fin k → ↥K) × Y), ℂ))
          (a : ArithmeticSequence), BoundedPeriodic a →
          ∀ (partitions : (N : ℕ) → IntervalPartition N), SublinearPartitionCount partitions →
            Tendsto (fun N => piecewiseAverage T a
              (fun n y =>
                let x := signedPoint b hb (L.eval n)
                let r := positivePoint (magnitudePoint b hb (L.eval n))
                Φ (x, F.point n, y) -
                  (Φ (r, F.point n, y) + Φ (negative r, F.point n, y)) / 2)
              (partitions N)) atTop (𝓝 (0 : ℝ))

end
end OrdinaryV89.SingleSignSpec
