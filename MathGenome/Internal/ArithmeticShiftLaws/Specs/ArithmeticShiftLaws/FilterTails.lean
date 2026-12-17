import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ShiftLaw
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.TailCriteria

open Filter
open scoped BigOperators Topology

namespace ArithmeticShiftLaws.FilterTailsSpec

noncomputable section

/-- A finite upper bound for the absolute prefix means of the fixed input. -/
def AbsolutePrefixMeanBound (f : ℕ → ℂ) (C : ℝ) : Prop :=
  ∀ N : ℕ, 0 < N → CoreSpec.prefixAverage N (fun n => ‖f n‖) ≤ C

/-- The reciprocal norm tail on positive divisors. The term at zero is always zero. -/
def reciprocalKernelTail (H : ℕ → ℂ) (D : ℕ) : ℝ :=
  ∑' d : ℕ, if D < d then ‖H d‖ / (d : ℝ) else 0

def truncationAsLiftsStatement : Prop :=
  ∀ (H f : ℕ → ℂ) (D n : ℕ), 0 < n →
    TailCriteriaSpec.truncatedConvolution H f D n =
      ∑ k ∈ Finset.range D, H (k + 1) *
        ShiftLawSpec.divisibilityLift ⟨k + 1, Nat.succ_pos k⟩ f n

def prefixTruncationBoundStatement : Prop :=
  ∀ (H f : ℕ → ℂ) (N D : ℕ), 0 < N →
    CoreSpec.prefixAverage N (fun n => ‖TailCriteriaSpec.truncationError H f D n‖) ≤
      (∑ d ∈ Finset.Ioc D N, ‖H d‖ *
        ∑ v ∈ Finset.Icc 1 (N / d), ‖f v‖) / (N : ℝ)

def filterTailBoundStatement : Prop :=
  ∀ (H f : ℕ → ℂ) (C : ℝ), AbsolutePrefixMeanBound f C →
    Summable (fun d : ℕ => ‖H d‖ / (d : ℝ)) →
    ∀ (D N : ℕ), 0 < N →
      CoreSpec.prefixAverage N (fun n => ‖TailCriteriaSpec.truncationError H f D n‖) ≤
        C * reciprocalKernelTail H D

def liftedFilterTailBoundStatement : Prop :=
  ∀ (H f : ℕ → ℂ) (C : ℝ), AbsolutePrefixMeanBound f C →
    Summable (fun d : ℕ => ‖H d‖ / (d : ℝ)) →
    ∀ (m : ℕ+) (D N : ℕ), 0 < N →
      CoreSpec.prefixAverage N
        (fun n => ‖ShiftLawSpec.divisibilityLift m (TailCriteriaSpec.truncationError H f D) n‖)
        ≤ C * reciprocalKernelTail H D / (m : ℕ)

def affineFilterTailBoundStatement : Prop :=
  ∀ (H f : ℕ → ℂ) (C : ℝ), AbsolutePrefixMeanBound f C →
    Summable (fun d : ℕ => ‖H d‖ / (d : ℝ)) →
    ∀ (ab : ShiftLawSpec.AffineForm) (m : ℕ+) (j : ℤ) (default : ℂ)
      (D N : ℕ), 0 < N →
      CoreSpec.prefixAverage N (fun n =>
        ‖ShiftLawSpec.affineReading default (CoreSpec.dirichletConvolution H f) ab m
            ((n : ℤ) + j) -
          ShiftLawSpec.affineReading default (TailCriteriaSpec.truncatedConvolution H f D)
            ab m ((n : ℤ) + j)‖) ≤
        (((ab.1 : ℕ) : ℝ) * (1 + (j.natAbs : ℝ)) + ((ab.2 : ℕ) : ℝ)) *
          (C * reciprocalKernelTail H D / (m : ℕ))

def reciprocalKernelTail_tendsto_zeroStatement : Prop :=
  ∀ H : ℕ → ℂ, Summable (fun d : ℕ => ‖H d‖ / (d : ℝ)) →
    Tendsto (reciprocalKernelTail H) atTop (𝓝 0)

abbrev AbsolutePrefixMeanBoundType := type_of% @AbsolutePrefixMeanBound
abbrev reciprocalKernelTailType := type_of% @reciprocalKernelTail

end
end ArithmeticShiftLaws.FilterTailsSpec
