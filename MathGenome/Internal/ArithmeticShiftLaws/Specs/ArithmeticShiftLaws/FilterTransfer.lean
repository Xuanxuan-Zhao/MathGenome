import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ApproxRule
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.FilterTails

open Filter MeasureTheory
open scoped ENNReal Topology
open ShiftLimits.ProcessSpec (marginal)

namespace ArithmeticShiftLaws.FilterTransferSpec

open ShiftLawSpec ExtractSpec TailCriteriaSpec

noncomputable section

/-- One coordinate for each requested kernel and lift. The choice of lift 1
includes the unlifted convolution. -/
def filteredRow {l : ℕ} (m : Fin l → ℕ+) (H f : Fin l → ℕ → ℂ)
    (n : ℕ) (i : Fin l) : ℂ :=
  divisibilityLift (m i) (CoreSpec.dirichletConvolution (H i) (f i)) n

def truncatedRow {l : ℕ} (m : Fin l → ℕ+) (H f : Fin l → ℕ → ℂ)
    (D n : ℕ) (i : Fin l) : ℂ :=
  divisibilityLift (m i) (truncatedConvolution (H i) (f i) D) n

/-- The unconditional part of the infinite Dirichlet convolution corollary. -/
def fixedFilterTransferStatement : Prop :=
  ∀ (f : ℕ → ℂ) (C : ℝ), FilterTailsSpec.AbsolutePrefixMeanBound f C →
    ∀ (N : ℕ → ℕ+),
      (∀ (r : ℕ) (d : Fin r → ℕ+) (ν : ProcessLaw (Fin r → ℂ)),
        IsOrdinaryShiftLimit 0 (fun _ n i => divisibilityLift (d i) f n) N ν →
        ConditionalLawSpec.hasConditionalProductValue.{0,0} ν) →
      ∀ (l : ℕ) (H : Fin l → ℕ → ℂ) (m : Fin l → ℕ+)
        (a : Fin l → ℂ),
        (∀ i, Summable (fun d : ℕ => ‖H i d‖ / (d : ℝ))) →
        ∀ μ : ProcessLaw (Fin l → ℂ),
          IsOrdinaryShiftLimit a (fun _ => filteredRow m H (fun _ => f)) N μ →
          ConditionalLawSpec.hasConditionalProductValue.{0,0} μ

/-- Array extension. Uniform convergence in probability of the lifted tails
suffices, in particular when their absolute prefix means tend uniformly to zero. -/
def arrayFilterTransferStatement : Prop :=
  ∀ (l : ℕ) (H f : ℕ → Fin l → ℕ → ℂ) (m : Fin l → ℕ+)
    (N : ℕ → ℕ+) (a : Fin l → ℂ),
    (∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ →
      ∀ᶠ D in atTop, ∀ k,
        (CoreSpec.uniformPrefix (N k) (N k).prop : Measure ℕ)
          {n | ε < ‖filteredRow m (H k) (f k) n - truncatedRow m (H k) (f k) D n‖} ≤ δ) →
    (∀ D, TightLaws (fun k => marginal 0 (ordinaryEmpiricalLaw a
      (truncatedRow m (H k) (f k) D) (N k)))) →
    (∀ r (ν : ProcessLaw (Fin r → (Fin l → ℂ))),
      IsOrdinaryShiftLimit (fun _ => a)
        (fun k n (D : Fin r) => truncatedRow m (H k) (f k) D n) N ν →
      ConditionalLawSpec.hasConditionalProductValue.{0,0} ν) →
    ∀ μ : ProcessLaw (Fin l → ℂ),
      IsOrdinaryShiftLimit a (fun k => filteredRow m (H k) (f k)) N μ →
      ConditionalLawSpec.hasConditionalProductValue.{0,0} μ

end

end ArithmeticShiftLaws.FilterTransferSpec
