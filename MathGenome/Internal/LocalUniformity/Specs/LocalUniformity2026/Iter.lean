import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.BinStep

open Filter
open scoped BigOperators Topology

namespace LocalUniformity.IterSpec

open BinStepSpec DownSpec

noncomputable section

/-- The accumulated logarithmic support allowance before stage `i`. -/
def supportAllowance (C : ℝ) (e : Stage) (i : ℕ) : ℝ :=
  C * ∑ j ∈ Finset.Ico 1 i, (e.t j) ^ (1 / 8 : ℝ) * bandWidth (e.t j)

def lower (C : ℝ) (e : Stage) (i : ℕ) : ℝ := Real.exp (-supportAllowance C e i)

def upper (C : ℝ) (e : Stage) (i : ℕ) : ℝ := 3 * Real.exp (supportAllowance C e i)

def outputWeight (e : Stage) (i k : ℕ) (history : ℕ → ℕ) (n : ℕ) : ℝ :=
  e.past i history n *
    primeDrawWeight (e.primes i k) (harmonicLaw (e.primes i k)) (e.degree i) n *
    e.future i n

/-- Uniform support estimate for the sum in the paper, including schedules of
unbounded length. -/
def supportSumStatement : Prop :=
  ∀ X H m t, SchedSpec.scheduledAlong X H m t →
    Tendsto (fun j => ∑ i ∈ Finset.Icc 1 (m j),
      t j i ^ (1 / 8 : ℝ) * bandWidth (t j i)) atTop (𝓝 0)

/-- Iteration in §9.3 starting from the test after the single insertion of all
bands. Each selected bin replaces the current band, with every other weight
retained. The final test is expressed at level one of its new scale. -/
def iterationStatement.{u,v} : Prop :=
  ∀ b₁ B₁ b₂ B a : ℝ, SchedSpec.fixedExponents b₁ B₁ b₂ B a →
  ∀ s₀ : ℕ, 2 ≤ s₀ → ∃ C : ℝ, 0 ≤ C ∧
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (basis : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ),
    AtomSpec.IsFixedObservable basis F →
  ∀ X H m t, SchedSpec.scheduledAlong X H m t →
  ∀ η > (0 : ℝ), ∀ r α : ℕ → ArithmeticSequence,
    ∀ᶠ j in atTop, ∀ a₀ : Representative,
      let e := sequenceStage b₁ B₁ b₂ B a s₀ X m t j
      DilSpec.DilationHypotheses B (X j) (r j) (α j) →
      isUnitTest F e.heat e.X 1 1 1 3 a₀ →
      η ≤ ‖correlation e.heat
        (SchedSpec.productWeight e.band (Finset.range (e.m + 2))) (r j) a₀‖ →
      ∃ (history : ℕ → ℕ) (tests : ℕ → Representative), tests 0 = a₀ ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ e.m →
          e.good i (history i) ∧
          1 / 2 ≤ lower C e (i + 1) ∧ upper C e (i + 1) ≤ 4 ∧
          isUnitTest F e.heat (e.scale i history) (e.left i (history i)) (e.degree i)
            (lower C e (i + 1)) (upper C e (i + 1)) (tests i) ∧
          Real.exp (-(e.t i ^ (1 / 4 : ℝ))) ≤
            ‖correlation e.heat (outputWeight e i (history i) history) (r j) (tests i)‖) ∧
        let Y := e.X * (∏ i ∈ Finset.Ico 1 e.m, e.left i (history i)) *
          e.left e.m (history e.m) ^ (s₀ - 1)
        isUnitTest F e.heat Y 1 1 (lower C e (e.m + 1)) (upper C e (e.m + 1)) (tests e.m) ∧
        Real.exp (-(e.t e.m ^ (1 / 4 : ℝ))) ≤
          ‖correlation e.heat (fun n => e.past e.m history n *
            primeDrawWeight (e.primes e.m (history e.m))
              (harmonicLaw (e.primes e.m (history e.m))) s₀ n *
            bandWeight (e.band 0) n * bandWeight (e.band 1) n) (r j) (tests e.m)‖

end
end LocalUniformity.IterSpec
