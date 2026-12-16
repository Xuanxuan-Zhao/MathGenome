import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Moments
import Mathlib.Topology.ContinuousMap.Compact

open Filter MeasureTheory
open scoped Topology

namespace ShiftLimits.FiniteFourierSpec

noncomputable section

/-- An integer character of the finite product, including the empty product. -/
def monomial {ι : Type*} [Fintype ι] (a : ι → ℤ) : C(ι → Circle, ℂ) :=
  ⟨MomentsSpec.circleMonomial Finset.univ a, by
    classical
    unfold MomentsSpec.circleMonomial
    have hc (i : ι) : Continuous fun x : ι → Circle => (↑(x i ^ a i) : ℂ) :=
      continuous_subtype_val.comp ((continuous_apply i).zpow (a i))
    simpa only [Circle.coe_zpow] using continuous_finsetProd Finset.univ (fun i _ => hc i)⟩

/-- The trigonometric polynomials, as finite complex linear combinations of characters. -/
def polynomials (ι : Type*) [Fintype ι] : Submodule ℂ C(ι → Circle, ℂ) :=
  Submodule.span ℂ (Set.range (monomial (ι := ι)))

/-- The signed Fourier moment of a probability on the finite product. -/
def moment {ι : Type*} [Fintype ι] (μ : ProbabilityMeasure (ι → Circle)) (a : ι → ℤ) : ℂ :=
  ∫ x, monomial a x ∂(μ : Measure (ι → Circle))

abbrev monomialType := type_of% @monomial
abbrev polynomialsType := type_of% @polynomials
abbrev momentType := type_of% @moment

def approximationStatement : Prop :=
  ∀ {ι : Type*} [Fintype ι] (f : C(ι → Circle, ℂ)) (R ε : ℝ),
    ‖f‖ ≤ R → 0 < ε →
      ∃ p ∈ polynomials ι, ‖p‖ ≤ R ∧ ‖p - f‖ < ε

def uniquenessStatement : Prop :=
  ∀ {ι : Type*} [Fintype ι] (μ ν : ProbabilityMeasure (ι → Circle)),
    μ = ν ↔ ∀ a : ι → ℤ, moment μ a = moment ν a

def convergenceStatement : Prop :=
  ∀ {ι τ : Type*} [Fintype ι] (L : Filter τ)
    (μs : τ → ProbabilityMeasure (ι → Circle)) (μ : ProbabilityMeasure (ι → Circle)),
    ProcessSpec.WeakConverges L μs μ ↔
      ∀ a : ι → ℤ, Tendsto (fun j => moment (μs j) a) L (𝓝 (moment μ a))

end

end ShiftLimits.FiniteFourierSpec
