import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.MeasureTheory.Function.LpSpace.Complete

open Filter MeasureTheory UniformSpace
open scoped ENNReal Topology

/-! Completeness and Cauchy representatives, from Appendix A.3 of the adopted paper. -/

namespace Specs.OrdinaryV89.ApComplete

section Lp

def lpCompleteType : Prop :=
  ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [CompleteSpace E],
    ∀ (μ : Measure X) (p : ℝ≥0∞) [Fact (1 ≤ p)], CompleteSpace (Lp E p μ)

/-- The subsequence has summable successive distances. Its signed pointwise tails
sum to the differences from the limit, and its absolute tails tend to zero in norm. -/
def lpFiniteType : Prop :=
  ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [CompleteSpace E],
    ∀ (μ : Measure X) (p : ℝ≥0∞) [Fact (1 ≤ p)], p < ∞ →
      ∀ f : ℕ → Lp E p μ, CauchySeq f →
        ∃ (σ : ℕ → ℕ) (g : Lp E p μ), StrictMono σ ∧
          Summable (fun j => dist (f (σ (j + 1))) (f (σ j))) ∧
          Tendsto f atTop (𝓝 g) ∧
          (∀ᵐ x ∂μ, Summable (fun j => ‖f (σ (j + 1)) x - f (σ j) x‖) ∧
            ∀ n : ℕ, HasSum (fun j : ℕ => f (σ (j + n + 1)) x - f (σ (j + n)) x)
              (g x - f (σ n) x)) ∧
          (∀ n : ℕ, MemLp
            (fun x => ∑' j : ℕ, ‖f (σ (j + n + 1)) x - f (σ (j + n)) x‖) p μ) ∧
          Tendsto (fun n : ℕ => eLpNorm
            (fun x => ∑' j : ℕ, ‖f (σ (j + n + 1)) x - f (σ (j + n)) x‖) p μ) atTop (𝓝 0)

/-- The whole sequence converges uniformly on the complement of a measurable null set. -/
def lpInfinityType : Prop :=
  ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [CompleteSpace E],
    ∀ (μ : Measure X) (f : ℕ → Lp E ∞ μ), CauchySeq f →
      ∃ (g : Lp E ∞ μ) (N : Set X), Tendsto f atTop (𝓝 g) ∧
        MeasurableSet N ∧ μ N = 0 ∧
        TendstoUniformlyOn (fun n x => f n x) (fun x => g x) atTop Nᶜ

end Lp

section Hilbert

def hilbertCompletionType : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E],
    CompleteSpace (Completion E) ∧
      DenseRange (Completion.toComplₗᵢ : E →ₗᵢ[𝕜] Completion E) ∧
      ∀ x y : E, inner 𝕜 (x : Completion E) (y : Completion E) = inner 𝕜 x y

/-- The canonical completion realizes the Cauchy sequence classes modulo
differences that tend to zero in norm. -/
def hilbertRepresentativesType : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E],
    (∀ u : ℕ → E, CauchySeq u →
      ∃ x : Completion E, Tendsto (fun n => (u n : Completion E)) atTop (𝓝 x)) ∧
    (∀ x : Completion E, ∃ u : ℕ → E, CauchySeq u ∧
      Tendsto (fun n => (u n : Completion E)) atTop (𝓝 x)) ∧
    ∀ (u v : ℕ → E) (x y : Completion E),
      Tendsto (fun n => (u n : Completion E)) atTop (𝓝 x) →
      Tendsto (fun n => (v n : Completion E)) atTop (𝓝 y) →
      (x = y ↔ Tendsto (fun n => ‖u n - v n‖) atTop (𝓝 0))

def hilbertInnerLimitType : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E],
    ∀ (u v : ℕ → E) (x y : Completion E),
      Tendsto (fun n => (u n : Completion E)) atTop (𝓝 x) →
      Tendsto (fun n => (v n : Completion E)) atTop (𝓝 y) →
      Tendsto (fun n => inner 𝕜 (u n) (v n)) atTop (𝓝 (inner 𝕜 x y))

end Hilbert

end Specs.OrdinaryV89.ApComplete
