import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Function space inequalities and completeness from Appendix A.3. -/

open MeasureTheory Filter Set UniformSpace
open scoped ENNReal NNReal BigOperators Topology

namespace Specs.ShiftLimits.Classical.Lp

def aeIdentification : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Type*} [TopologicalSpace E] {f g : Ω → E}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ),
    AEEqFun.mk f hf = AEEqFun.mk g hg ↔ f =ᵐ[μ] g

def young : Prop :=
  ∀ {u v p q : ℝ}, 0 ≤ u → 0 ≤ v → p.HolderConjugate q →
    u * v ≤ u ^ p / p + v ^ q / q

/-- Extended conjugate exponents include the pairs `(1, ∞)` and `(∞, 1)`. -/
def holder : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : Ω → E} {g : Ω → F} {p q : ℝ≥0∞},
    ENNReal.HolderConjugate p q → MemLp f p μ → MemLp g q μ →
    Integrable (fun x ↦ ‖f x‖ * ‖g x‖) μ ∧
      (∫ x, ‖f x‖ * ‖g x‖ ∂μ) ≤ lpNorm f p μ * lpNorm g q μ

/-- The real conjugate exponents in the paper give finite extended exponents. -/
def holderReal : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : Ω → E} {g : Ω → F} {p q : ℝ},
    Real.HolderConjugate p q → MemLp f (ENNReal.ofReal p) μ → MemLp g (ENNReal.ofReal q) μ →
    Integrable (fun x ↦ ‖f x‖ * ‖g x‖) μ ∧
      (∫ x, ‖f x‖ * ‖g x‖ ∂μ) ≤ lpNorm f (ENNReal.ofReal p) μ * lpNorm g (ENNReal.ofReal q) μ

def cauchySchwarz : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : Ω → E} {g : Ω → F}, MemLp f 2 μ → MemLp g 2 μ →
    (∫ x, ‖f x‖ * ‖g x‖ ∂μ) ≤ lpNorm f 2 μ * lpNorm g 2 μ

def minkowski : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Type*} [NormedAddCommGroup E] {f g : Ω → E} {p : ℝ≥0∞},
    1 ≤ p → MemLp f p μ → MemLp g p μ →
    MemLp (f + g) p μ ∧ lpNorm (f + g) p μ ≤ lpNorm f p μ + lpNorm g p μ

def normZero : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Type*} [NormedAddCommGroup E] {f : Ω → E} {p : ℝ≥0∞},
    1 ≤ p → MemLp f p μ → (lpNorm f p μ = 0 ↔ f =ᵐ[μ] 0)

def supportingLine : Prop :=
  ∀ {s : Set ℝ} {φ : ℝ → ℝ} {m : ℝ}, ConvexOn ℝ s φ → m ∈ interior s →
    ∃ c : ℝ, ∀ y ∈ s, φ m + c * (y - m) ≤ φ y

/-- A convex subset of the real line represents any interval, with arbitrary
endpoint inclusion. The conclusion also locates the mean in that interval. -/
def jensen : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : Set ℝ} {φ : ℝ → ℝ} {X : Ω → ℝ},
    ConvexOn ℝ s φ → (∀ᵐ x ∂μ, X x ∈ s) → Integrable X μ →
    Integrable (φ ∘ X) μ →
    (∫ x, X x ∂μ) ∈ s ∧ φ (∫ x, X x ∂μ) ≤ ∫ x, φ (X x) ∂μ

def jensenBoundary : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : Set ℝ} {X : Ω → ℝ}, Convex ℝ s → (∀ᵐ x ∂μ, X x ∈ s) →
    Integrable X μ → (∫ x, X x ∂μ) ∉ interior s →
    X =ᵐ[μ] fun _ ↦ ∫ x, X x ∂μ

def finiteJensen : Prop :=
  ∀ {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    {t : Finset ι} {s : Set E} {φ : E → ℝ} {w : ι → ℝ} {x : ι → E},
    ConvexOn ℝ s φ → (∀ i ∈ t, 0 ≤ w i) → (∑ i ∈ t, w i) = 1 →
    (∀ i ∈ t, x i ∈ s) →
    (∑ i ∈ t, w i • x i) ∈ s ∧ φ (∑ i ∈ t, w i • x i) ≤ ∑ i ∈ t, w i * φ (x i)

def markov : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} {a : ℝ}, 0 < a → (∀ᵐ x ∂μ, 0 ≤ Y x) →
    Integrable Y μ → μ.real {x | a ≤ Y x} ≤ (∫ x, Y x ∂μ) / a

/-- Markov's inequality with the extended expectation of a nonnegative random variable. -/
def markovExtended : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} {a : ℝ}, 0 < a → (∀ᵐ x ∂μ, 0 ≤ Y x) → AEMeasurable Y μ →
    μ {x | a ≤ Y x} ≤ (∫⁻ x, ENNReal.ofReal (Y x) ∂μ) / ENNReal.ofReal a

section Lp

def lpComplete : Prop :=
  ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [CompleteSpace E],
    ∀ (μ : Measure X) (p : ℝ≥0∞) [Fact (1 ≤ p)], CompleteSpace (Lp E p μ)

/-- The subsequence has summable successive distances. Its signed pointwise tails
sum to the differences from the limit, and its absolute tails tend to zero in norm.
The subsequence converges almost everywhere to the norm limit. -/
def lpFinite : Prop :=
  ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [CompleteSpace E],
    ∀ (μ : Measure X) (p : ℝ≥0∞) [Fact (1 ≤ p)], p < ∞ →
      ∀ f : ℕ → Lp E p μ, CauchySeq f →
        ∃ (σ : ℕ → ℕ) (g : Lp E p μ), StrictMono σ ∧
          Summable (fun j => dist (f (σ (j + 1))) (f (σ j))) ∧
          Tendsto f atTop (𝓝 g) ∧
          (∀ᵐ x ∂μ, Summable (fun j => ‖f (σ (j + 1)) x - f (σ j) x‖) ∧
            ∀ n : ℕ, HasSum (fun j : ℕ => f (σ (j + n + 1)) x - f (σ (j + n)) x)
              (g x - f (σ n) x)) ∧
          (∀ᵐ x ∂μ, Tendsto (fun n => f (σ n) x) atTop (𝓝 (g x))) ∧
          (∀ n : ℕ, MemLp
            (fun x => ∑' j : ℕ, ‖f (σ (j + n + 1)) x - f (σ (j + n)) x‖) p μ) ∧
          Tendsto (fun n : ℕ => eLpNorm
            (fun x => ∑' j : ℕ, ‖f (σ (j + n + 1)) x - f (σ (j + n)) x‖) p μ) atTop (𝓝 0)

/-- The whole sequence converges uniformly on the complement of a measurable null set. -/
def lpInfinity : Prop :=
  ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [CompleteSpace E],
    ∀ (μ : Measure X) (f : ℕ → Lp E ∞ μ), CauchySeq f →
      ∃ (g : Lp E ∞ μ) (N : Set X), Tendsto f atTop (𝓝 g) ∧
        MeasurableSet N ∧ μ N = 0 ∧
        TendstoUniformlyOn (fun n x => f n x) (fun x => g x) atTop Nᶜ

end Lp

section Hilbert

def hilbertCompletion : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E],
    CompleteSpace (Completion E) ∧
      DenseRange (Completion.toComplₗᵢ : E →ₗᵢ[𝕜] Completion E) ∧
      ∀ x y : E, inner 𝕜 (x : Completion E) (y : Completion E) = inner 𝕜 x y

/-- The canonical completion realizes the Cauchy sequence classes modulo
differences that tend to zero in norm. -/
def hilbertRepresentatives : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E],
    (∀ u : ℕ → E, CauchySeq u →
      ∃ x : Completion E, Tendsto (fun n => (u n : Completion E)) atTop (𝓝 x)) ∧
    (∀ x : Completion E, ∃ u : ℕ → E, CauchySeq u ∧
      Tendsto (fun n => (u n : Completion E)) atTop (𝓝 x)) ∧
    ∀ (u v : ℕ → E) (x y : Completion E),
      Tendsto (fun n => (u n : Completion E)) atTop (𝓝 x) →
      Tendsto (fun n => (v n : Completion E)) atTop (𝓝 y) →
      (x = y ↔ Tendsto (fun n => ‖u n - v n‖) atTop (𝓝 0))

def hilbertInnerLimit : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E],
    ∀ (u v : ℕ → E) (x y : Completion E),
      Tendsto (fun n => (u n : Completion E)) atTop (𝓝 x) →
      Tendsto (fun n => (v n : Completion E)) atTop (𝓝 y) →
      Tendsto (fun n => inner 𝕜 (u n) (v n)) atTop (𝓝 (inner 𝕜 x y))

end Hilbert

end Specs.ShiftLimits.Classical.Lp
