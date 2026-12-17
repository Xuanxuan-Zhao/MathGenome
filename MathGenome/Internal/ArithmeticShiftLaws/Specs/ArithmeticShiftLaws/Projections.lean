import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Measure.NullMeasurable

open MeasureTheory Filter
open scoped Topology ENNReal symmDiff

namespace ArithmeticShiftLaws.Projections.Specs

universe u v

/-- Orthogonal projection is the unique nearest point and has orthogonal residual. -/
def Projection : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] (V : ClosedSubmodule 𝕜 E) (x : E),
  let p := V.toSubmodule.starProjection x
  p ∈ V ∧
    ‖x - p‖ = Metric.infDist x (V : Set E) ∧
    (∀ v ∈ V, ‖x - v‖ = Metric.infDist x (V : Set E) → v = p) ∧
    ∀ v ∈ V, inner 𝕜 v (x - p) = 0

/-- The squared distance of two nested projections is the absolute difference
of their squared norms. -/
def NestedProjectionDistance : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] (U V : ClosedSubmodule 𝕜 E) (x : E),
  (U ≤ V ∨ V ≤ U) →
    ‖V.toSubmodule.starProjection x - U.toSubmodule.starProjection x‖ ^ 2 =
      |‖V.toSubmodule.starProjection x‖ ^ 2 - ‖U.toSubmodule.starProjection x‖ ^ 2|

/-- An increasing union of linear spaces is linear, so its closure is its closed span. -/
def IncreasingProjectionLimit : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] (V : ℕ → ClosedSubmodule 𝕜 E),
  Monotone V →
    (((⨆ n, V n : ClosedSubmodule 𝕜 E) : Set E) = closure (⋃ n, (V n : Set E))) ∧
    ∀ x : E, Tendsto (fun n => (V n).toSubmodule.starProjection x) atTop
      (𝓝 ((⨆ n, V n : ClosedSubmodule 𝕜 E).toSubmodule.starProjection x))

/-- Projection onto decreasing closed spaces converges in norm to projection onto
their intersection. -/
def DecreasingProjectionLimit : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] (V : ℕ → ClosedSubmodule 𝕜 E),
  Antitone V →
    (((⨅ n, V n : ClosedSubmodule 𝕜 E) : Set E) = ⋂ n, (V n : Set E)) ∧
    ∀ x : E, Tendsto (fun n => (V n).toSubmodule.starProjection x) atTop
      (𝓝 ((⨅ n, V n : ClosedSubmodule 𝕜 E).toSubmodule.starProjection x))

/-- The subfield L² submodule is closed and consists of classes with a
subfield-measurable representative. -/
def ClosedL2 : Prop :=
  ∀ {Ω : Type u} {𝕜 : Type v} [mΩ : MeasurableSpace Ω] [RCLike 𝕜] {μ : Measure Ω}
    (m : MeasurableSpace Ω),
  m ≤ mΩ →
    IsClosed (@lpMeas Ω 𝕜 𝕜 _ _ _ m mΩ 2 μ : Set (Lp 𝕜 2 μ)) ∧
    ∀ f : Lp 𝕜 2 μ, f ∈ @lpMeas Ω 𝕜 𝕜 _ _ _ m mΩ 2 μ ↔ AEStronglyMeasurable[m] f μ

/-- The orthogonal projection on the subfield L² submodule represents
conditional expectation. -/
def ConditionalProjection : Prop :=
  ∀ {Ω : Type u} {𝕜 : Type v} [mΩ : MeasurableSpace Ω] [RCLike 𝕜] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (Y : Ω → 𝕜) (hY : MemLp Y 2 μ),
  letI : Fact (m ≤ mΩ) := ⟨hm⟩
  ((@lpMeas Ω 𝕜 𝕜 _ _ _ m mΩ 2 μ).starProjection (hY.toLp Y) : Lp 𝕜 2 μ) =ᵐ[μ] μ[Y | m]

/-- Conditional expectation is characterized by testing integrals on all events
of the conditioning field. -/
def ConditionalTestIntegrals : Prop :=
  ∀ {Ω : Type u} {𝕜 : Type v} [mΩ : MeasurableSpace Ω] [RCLike 𝕜] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (m : MeasurableSpace Ω) (Y : Ω → 𝕜),
  m ≤ mΩ → Integrable Y μ →
    Integrable (μ[Y | m]) μ ∧ StronglyMeasurable[m] (μ[Y | m]) ∧
    (∀ A : Set Ω, MeasurableSet[m] A →
      ∫ x in A, μ[Y | m] x ∂μ = ∫ x in A, Y x ∂μ) ∧
    ∀ Z : Ω → 𝕜, Integrable Z μ → AEStronglyMeasurable[m] Z μ →
      (∀ A : Set Ω, MeasurableSet[m] A → ∫ x in A, Z x ∂μ = ∫ x in A, Y x ∂μ) →
      Z =ᵐ[μ] μ[Y | m]

def ConditionalTower : Prop :=
  ∀ {Ω : Type u} {𝕜 : Type v} [mΩ : MeasurableSpace Ω] [RCLike 𝕜] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (m n : MeasurableSpace Ω) (Y : Ω → 𝕜),
  m ≤ n → n ≤ mΩ → Integrable Y μ → μ[μ[Y | n] | m] =ᵐ[μ] μ[Y | m]

def ConditionalNonneg : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (m : MeasurableSpace Ω) (Y : Ω → ℝ),
  m ≤ mΩ → Integrable Y μ → 0 ≤ᵐ[μ] Y → 0 ≤ᵐ[μ] μ[Y | m]

def ConditionalBounds : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (m : MeasurableSpace Ω) (Y : Ω → ℝ) (a b : ℝ),
  m ≤ mΩ → Integrable Y μ →
    (∀ᵐ x ∂μ, a ≤ Y x ∧ Y x ≤ b) → ∀ᵐ x ∂μ, a ≤ μ[Y | m] x ∧ μ[Y | m] x ≤ b

def ConditionalNormBound : Prop :=
  ∀ {Ω : Type u} {𝕜 : Type v} [mΩ : MeasurableSpace Ω] [RCLike 𝕜] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (m : MeasurableSpace Ω) (Y : Ω → 𝕜) (b : ℝ),
  m ≤ mΩ → Integrable Y μ →
    (∀ᵐ x ∂μ, ‖Y x‖ ≤ b) → ∀ᵐ x ∂μ, ‖μ[Y | m] x‖ ≤ b

/-- Each event of the generated field can be approximated in probability by
an event in a single stage of the increasing sequence. -/
def EventApproximation : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (F : ℕ → MeasurableSpace Ω),
  (∀ n, F n ≤ mΩ) → Monotone F →
    ∀ A : Set Ω, MeasurableSet[⨆ n, F n] A →
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ (n : ℕ) (B : Set Ω), MeasurableSet[F n] B ∧ μ (B ∆ A) < ε

def L2Closure : Prop :=
  ∀ {Ω : Type u} {𝕜 : Type v} [mΩ : MeasurableSpace Ω] [RCLike 𝕜] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (F : ℕ → MeasurableSpace Ω),
  (∀ n, F n ≤ mΩ) → Monotone F →
    closure (⋃ n, (lpMeas 𝕜 𝕜 (F n) 2 μ : Set (Lp 𝕜 2 μ))) =
      (lpMeas 𝕜 𝕜 (⨆ n, F n) 2 μ : Set (Lp 𝕜 2 μ))

def L2Convergence : Prop :=
  ∀ {Ω : Type u} {𝕜 : Type v} [mΩ : MeasurableSpace Ω] [RCLike 𝕜] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (F : ℕ → MeasurableSpace Ω) (Y : Ω → 𝕜),
  (∀ n, F n ≤ mΩ) → Monotone F → MemLp Y 2 μ →
    Tendsto (fun n => eLpNorm (μ[Y | F n] - μ[Y | ⨆ j, F j]) 2 μ) atTop (𝓝 0)


/-- Bounded observables belong to L² on a probability space, and their
conditional expectations are represented by the same orthogonal projection. -/
def BoundedConditionalProjection : Prop :=
  ∀ {Ω : Type u} {𝕜 : Type v} [mΩ : MeasurableSpace Ω] [RCLike 𝕜] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (Y : Ω → 𝕜) (b : ℝ),
    AEStronglyMeasurable[mΩ] Y μ → (∀ᵐ x ∂μ, ‖Y x‖ ≤ b) →
    ∃ hY : MemLp Y 2 μ,
      letI : Fact (m ≤ mΩ) := ⟨hm⟩
      ((@lpMeas Ω 𝕜 𝕜 _ _ _ m mΩ 2 μ).starProjection (hY.toLp Y) : Lp 𝕜 2 μ)
        =ᵐ[μ] μ[Y | m]

/-- Completion of a subfield uses almost-everywhere equality for the ambient
measure, and lies inside the completed ambient field. -/
def AmbientCompletion : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (m : MeasurableSpace Ω), m ≤ mΩ →
    m ≤ eventuallyMeasurableSpace m (ae μ) ∧
      eventuallyMeasurableSpace m (ae μ) ≤ eventuallyMeasurableSpace mΩ (ae μ)

/-- Completing successive fields and then generating a field gives the
ambient completion of the field generated by the original sequence. -/
def CompletedJoin : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (F : ℕ → MeasurableSpace Ω),
    (⨆ n, eventuallyMeasurableSpace (F n) (ae μ)) =
      eventuallyMeasurableSpace (⨆ n, F n) (ae μ)

/-- On a complete ambient probability space, adjoining ambient null sets to
the conditioning field preserves conditional expectation almost everywhere. -/
def ConditionalCompletion : Prop :=
  ∀ {Ω : Type u} {𝕜 : Type v} [mΩ : MeasurableSpace Ω] [RCLike 𝕜] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [μ.IsComplete] (m : MeasurableSpace Ω) (Y : Ω → 𝕜),
    m ≤ mΩ → Integrable Y μ →
      μ[Y | eventuallyMeasurableSpace m (ae μ)] =ᵐ[μ] μ[Y | m]

end ArithmeticShiftLaws.Projections.Specs
