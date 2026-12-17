import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

open Filter Function MeasureTheory
open scoped Topology ENNReal ComplexConjugate

namespace ComplexShiftLimits.MeanProjection.Specs

universe u v

/-- The sub-σ-algebra of measurable events invariant under preimage modulo null sets. -/
def InvariantField : Type (u + 1) :=
  ∀ {Ω : Type u} [MeasurableSpace Ω], Measure Ω → (Ω → Ω) → MeasurableSpace Ω

def invariantFieldValue : InvariantField := by
  intro Ω m μ T
  refine ⟨fun A => MeasurableSet A ∧ T ⁻¹' A =ᵐ[μ] A, ⟨MeasurableSet.empty, by simp⟩,
    ?_, ?_⟩
  · intro A hA
    refine ⟨hA.1.compl, ?_⟩
    filter_upwards [hA.2] with x hx
    exact congrArg Not hx
  · intro A hA
    refine ⟨MeasurableSet.iUnion (fun n => (hA n).1), ?_⟩
    filter_upwards [ae_all_iff.mpr (fun n => (hA n).2)] with x hx
    simp only [Set.mem_preimage, Set.mem_iUnion]
    exact propext (exists_congr (fun n => Iff.of_eq (hx n)))

/-- Pullback by a measure-preserving transformation on complex L². -/
def Koopman : Type (u + 1) :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω},
    MeasurePreserving T μ μ → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)

noncomputable def koopmanValue : Koopman :=
  fun {_} [_] {_} {_} hT => (Lp.compMeasurePreservingₗᵢ ℂ _ hT).toContinuousLinearMap

/-- Strong convergence of Cesàro averages of a unitary operator to its fixed-space projection. -/
def UnitaryMeanProjection : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] (T : E ≃ₗᵢ[𝕜] E) (x : E),
    let U := T.toLinearIsometry.toContinuousLinearMap
    Tendsto (fun N => birkhoffAverage 𝕜 U id N x) atTop
      (𝓝 ((U.eqLocus (1 : E →L[𝕜] E)).starProjection x))

/-- Strong convergence of the averages of powers of the rotated unitary operator to the
orthogonal projection onto the λ-eigenspace. -/
def TwistedMeanProjection : Prop :=
  ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E ≃ₗᵢ[ℂ] E) (z : ℂ), ‖z‖ = 1 → ∀ x : E,
    let U := T.toLinearIsometry.toContinuousLinearMap
    Tendsto (fun N => birkhoffAverage ℂ (conj z • U : E →L[ℂ] E) id N x) atTop
      (𝓝 ((U.eqLocus ((z • (1 : E →L[ℂ] E) : E →L[ℂ] E).toLinearMap)).starProjection x))

/-- The Koopman fixed subspace consists of the L² classes measurable for the invariant field. -/
def FixedSubspace : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ),
    (koopmanValue hT).eqLocus (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) =
      lpMeas ℂ ℂ (invariantFieldValue μ T) 2 μ

/-- Ergodicity is equivalent to the fixed vectors being exactly the a.e. constant classes. -/
def ErgodicIffFixedConstants : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ),
    Ergodic T μ ↔ ∀ f : Lp ℂ 2 μ,
      koopmanValue hT f = f ↔ ∃ c : ℂ, (f : Ω → ℂ) =ᵐ[μ] Function.const Ω c

/-- The L² time averages converge to projection on the invariant field. -/
def KoopmanMeanProjection : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) (f : Lp ℂ 2 μ),
    ∃ hm : invariantFieldValue μ T ≤ mΩ,
      letI : Fact (invariantFieldValue μ T ≤ mΩ) := ⟨hm⟩
      Tendsto (fun N => birkhoffAverage ℂ (koopmanValue hT) id N f) atTop
        (𝓝 ((lpMeas ℂ ℂ (invariantFieldValue μ T) 2 μ).starProjection f))

end ComplexShiftLimits.MeanProjection.Specs
