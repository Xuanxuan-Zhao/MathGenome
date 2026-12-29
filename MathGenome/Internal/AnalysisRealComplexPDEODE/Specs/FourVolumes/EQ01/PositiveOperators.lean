import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Evolution
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Semigroups.SelfAdjointSmoothing
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! EQ01, Losing part of the initial space. The subspace may be zero.
Generation and resolvent existence for nonnegative self-adjoint operators
are separate spectral results. No spectral data are part of positivity. -/
noncomputable section
open ExpandedFA ExpandedFA.Unbounded ExpandedFA.Semigroups Filter Topology
open scoped NNReal InnerProductSpace Classical
namespace FourVolumes.EQ01.PositiveOperators.Expected

abbrev NonnegativeSelfAdjointSignature := ∀ {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H],
    Operator 𝕜 H H → Prop

abbrev NonnegativeSelfAdjointValue {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    Operator 𝕜 H H → Prop :=
  SelfAdjointSmoothing.NonnegativeSelfAdjoint

abbrev enlargedGraphSignature := ∀ {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H],
    (K : ClosedSubmodule 𝕜 H) → Operator 𝕜 K K → Set (H × H)

abbrev enlargedGraphValue {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    (K : ClosedSubmodule 𝕜 H) → Operator 𝕜 K K → Set (H × H) :=
  fun K A => {p | ∃ (v : A.domain) (z : H), z ∈ K.toSubmoduleᗮ ∧
    p = (((v : K) : H), (A v : H) + z)}

abbrev IsNonnegativeSelfAdjointGraphSignature := ∀ {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H],
    Set (H × H) → Prop

abbrev IsNonnegativeSelfAdjointGraphValue {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    Set (H × H) → Prop :=
  fun G => ∃ (K : ClosedSubmodule 𝕜 H) (A : Operator 𝕜 K K),
    NonnegativeSelfAdjointValue A ∧ G = enlargedGraphValue K A

abbrev projectionSignature := ∀ {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H],
    (K : ClosedSubmodule 𝕜 H) → (H →L[𝕜] H)

abbrev projectionValue {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    (K : ClosedSubmodule 𝕜 H) → (H →L[𝕜] H) :=
  fun K => K.toSubmodule.starProjection

abbrev projectedResolventSignature := ∀ {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H],
    (K : ClosedSubmodule 𝕜 H) → Operator 𝕜 K K → {r : ℝ // 0 < r} → (H →L[𝕜] H)

abbrev projectedResolventValue {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    (K : ClosedSubmodule 𝕜 H) → Operator 𝕜 K K → {r : ℝ // 0 < r} → (H →L[𝕜] H) :=
  fun K A r => K.toSubmodule.subtypeL ∘L
    (OperatorDomainsSpec.resolventValue (algebraMap ℝ 𝕜 r.val) (-A)) ∘L
    K.toSubmodule.orthogonalProjectionOnto

abbrev IsHeatSemigroupSignature := ∀ {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H],
    Operator 𝕜 H H → C0Semigroup 𝕜 H → Prop

abbrev IsHeatSemigroupValue {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    Operator 𝕜 H H → C0Semigroup 𝕜 H → Prop :=
  fun A T => Evolution.Expected.GeneratorValue T = -A ∧ ∀ t, ‖T.operators t‖ ≤ 1

/-- Choose one semigroup for all times. Outside the generation locus
the family is totalized by the identity. -/
abbrev heatSignature := ∀ {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H],
    Operator 𝕜 H H → (ℝ≥0 → H →L[𝕜] H)

abbrev heatValue {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    Operator 𝕜 H H → (ℝ≥0 → H →L[𝕜] H) :=
  fun A => if h : ∃ T, IsHeatSemigroupValue A T then h.choose.operators
    else fun _ => ContinuousLinearMap.id 𝕜 H

abbrev projectedHeatSignature := ∀ {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H],
    (K : ClosedSubmodule 𝕜 H) → Operator 𝕜 K K → (ℝ≥0 → H →L[𝕜] H)

abbrev projectedHeatValue {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    (K : ClosedSubmodule 𝕜 H) → Operator 𝕜 K K → (ℝ≥0 → H →L[𝕜] H) :=
  fun K A t => K.toSubmodule.subtypeL ∘L heatValue (H := K) A t ∘L
    K.toSubmodule.orthogonalProjectionOnto

abbrev StrongConvergenceSignature := ∀ {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H],
    (ℕ → (H →L[𝕜] H)) → (H →L[𝕜] H) → Prop

abbrev StrongConvergenceValue {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    (ℕ → (H →L[𝕜] H)) → (H →L[𝕜] H) → Prop :=
  fun F G => ∀ x : H, Tendsto (fun n => F n x) atTop (𝓝 (G x))

abbrev StrongUniformOnSignature := ∀ {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H],
    (ℕ → (ℝ≥0 → H →L[𝕜] H)) → (ℝ≥0 → H →L[𝕜] H) → Set ℝ≥0 → Prop

abbrev StrongUniformOnValue {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    (ℕ → (ℝ≥0 → H →L[𝕜] H)) → (ℝ≥0 → H →L[𝕜] H) → Set ℝ≥0 → Prop :=
  fun F G I => ∀ x : H, TendstoUniformlyOn (fun n t => F n t x) (fun t => G t x) atTop I

abbrev StrongAwayFromZeroSignature := ∀ {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H],
    (ℕ → (ℝ≥0 → H →L[𝕜] H)) → (ℝ≥0 → H →L[𝕜] H) → Prop

abbrev StrongAwayFromZeroValue {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    (ℕ → (ℝ≥0 → H →L[𝕜] H)) → (ℝ≥0 → H →L[𝕜] H) → Prop :=
  fun F G => ∀ δ b : ℝ≥0, 0 < δ → δ < b → StrongUniformOnValue F G (Set.Icc δ b)

abbrev StrongDownToZeroSignature := ∀ {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H],
    (ℕ → (ℝ≥0 → H →L[𝕜] H)) → (ℝ≥0 → H →L[𝕜] H) → Prop

abbrev StrongDownToZeroValue {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    (ℕ → (ℝ≥0 → H →L[𝕜] H)) → (ℝ≥0 → H →L[𝕜] H) → Prop :=
  fun F G => ∀ b : ℝ≥0, 0 < b → StrongUniformOnValue F G (Set.Ioc 0 b)

end FourVolumes.EQ01.PositiveOperators.Expected
