import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.SemigroupFacts
import Mathlib.Topology.ContinuousMap.Compact

noncomputable section
open ExpandedFA ExpandedFA.Semigroups MeasureTheory Set
open scoped NNReal
namespace FourVolumes.EQ01.VolterraLocal

variable {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]

structure Data (S : C0Semigroup 𝕜 X) (R : ℝ → Y →L[𝕜] X) (F : X → Y)
    (c γ : ℝ) : Prop where
  strong : ∀ y, ContinuousOn (fun r => R r y) (Ioi 0)
  compat : ∀ (t : ℝ≥0) (s : ℝ), 0 < s → ∀ y, S.operators t (R s y) = R (t + s) y
  bound : ∀ r ∈ Ioc (0 : ℝ) 1, ‖R r‖ ≤ c * r ^ (-γ)
  nonneg : 0 ≤ γ
  lt : γ < 1
  lip : ∀ a : ℝ, 0 ≤ a → ∃ L : ℝ≥0, LipschitzOnWith L F (Metric.closedBall 0 a)

abbrev Time (T : ℝ≥0) := Icc (0 : ℝ) (T : ℝ)
abbrev Path (T : ℝ≥0) (E : Type*) [TopologicalSpace E] := C(Time T, E)

def extendPath {T : ℝ≥0} (u : Path T X) (s : ℝ) := u (Set.projIcc (0 : ℝ) (T : ℝ) T.2 s)

def free (S : C0Semigroup 𝕜 X) (x : X) (T : ℝ≥0) (t : Time T) :=
  S.operators (Real.toNNReal t) x

def term (R : ℝ → Y →L[𝕜] X) (F : X → Y) {T : ℝ≥0} (u : Path T X) (t : Time T) :=
  letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  ∫ s in (0 : ℝ)..t.val, R (t.val - s) (F (extendPath u s))

def radius (S : C0Semigroup 𝕜 X) (K : ℝ) :=
  (⨆ t : Icc (0 : ℝ≥0) 1, ‖S.operators t‖) * K + 1

def factor (c b γ : ℝ) (T : ℝ≥0) := c * b * (T : ℝ) ^ (1 - γ) / (1 - γ)

namespace Expected

def finite_interval : Prop :=
  ∀ {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {S : C0Semigroup 𝕜 X} {R : ℝ → Y →L[𝕜] X} {F : X → Y} {c γ : ℝ},
    Data S R F c γ → ∀ (T : ℝ≥0) (u : Path T X) (x : X),
    (∀ t : Time T, IntervalIntegrable (fun s => R (t.val - s) (F (extendPath u s)))
      volume 0 t.val) ∧ Continuous (term R F u) ∧
    Continuous (fun t => free S x T t + term R F u t)

def estimates : Prop :=
  ∀ {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {S : C0Semigroup 𝕜 X} {R : ℝ → Y →L[𝕜] X} {F : X → Y} {c γ : ℝ},
    Data S R F c γ → ∀ (T : ℝ≥0), T ≤ 1 → ∀ (a B : ℝ) (L : ℝ≥0),
    (∀ z ∈ Metric.closedBall (0 : X) a, ‖F z‖ ≤ B) →
    LipschitzOnWith L F (Metric.closedBall 0 a) →
    ∀ (u v : Path T X), (∀ t, ‖u t‖ ≤ a) → (∀ t, ‖v t‖ ≤ a) →
    ∀ t, ‖term R F u t‖ ≤ factor c B γ T ∧
      dist (term R F u t) (term R F v t) ≤ factor c L γ T * dist u v

def local_fixed_point : Prop :=
  ∀ {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {S : C0Semigroup 𝕜 X} {R : ℝ → Y →L[𝕜] X} {F : X → Y} {c γ : ℝ},
    Data S R F c γ → ∀ K : ℝ, 0 ≤ K →
    ∃ (L : ℝ≥0) (T : ℝ≥0), 0 < T ∧ T ≤ 1 ∧
      LipschitzOnWith L F (Metric.closedBall 0 (radius S K)) ∧
      factor c (‖F 0‖ + L * radius S K) γ T < 1/2 ∧ factor c L γ T < 1/2 ∧
      ∀ x : X, ‖x‖ ≤ K → ∃! u : Path T X,
        (∀ t, dist (u t) (free S x T t) ≤ 1) ∧
        ∀ t, u t = free S x T t + term R F u t

end Expected
end FourVolumes.EQ01.VolterraLocal
