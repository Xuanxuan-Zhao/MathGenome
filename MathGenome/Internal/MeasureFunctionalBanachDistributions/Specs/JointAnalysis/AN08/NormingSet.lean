import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open MeasureTheory
namespace JointAnalysis.AN08.NormingSet.Spec
universe u v w

variable {𝕜 : Type u} {X : Type v} {Y : Type w}
  [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

def normingType := ∀ {𝕜 : Type u} {X : Type v} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X], Set (WeakDual 𝕜 X) → Prop

def normingValue (K : Set (WeakDual 𝕜 X)) : Prop :=
  K.Nonempty ∧ IsCompact K ∧ (∀ φ ∈ K, ‖φ.toStrongDual‖ ≤ 1) ∧
    ∀ x : X, ‖x‖ = ⨆ φ : K, ‖φ.val x‖

def evaluationType := ∀ {𝕜 : Type u} {X : Type v} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] (K : Set (WeakDual 𝕜 X)),
    X →ₗ[𝕜] C(K, 𝕜)

noncomputable def evaluationValue (K : Set (WeakDual 𝕜 X)) : X →ₗ[𝕜] C(K, 𝕜) where
  toFun x := ⟨fun φ => φ.val x, (WeakDual.eval_continuous x).comp continuous_subtype_val⟩
  map_add' x y := by ext φ; exact map_add φ.val x y
  map_smul' a x := by ext φ; exact map_smul φ.val a x

def evaluationNorm : Prop :=
  ∀ {𝕜 : Type u} {X : Type v} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (K : Set (WeakDual 𝕜 X)) (h : normingValue K) (x : X),
    letI : CompactSpace K := isCompact_iff_compactSpace.mp h.2.1
    ‖evaluationValue K x‖ = ‖x‖

def fullBall : Prop :=
  ∀ (𝕜 : Type u) (X : Type v) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X],
    normingValue {φ : WeakDual 𝕜 X | ‖φ.toStrongDual‖ ≤ 1}

def dominationType := ∀ {𝕜 : Type u} {X : Type v} {Y : Type w}
  [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [CompleteSpace X] [CompleteSpace Y] (K : Set (WeakDual 𝕜 X))
  [MeasurableSpace K] [BorelSpace K], (X →L[𝕜] Y) → ℝ → ℝ → Measure K → Prop

def dominationValue [CompleteSpace X] [CompleteSpace Y]
    (K : Set (WeakDual 𝕜 X)) [MeasurableSpace K] [BorelSpace K]
    (T : X →L[𝕜] Y) (p c : ℝ) (μ : Measure K) : Prop :=
  normingValue K ∧ 1 ≤ p ∧ 0 ≤ c ∧ IsProbabilityMeasure μ ∧ μ.Regular ∧
    ∀ x : X, ‖T x‖ ≤ c * (∫ φ : K, ‖φ.val x‖ ^ p ∂μ) ^ (1 / p)

end JointAnalysis.AN08.NormingSet.Spec
