import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.MollifierKernel
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RadonData
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

noncomputable section
open MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal
namespace A056.Smoothing

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

def inside (Ω : Set (E d)) (t : ℝ) := {x | closedBall x t ⊆ Ω}

def byFunction (Ω : Set (E d)) (u : E d → V) (φ : E d → ℝ) : V :=
  ∫ y in Ω, φ y • u y

def byMeasure {Ω : Set (E d)} (μ : Measure Ω) (φ : E d → ℝ) : ℝ :=
  ∫ y, φ y.val ∂μ

open scoped Classical in
def byVector {Ω : Set (E d)} (μ : LocalVectorMeasure Ω V) (φ : E d → ℝ) : V :=
  if h : ∃ U : RCOpen Ω, tsupport (fun y : Ω => φ y.val) ⊆ U.val then
    ∫ᵛ y, φ y.val ∂[ContinuousLinearMap.lsmul ℝ ℝ; μ.val h.choose]
  else 0

def smooth (T : (E d → ℝ) → V) (t : ℝ) (x : E d) : V :=
  T (fun y => scaledMollifier d t (x - y))

def diff : List (E d) → (E d → V) → E d → V
  | [], f => f
  | v :: vs, f => fun x => fderiv ℝ (diff vs f) x v

def regularizes (Ω : Set (E d)) (T : (E d → ℝ) → V) : Prop :=
  ∀ t : ℝ, 0 < t → ContDiffOn ℝ ∞ (smooth T t) (inside Ω t) ∧
    ∀ vs x, x ∈ inside Ω t →
      diff vs (smooth T t) x = T (fun y => diff vs (scaledMollifier d t) (x - y))

def weak (Ω : Set (E d)) (vs : List (E d)) (T S : (E d → ℝ) → V) : Prop :=
  ∀ φ : E d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    S φ = T (fun y => ((-1 : ℝ) ^ vs.length) * diff vs φ y)

def vague (Ω : Set (E d)) (T : (E d → ℝ) → V) : Prop :=
  ∀ φ : E d → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    Tendsto (fun t => byFunction Ω (smooth T t) φ) (𝓝[>] 0) (𝓝 (T φ))

namespace Spec

def functionSmooth : Prop := ∀ {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] (Ω : Set (E d))
  (u : E d → V), IsOpen Ω → LocallyIntegrableOn u Ω →
  regularizes Ω (byFunction Ω u) ∧
  ∀ t, 0 < t → ∀ x ∈ inside Ω t, ‖smooth (byFunction Ω u) t x‖ ≤
    smooth (byFunction Ω (fun y => ‖u y‖)) t x

def measureSmooth : Prop := ∀ {d : ℕ} (Ω : Set (E d))
  (μ : Measure Ω), IsOpen Ω → IsLocallyFiniteMeasure μ →
  regularizes Ω (byMeasure μ) ∧ vague Ω (byMeasure μ) ∧
  ∀ t, 0 < t → ∀ x ∈ inside Ω t, 0 ≤ smooth (byMeasure μ) t x

def vectorSmooth : Prop := ∀ {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] (Ω : Set (E d))
  (μ : LocalVectorMeasure Ω V), IsOpen Ω →
  (∀ (φ : E d → ℝ), Continuous φ → ∀ U : RCOpen Ω,
    tsupport (fun y : Ω => φ y.val) ⊆ U.val →
    byVector μ φ = ∫ᵛ y, φ y.val ∂[ContinuousLinearMap.lsmul ℝ ℝ; μ.val U]) ∧
  regularizes Ω (byVector μ) ∧ vague Ω (byVector μ) ∧
  ∀ t, 0 < t → ∀ x ∈ inside Ω t, ‖smooth (byVector μ) t x‖ ≤
    smooth (byMeasure μ.variation) t x

def commute : Prop := ∀ {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] (Ω : Set (E d))
  (T S : (E d → ℝ) → V) vs, IsOpen Ω →
  regularizes Ω T → weak Ω vs T S → ∀ t, 0 < t →
  Set.EqOn (diff vs (smooth T t)) (smooth S t) (inside Ω t)

def uniform : Prop := ∀ {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] (Ω : Set (E d))
  (u : E d → V), IsOpen Ω → ContinuousOn u Ω →
  ∀ K, IsCompact K → K ⊆ Ω →
    TendstoUniformlyOn (smooth (byFunction Ω u)) u (𝓝[>] 0) K

def localLp : Prop := ∀ {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] (Ω : Set (E d))
  (u : E d → V) (p : ℝ≥0∞), IsOpen Ω → 1 ≤ p → p < ⊤ →
  (∀ K, IsCompact K → K ⊆ Ω → MemLp u p (volume.restrict K)) →
  ∀ K, IsCompact K → K ⊆ Ω →
    Tendsto (fun t => eLpNorm (smooth (byFunction Ω u) t - u) p (volume.restrict K))
      (𝓝[>] 0) (𝓝 0)

def globalLp : Prop := ∀ {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]
  (u : E d → V) (p : ℝ≥0∞), 1 ≤ p → p < ⊤ → MemLp u p →
  (∀ t, 0 < t → MemLp (smooth (byFunction Set.univ u) t) p) ∧
  Tendsto (fun t => eLpNorm (smooth (byFunction Set.univ u) t - u) p volume)
    (𝓝[>] 0) (𝓝 0)

def lipschitz : Prop := ∀ {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]
  (u : E d → V) (L : ℝ≥0), LipschitzWith L u →
  ∀ t, 0 < t → LipschitzWith L (smooth (byFunction Set.univ u) t)

/-- Limits of the classical derivatives when the weak derivative is represented
by a measure (via its test integrals), or a function of the indicated class. -/
def derivativeLimits : Prop := ∀ {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] (Ω : Set (E d)) (T S : (E d → ℝ) → V) vs,
  IsOpen Ω → regularizes Ω T → weak Ω vs T S →
  let D := fun t => diff vs (smooth T t)
  (vague Ω S → ∀ φ : E d → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    Tendsto (fun t => byFunction Ω (D t) φ) (𝓝[>] 0) (𝓝 (S φ))) ∧
  (∀ u, S = byFunction Ω u →
    (ContinuousOn u Ω → ∀ K, IsCompact K → K ⊆ Ω →
      TendstoUniformlyOn D u (𝓝[>] 0) K) ∧
    (∀ p : ℝ≥0∞, 1 ≤ p → p < ⊤ →
      (∀ K, IsCompact K → K ⊆ Ω → MemLp u p (volume.restrict K)) →
      ∀ K, IsCompact K → K ⊆ Ω →
        Tendsto (fun t => eLpNorm (D t - u) p (volume.restrict K)) (𝓝[>] 0) (𝓝 0)) ∧
    (Ω = Set.univ → ∀ p : ℝ≥0∞, 1 ≤ p → p < ⊤ → MemLp u p →
      (∀ t, 0 < t → MemLp (D t) p) ∧
      Tendsto (fun t => eLpNorm (D t - u) p volume) (𝓝[>] 0) (𝓝 0)))

end Spec
end A056.Smoothing
