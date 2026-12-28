import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset

open Filter Topology Asymptotics
open scoped RealInnerProductSpace

noncomputable section
namespace FourVolumeAnalysis.AN17

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def familyMax (f : ι → E → ℝ) (x : E) : ℝ := ⨆ i, f i x

def activeSlope (f : ι → E → ℝ) (x h : E) : ℝ :=
  ⨆ i : {i // f i x = familyMax f x}, ⟪gradient (f i.val) x, h⟫

namespace Specs
universe u v

def maxLocallyLipschitz : Prop :=
  ∀ {E : Type u} {ι : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Finite ι] [Nonempty ι] {U : Set E} {f : ι → E → ℝ}, IsOpen U → (∀ i, ContDiffOn ℝ 1 (f i) U) →
    LocallyLipschitzOn U (familyMax f)

def eventuallyActive : Prop :=
  ∀ {E : Type u} {ι : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Finite ι] [Nonempty ι] {U : Set E} {f : ι → E → ℝ} {x : E}, IsOpen U → (∀ i, ContDiffOn ℝ 1 (f i) U) →
    x ∈ U → ∀ᶠ y in 𝓝 x, ∀ i, f i y = familyMax f y → f i x = familyMax f x

def maxCurveLimit : Prop :=
  ∀ {E : Type u} {ι : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [Finite ι] [Nonempty ι] {U : Set E} {f : ι → E → ℝ} {x : E}, IsOpen U → (∀ i, ContDiffOn ℝ 1 (f i) U) →
    x ∈ U → ∀ (h : E) (c : ℝ → E),
    (fun t => c t - (x + t • h)) =o[𝓝[>] (0 : ℝ)] (fun t => t) →
    Tendsto (fun t => (familyMax f (c t) - familyMax f x) / t)
      (𝓝[>] 0) (𝓝 (activeSlope f x h))

def maxJointLimsup : Prop :=
  ∀ {E : Type u} {ι : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [Finite ι] [Nonempty ι] {U : Set E} {f : ι → E → ℝ} {x : E}, IsOpen U → (∀ i, ContDiffOn ℝ 1 (f i) U) →
    x ∈ U → ∀ h : E,
    limsup (fun p : E × ℝ => (familyMax f (p.1 + p.2 • h) - familyMax f p.1) / p.2)
      (𝓝 x ×ˢ 𝓝[>] 0) ≤ activeSlope f x h

end Specs
end FourVolumeAnalysis.AN17
