import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.ACCurves
import Mathlib.Analysis.Normed.Group.Pointwise
import Mathlib.Topology.ContinuousMap.Compact

/-! Differential inclusions (EQ02, D03). The definitions work in any real
normed space, in particular with the Euclidean norm in every finite dimension.
Value hypotheses are separate so that nonconvex examples use the same paths. -/

open Set MeasureTheory
open scoped Topology Pointwise

noncomputable section
namespace FourVolumes.EQ02
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

def CompactValuesOn (K : Set E) (F : E → Set E) : Prop :=
  ∀ x ∈ K, (F x).Nonempty ∧ IsCompact (F x)

def ConvexValuesOn (K : Set E) (F : E → Set E) : Prop :=
  ∀ x ∈ K, Convex ℝ (F x)

def InclusionUSCOn (K : Set E) (F : E → Set E) : Prop :=
  ∀ x ∈ K, ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝[K] x,
    F y ⊆ F x + ε • Metric.closedBall (0 : E) 1

/-- Allow singleton intervals for zero-duration restrictions. -/
def InclusionPath (K : Set E) (F : E → Set E) (I : Set ℝ) (x : ℝ → E) : Prop :=
  OrdConnected I ∧ I.Nonempty ∧ MapsTo x I K ∧ LocallyACOn I x ∧
    ∀ᵐ t ∂volume.restrict I, ∃ v ∈ F (x t), HasDerivAt x v t

/-- Uniform metric on the actual segment. Representatives outside it are forgotten. -/
def InclusionPathsFrom (K : Set E) (F : E → Set E) (T : ℝ) (ξ : E) :
    Set C(Icc (0 : ℝ) T, E) :=
  {p | ∃ x : ℝ → E, InclusionPath K F (Icc 0 T) x ∧ BasedAt (Icc 0 T) x 0 ξ ∧
    ∀ t : Icc (0 : ℝ) T, p t = x t}

def InclusionReachable (K : Set E) (F : E → Set E) (T : ℝ) (hT : 0 ≤ T) (ξ : E) :
    Set E :=
  (fun p : C(Icc (0 : ℝ) T, E) => p ⟨T, hT, le_rfl⟩) '' InclusionPathsFrom K F T ξ

def InclusionPathsUSCOn (K : Set E) (F : E → Set E) (T : ℝ) : Prop :=
  ∀ ξ ∈ K, ∀ ε : ℝ, 0 < ε → ∀ᶠ η in 𝓝[K] ξ,
    ∀ p ∈ InclusionPathsFrom K F T η, ∃ q ∈ InclusionPathsFrom K F T ξ, dist p q ≤ ε

namespace InclusionTypes

def CompactValuesOn := ∀ {E : Type u} [NormedAddCommGroup E], Set E → (E → Set E) → Prop
def ConvexValuesOn := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E],
  Set E → (E → Set E) → Prop
def InclusionUSCOn := ConvexValuesOn.{u}
def InclusionPath := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E],
  Set E → (E → Set E) → Set ℝ → (ℝ → E) → Prop
def InclusionPathsFrom := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E],
  Set E → (E → Set E) → (T : ℝ) → E → Set C(Icc (0 : ℝ) T, E)
def InclusionReachable := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E],
  Set E → (E → Set E) → (T : ℝ) → 0 ≤ T → E → Set E
def InclusionPathsUSCOn := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E],
  Set E → (E → Set E) → ℝ → Prop

end InclusionTypes
end FourVolumes.EQ02
