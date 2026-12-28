import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Minimax
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Algebra.Module.Complement

noncomputable section
namespace FourVolumeAnalysis.AN17.Splitting
open Metric Set
universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (Y Z : Submodule ℝ X)

def PY (h : Y.IsTopCompl Z) : X →L[ℝ] Y := Y.projectionOntoL Z h
def PZ (h : Y.IsTopCompl Z) : X →L[ℝ] Z := Z.projectionOntoL Y h.symm
def D (R : ℝ) : Set Y := closedBall 0 R
def S (r : ℝ) : Set Z := sphere 0 r

def axisMap (e : X) : (Y × ℝ) →ₗ[ℝ] X :=
  Y.subtype.comp (LinearMap.fst ℝ Y ℝ) + (LinearMap.snd ℝ Y ℝ).smulRight e

/-- The subspace Y + ℝ e with the topology inherited from X. -/
abbrev plane (e : X) := LinearMap.range (axisMap Y e)
def coord (e : X) : (Y × ℝ) →ₗ[ℝ] plane Y e := (axisMap Y e).rangeRestrict
def Q (e : X) (R : ℝ) : Set (plane Y e) :=
  coord Y e '' (D Y R ×ˢ Icc 0 R)

def boundary (K : Set Y) : Set K := Subtype.val ⁻¹' frontier K
def inclusion (K : Set Y) : C(↥(boundary Y K), X) :=
  ⟨fun b => b.val.val.val, continuous_subtype_val.comp
    (continuous_subtype_val.comp continuous_subtype_val)⟩
abbrev admissible (K : Set Y) := FixedBoundary (boundary Y K) (inclusion Y K)

namespace Expected
def projYType := ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (Y Z : Submodule ℝ X), Y.IsTopCompl Z → X →L[ℝ] Y
def projZType := ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (Y Z : Submodule ℝ X), Y.IsTopCompl Z → X →L[ℝ] Z
def radialType := ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (Y : Submodule ℝ X), ℝ → Set Y
def cylinderType := ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (Y : Submodule ℝ X) (e : X), ℝ → Set (plane Y e)
def inclusionType := ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (Y : Submodule ℝ X) (K : Set Y), C(↥(boundary Y K), X)
def classType := ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (Y : Submodule ℝ X), Set Y → Type u

def geometry : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y Z : Submodule ℝ X) [FiniteDimensional ℝ Y], Y.IsTopCompl Z →
    ∀ (e : Z), ‖e‖ = 1 → ∀ (R : ℝ), 0 < R →
    IsHomeomorph (coord Y (e : X)) ∧
    interior (Q Y e R) = coord Y e '' (ball 0 R ×ˢ Ioo 0 R) ∧
    frontier (Q Y e R) = coord Y e '' ((D Y R ×ˢ Icc 0 R) \ (ball 0 R ×ˢ Ioo 0 R))
end Expected
end FourVolumeAnalysis.AN17.Splitting
