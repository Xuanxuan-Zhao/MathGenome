import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.TensorCalculus
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
open scoped Manifold ContDiff ENNReal Topology
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry Filter Set
namespace IndexGeometry.GEO12.Pullback

abbrev Auto (M : Manifold) := Diffeomorph M.model M.model M M ∞
variable {M : Manifold} {p q : ℕ}

abbrev Mixed (M : Manifold) (p q : ℕ) :=
  ∀ x : M, MultilinearMap ℝ (fun _ : Fin p => Tangent M x)
    (MultilinearMap ℝ (fun _ : Fin q => Cotangent M x) ℝ)

def push (f : Auto M) (x : M) :=
  f.mfderivToContinuousLinearEquiv (by simp) x

def dualPush (f : Auto M) (x : M) (a : Cotangent M x) : Cotangent M (f x) :=
  a.comp (push f x).symm.toLinearEquiv.toLinearMap

abbrev Tests (M : Manifold) (p q : ℕ) :=
  Σ x : M, (Fin p → Tangent M x) × (Fin q → Cotangent M x)

def move (f : Auto M) (z : Tests M p q) : Tests M p q :=
  ⟨f z.1, fun i => push f z.1 (z.2.1 i), fun j => dualPush f z.1 (z.2.2 j)⟩

def ev (S : Mixed M p q) (z : Tests M p q) := S z.1 z.2.1 z.2.2

def Family (I : Set ℝ) (φ : ℝ → Auto M) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) M.model ∞
    (fun z : ℝ × M => φ z.1 z.2) (I ×ˢ univ)

def Generates (I : Set ℝ) (X : ℝ → TangentField M) (φ : ℝ → Auto M) : Prop :=
  Family I φ ∧ ∀ t ∈ I, ∀ x : M, velocity (fun u => φ u x) I t = X t (φ t x)

/-- Test joint regularity by independently varying tensor time and transporting
the tangent and cotangent arguments along any smooth family. -/
def Regular (I : Set ℝ) (S : ℝ → Mixed M p q) : Prop :=
  ∀ ψ : ℝ → Auto M, Family I ψ → ∀ z : Tests M p q,
    DifferentiableOn ℝ (fun r : ℝ × ℝ => ev (S r.1) (move (ψ r.2) z)) (I ×ˢ I)

/-- Lie derivative via the motion starting at the identity at t. -/
def lie (I : Set ℝ) (φ : ℝ → Auto M) (t : ℝ) (S : Mixed M p q) (z : Tests M p q) :=
  derivWithin (fun u => ev S (move ((φ t).symm.trans (φ u)) z)) I t

def SmoothField (I : Set ℝ) (X : ℝ → TangentField M) :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod M.model)
    (M.model.prod 𝓘(ℝ, SmoothManifolds.ModelData.Euclidean M.dim)) ∞
    (fun z : ℝ × M => (⟨z.2, X z.1 z.2⟩ : TangentBundle M.model M)) (I ×ˢ univ)

/-- Smoothness up to the ends of the time strip in the local ambient
extension convention of SmoothManifolds.Foundations.Models. Extensions are
local at each space-time point and need only agree on the strip. -/
def SmoothFieldOnStrip (I : Set ℝ) (X : ℝ → TangentField M) : Prop :=
  ∀ z ∈ I ×ˢ (univ : Set M), ∃ Y : ℝ × M → TangentBundle M.model M,
    (∀ᶠ u in 𝓝 z, ContMDiffAt (𝓘(ℝ, ℝ).prod M.model)
      (M.model.prod 𝓘(ℝ, SmoothManifolds.ModelData.Euclidean M.dim)) ∞ Y u) ∧
    ∀ᶠ w in 𝓝[I ×ˢ univ] z, Y w = ⟨w.2, X w.1 w.2⟩

def CompleteMetric (g : RiemannianMetric M) : Prop :=
  ∀ c : ℕ → M, (∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
    distance g (c i) (c j) < ε) → ∃ x : M, Tendsto c atTop (𝓝 x)

def LinearGrowth (g : RiemannianMetric M) (I : Set ℝ) (X : ℝ → TangentField M) : Prop :=
  ∀ o : M, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ I, ∀ x : M, distance g o x ≠ ⊤ →
    Real.sqrt (g.g x (X t x) (X t x)) ≤ C * (1 + (distance g o x).toReal)

end IndexGeometry.GEO12.Pullback
open IndexGeometry.GEO12.Pullback
namespace Specs.IndexGeometry.GEO12.Pullback

def identity : Prop :=
  ∀ (M : Manifold) (p q : ℕ) (I : Set ℝ), UniqueDiffOn ℝ I →
  ∀ (X : ℝ → TangentField M) (φ : ℝ → Auto M), Generates I X φ →
  ∀ S : ℝ → Mixed M p q, Regular I S → ∀ t ∈ I, ∀ z : Tests M p q,
    HasDerivWithinAt (fun u => ev (S u) (move (φ u) z))
      (derivWithin (fun u => ev (S u) (move (φ t) z)) I t +
       lie I φ t (S t) (move (φ t) z)) I t

def existence : Prop :=
  ∀ (M : Manifold), M.model.boundary M = ∅ →
  ∀ a b : ℝ, a < b → ∀ X : ℝ → TangentField M, SmoothFieldOnStrip (Icc a b) X →
  (CompactSpace M ∨ ∃ g : RiemannianMetric M, CompleteMetric g ∧ LinearGrowth g (Icc a b) X) →
  ∀ s ∈ Icc a b, ∃ φ : ℝ → Auto M, Generates (Icc a b) X φ ∧
    (∀ x : M, φ s x = x) ∧ Family (Icc a b) (fun u => (φ u).symm)

end Specs.IndexGeometry.GEO12.Pullback
