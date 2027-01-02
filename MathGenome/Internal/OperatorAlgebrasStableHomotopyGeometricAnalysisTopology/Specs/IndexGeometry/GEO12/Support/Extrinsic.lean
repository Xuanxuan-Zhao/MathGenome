import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MapEnergy
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

noncomputable section
open scoped Manifold ContDiff
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.MapEnergy
namespace IndexGeometry.GEO12.Extrinsic
abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {M : Manifold} {n : ℕ}

def hessian (g : RiemannianMetric M) (f : M → Ambient n)
    (x : M) (v w : Tangent M x) : Ambient n :=
  mvfderiv M.model (fun y => mvfderiv M.model f y (extend x w y)) x v -
    mvfderiv M.model f x (leviCivita g (extend x w) x v)

def contract (g : RiemannianMetric M) (x : M)
    (B : Tangent M x → Tangent M x → Ambient n) : Ambient n :=
  ∑ i, ∑ j, (gram g x (basis x))⁻¹ i j • B (basis x i) (basis x j)

def vectorLaplacian (g : RiemannianMetric M) (f : M → Ambient n) (x : M) :=
  contract g x (hessian g f x)
end IndexGeometry.GEO12.Extrinsic

open IndexGeometry.GEO12.Extrinsic
namespace Specs.IndexGeometry.GEO12.Extrinsic

def comparison : Prop :=
  ∀ (N : Manifold) [CompactSpace N] (h : RiemannianMetric N) (n : ℕ) (e : N → Ambient n),
    ContMDiff N.model 𝓘(ℝ, Ambient n) ∞ e →
    (∀ x, Function.Injective (mfderiv N.model 𝓘(ℝ, Ambient n) e x)) →
    ∃ C : ℝ, 0 < C ∧ ∀ (x : N) (v : Tangent N x),
      ‖mvfderiv N.model e x v‖ ≤ C * Real.sqrt (h.g x v v) ∧
      Real.sqrt (h.g x v v) ≤ C * ‖mvfderiv N.model e x v‖

def composition : Prop :=
  ∀ (M N : Manifold) (g : RiemannianMetric M) (h : RiemannianMetric N)
    (n : ℕ) (e : N → Ambient n) (u : M → N),
    ContMDiff N.model 𝓘(ℝ, Ambient n) ∞ e → Smooth M N u → ∀ x : M,
    vectorLaplacian g (e ∘ u) x =
      mvfderiv N.model e (u x) (tension g h u x) +
      contract g x (fun v w => hessian h e (u x) (differential u x v) (differential u x w))

end Specs.IndexGeometry.GEO12.Extrinsic
