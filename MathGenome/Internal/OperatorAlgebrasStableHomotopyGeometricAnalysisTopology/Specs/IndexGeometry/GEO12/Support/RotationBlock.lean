import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.BottKoszul
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EquivariantClosedSeamIndex
import Mathlib.Geometry.Manifold.Instances.Sphere

noncomputable section
namespace IndexGeometry.GEO12.RotationBlock
open Equivariant Equivariant.Relative Vertical
open scoped _root_.Manifold ContDiff
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

abbrev Pair := ℂ × ℂ
def even (v : Pair) : Fiber 2 :=
  EuclideanSpace.single ∅ v.1 + EuclideanSpace.single {0,1} v.2
def odd (v : Pair) : Fiber 2 :=
  EuclideanSpace.single {0} v.1 + EuclideanSpace.single {1} v.2
def rotate (g : Circle) (v : Pair) : Pair :=
  (((g : ℂ).re : ℂ) * v.1 - ((g : ℂ).im : ℂ) * v.2,
   ((g : ℂ).im : ℂ) * v.1 + ((g : ℂ).re : ℂ) * v.2)

variable {U : Manifold} [MulAction Circle U] [ContMDiffSMul (𝓡 1) U.model ∞ Circle U]
  {D T : Psi.Summand U} {a : SummandAction (G := Circle) (𝓡 1) D}
  {b : SummandAction (G := Circle) (𝓡 1) T}

def Frame (D : Psi.Summand U) (e : ∀ x, D.fiber x ≃ₗ[ℂ] Pair) : Prop :=
  (∀ u v, ContinuousOn (fun x => e x (D.project x ((D.B.coord u x).symm v))) (D.B.patch u)) ∧
  ∀ u v, ContinuousOn (fun x => D.B.coord u x ((e x).symm v).val) (D.B.patch u)

/-- Circle acts by all oriented plane rotations. Pull back the Euclidean covector
η along the plane coordinate and use its unit direction at radius r. -/
def Plane (p : Seam a b) : Prop :=
  ∃ (f : U ≃ₘ^∞⟮U.model,𝓘(ℝ,ℂ)⟯ ℂ)
    (E : ∀ x, D.fiber x ≃ₗ[ℂ] Pair) (F : ∀ x, T.fiber x ≃ₗ[ℂ] Pair),
    (∀ (g : Circle) x, f (g • x) = (g : ℂ) * f x) ∧
    Frame D E ∧ Frame T F ∧
    (∀ g x v, E x (a.act g x v) = E _ v) ∧
    (∀ g x v, F x (b.act g x v) = rotate g (F _ v)) ∧
    p.K = {x | f x = 0} ∧
    ∀ x r (η : ℂ),
      let ξ : Cotangent U x := ((metricDual ℂ η).toLinearMap).comp
        (mfderiv U.model 𝓘(ℝ,ℂ) f x).toLinearMap
      Edge p.K x r ξ → ∀ v, odd (F x (p.s r x ξ v)) =
        bott Complex.orthonormalBasisOneI (f x) ((r / ‖η‖) • η) (even (E x v))

/-- Expansion of Relative.Value in terms of the independent upstream Specs. -/
def CompactIndex (p : Seam a b) (k : Circle → ℂ → ℤ) : Prop :=
  ∃ s : Seam a b, Path p s ∧
    ∃ (M : Manifold) (_ : MulAction Circle M) (_ : ContMDiffSMul (𝓡 1) M.model ∞ Circle M),
      Closed M ∧ ∃ i : D01_02.Inclusion U M, (∀ (g : Circle) x, i.f (g • x) = g • i.f x) ∧
      ∃ (S R : Psi.Summand M) (c : SummandAction (G := Circle) (𝓡 1) S)
        (e : SummandAction (G := Circle) (𝓡 1) R) (q : Seam c e),
        Nonempty (Extension i s q) ∧ ClosedValue q k

def trivial : Circle → ℂ → ℤ := fun _ z => if z = 1 then 1 else 0

def result : Prop :=
  ∃ (U : Manifold) (_ : MulAction Circle U) (_ : ContMDiffSMul (𝓡 1) U.model ∞ Circle U)
    (D T : Psi.Summand U) (a : SummandAction (G := Circle) (𝓡 1) D)
    (b : SummandAction (G := Circle) (𝓡 1) T) (p : Seam a b),
    Plane p ∧ CompactIndex p trivial

end IndexGeometry.GEO12.RotationBlock
