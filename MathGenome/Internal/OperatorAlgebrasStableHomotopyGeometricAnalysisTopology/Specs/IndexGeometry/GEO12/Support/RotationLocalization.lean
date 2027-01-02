import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RotationPlane
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RotationSphere

noncomputable section
namespace IndexGeometry.GEO12.RotationLocalization
open Equivariant Equivariant.Relative RotationSphere Complex
open scoped _root_.Manifold ContDiff ComplexConjugate
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

def mass (i : Bool) (z : ℂ) : ℂ :=
  if i then 1 / (↑(max 1 ‖z‖) : ℂ) else z / (↑(max 1 ‖z‖) : ℂ)

def Spec.result : Prop :=
  ∀ (P : RotationSphere.Model) {U : Manifold} [MulAction Circle U] [ContMDiffSMul (𝓡 1) U.model ∞ Circle U]
    {D T : Psi.Summand U} {a : SummandAction (G := Circle) (𝓡 1) D}
    {b : SummandAction (G := Circle) (𝓡 1) T} (p : Seam a b), RotationBlock.Plane p →
    ∃ (i : D01_02.Inclusion U P.M) (q r : Seam P.a P.b),
      (∀ (g : Circle) x, i.f (g • x) = g • i.f x) ∧
      Set.range i.f = (P.c false).source ∧
      (∃ e : Extension i p q, e.W = {x | ‖(P.c false).toFun (i.f x)‖ < 1}) ∧
      (∀ j x, x ∈ (P.c j).source → ∀ t ξ v,
        let m := mass j ((P.c j).toFun x)
        let η := phase ((P.c j).coeff x ξ)
        let u := (P.E j).e x v
        (P.F j).e x (q.s t x ξ v) =
          (I * (t * η) * u.1 + m * u.2, conj m * u.1 + I * conj (t * η) * u.2)) ∧
      Path q r ∧ ∀ x ξ, ξ ≠ 0 → r.s 1 x ξ = P.symbol x ξ

end IndexGeometry.GEO12.RotationLocalization
