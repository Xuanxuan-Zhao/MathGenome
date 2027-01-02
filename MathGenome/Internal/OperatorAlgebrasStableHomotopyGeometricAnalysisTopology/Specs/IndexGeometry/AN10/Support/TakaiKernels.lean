import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D02.Kernels
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.RegularPair
import Mathlib.Topology.ContinuousMap.ZeroAtInfty

noncomputable section
namespace IndexGeometry.AN10.TakaiKernels
open MeasureTheory Haar.Spec Covariance.Spec
open scoped ZeroAtInfty
universe u v w
local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X

def Spec.takaiKernels : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [CommGroup G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : Measure G), LeftHaar μ →
    ∀ {A : Type v} [NonUnitalCStarAlgebra A] (α : System A G)
      {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : Star.Spec.Representation A H), Function.Injective π →
      Star.Spec.Nondegenerate A H π →
    ∃ (p : CovariantPair α (Lp H 2 μ))
      (L : Cc G → Lp H 2 μ →L[ℂ] Lp H 2 μ)
      (M : C₀(G, ℂ) → Lp H 2 μ →L[ℂ] Lp H 2 μ),
      (∀ a ξ, ⇑(p.val.1 a ξ) =ᵐ[μ] fun s => π (α.val s⁻¹ a) (ξ s)) ∧
      (∀ t ξ, ⇑(p.val.2.val t ξ) =ᵐ[μ] fun s => ξ (t⁻¹ * s)) ∧
      (∀ f ξ, L f ξ = ∫ t, f t • p.val.2.val t ξ ∂μ) ∧
      (∀ h ξ, ⇑(M h ξ) =ᵐ[μ] fun s => h s • ξ s) ∧
      (∀ a f (h : C₀(G, ℂ)), HasCompactSupport (⇑h : G → ℂ) → ∀ ξ,
        ⇑((p.val.1 a * L f * M h) ξ) =ᵐ[μ] fun x =>
          ∫ y, π ((f (x*y⁻¹) * h y) • α.val x⁻¹ a) (ξ y) ∂μ) ∧
      closure (Submodule.span ℂ {T | ∃ a f h, T = p.val.1 a * L f * M h} :
        Set (Lp H 2 μ →L[ℂ] Lp H 2 μ)) = D02.Kernels.spatial μ π
end IndexGeometry.AN10.TakaiKernels
