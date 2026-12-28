import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C01_05
import Mathlib.LinearAlgebra.Dimension.Basic

open Filter Topology Set
open ExpandedFA.BanachAlgebra.ContourCalculus (Cycle)
namespace Specs.FourVolumeAnalysis.AN09

universe u

/-- Membership in U is constant on each component off the trace.
The projection is the calculus of the cutoff on the whole trace complement.
Cardinal rank includes the finite-dimensional case. -/
def clusterStability : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (T : X →L[ℂ] X) (Γ : Cycle) (U : Set ℂ),
    Γ.trace ⊆ resolventSet ℂ T → U ⊆ Γ.traceᶜ →
    (∀ z : ℂ, ∀ w ∈ connectedComponentIn Γ.traceᶜ z, w ∈ U ↔ z ∈ U) →
    let P := fun S : X →L[ℂ] X => holomorphicValue S Γ.traceᶜ (U.indicator (fun _ => 1))
    Tendsto (fun V => P (T + V)) (𝓝 0) (𝓝 (P T)) ∧
    ∀ᶠ V in 𝓝 (0 : X →L[ℂ] X), Γ.trace ⊆ resolventSet ℂ (T + V) ∧
      Module.rank ℂ (P (T + V)).range = Module.rank ℂ (P T).range

end Specs.FourVolumeAnalysis.AN09
