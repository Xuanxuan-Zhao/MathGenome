import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch07.SingularityCoefficients
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch07.SingularityGrowth
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch07.ScalarSphereBridge

open D12Complex Set
open scoped Topology

namespace Specs.FourVolumeAnalysis.AN04.C02_01

/-- Includes absolute uniform convergence for every derivative order, including zero. -/
def expansion_type : Prop := Specs.D12Complex.Ch07.Laurent.laurent_expansion_type

def classification_type : Prop :=
  Specs.D12Complex.Ch07.SingularityCoefficients.removable_iff_type ∧
  Specs.D12Complex.Ch07.SingularityCoefficients.poleOfOrder_iff_type ∧
  Specs.D12Complex.Ch07.SingularityCoefficients.essential_iff_type ∧
  Specs.D12Complex.Ch07.SingularityCoefficients.singularity_trichotomy_type

def bounded_removable_type : Prop :=
  Specs.D12Complex.Ch07.SingularityGrowth.bounded_removable_type

def essential_dense_type : Prop :=
  ∀ (f : ℂ → ℂ) (a : ℂ), EssentialSingularityAt f a →
    ∀ U ∈ 𝓝[≠] a, Dense (f '' U)

def sphere_correspondence_type : Prop :=
  ∀ (Ω : Set ℂ) (F : ℂ → RiemannSphere), IsOpen Ω →
    (ScalarMeromorphicOn Ω F ↔ PlaneSphereHolomorphicOn Ω F ∧
      ∀ a ∈ Ω, ¬ EqOn F (fun _ => sphereInfty) (connectedComponentIn Ω a))

def poles_and_orders_type : Prop :=
  ∀ (Ω : Set ℂ) (F : ℂ → RiemannSphere), ScalarMeromorphicOn Ω F →
    IsClosed {z : Ω | F z = sphereInfty} ∧ IsDiscrete (scalarPoleSet Ω F) ∧
    ∀ a ∈ Ω,
      ((∃ k : ℤ, meromorphicOrderAt (scalarFinitePart F) a = (k : WithTop ℤ)) ↔
        ¬ scalarZeroGerm F a) ∧
      (F a = sphereInfty → ∃ m : ℕ, 1 ≤ m ∧ PoleOfOrderAt (scalarFinitePart F) a m ∧
        meromorphicOrderAt (scalarFinitePart F) a = (↑(-(m : ℤ)) : WithTop ℤ) ∧
        meromorphicOrderAt (scalarFinitePart F) a < 0 ∧
        HolomorphicGermAt (fun z => infinityCoordinate (F z)) a ∧
        infinityCoordinate (F a) = 0)

end Specs.FourVolumeAnalysis.AN04.C02_01
