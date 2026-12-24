import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Planar
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Field
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Julia

open Set Function MeasureTheory
open scoped ENNReal

noncomputable section

namespace YeChenII.ClTransportWanderSpec

open DiskSpec RatdefsSpec DynSpec CoefficientSpec FieldSpec
open D12Complex.Mobius (Coefficients Regular mobiusMap)

/-- The disjoint, simply connected tail with conformal transitions. -/
structure WanderingTail {d : ℕ} (f : Rat d) (U : ℕ → Set S) : Prop where
  component : ∀ n, ∃ x ∈ fatouSet f, U n = fatouComponent f x
  simplyConnected : ∀ n, IsSimplyConnected (U n)
  disjoint : Pairwise (Disjoint on U)
  transition : ∀ n, ∃ b : S → S, SphereHolomorphicOn (U (n + 1)) b ∧
    MapsTo f.val (U n) (U (n + 1)) ∧ MapsTo b (U (n + 1)) (U n) ∧
    LeftInvOn b f.val (U n) ∧ RightInvOn b f.val (U (n + 1))

def DiskChart (U : Set S) (g : ℂ → S) (h : S → ℂ) : Prop :=
  PlaneSphereHolomorphicOn unitDisk g ∧ SpherePlaneHolomorphicOn U h ∧
    MapsTo g unitDisk U ∧ MapsTo h U unitDisk ∧
    LeftInvOn h g unitDisk ∧ RightInvOn h g U

abbrev BoundedDiskCoefficients := Lp ℂ ∞ (planeArea.restrict unitDisk)

/-- Points that eventually enter a component of the tail, including time zero. -/
def entrySet {d : ℕ} (f : Rat d) (U : ℕ → Set S) : Set S :=
  {x | ∃ k n : ℕ, ratIterate f k x ∈ U n}

def wandering_disk_chart_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (U : ℕ → Set S), WanderingTail f U →
    ∃ (p : S) (M : Coefficients), p ∈ U 1 ∧ Regular M ∧ mobiusMap M p = sphereInfty ∧
      Bornology.IsBounded (PlanarSpec.chartDomain M (U 0)) ∧ ∃ g h, DiskChart (U 0) g h

def wandering_transport_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (U : ℕ → Set S), WanderingTail f U →
    ∀ (g : ℂ → S) (h : S → ℂ), DiskChart (U 0) g h →
    ∃ T : BoundedDiskCoefficients →ₗ[ℂ] BoundedSphereCoefficients,
      ∀ ω, sphereCoefficientInvariant f.val (T ω).val ∧
        (∀ᵐ x ∂sphericalArea.restrict (entrySet f U)ᶜ, T ω x = 0) ∧
        (∀ᵐ x ∂sphericalArea.restrict (juliaSet f), T ω x = 0) ∧
        (planeSphereBeltramiPull g (T ω) =ᵐ[planeArea.restrict unitDisk] ω) ∧
        ‖T ω‖ ≤ ‖ω‖

end YeChenII.ClTransportWanderSpec
