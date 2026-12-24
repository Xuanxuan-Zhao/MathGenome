import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.Angular
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.BaseTransport

open Set Filter MeasureTheory

namespace YeChenII.HiAngleTransportSpec

open DiskSpec CoefficientSpec AngularSpec GermSpec CompactConvergenceSpec LimitSpec

/-- The angular phase has no continuous representative across its center.
The value assigned at the center is immaterial. -/
def angularPhase_noContinuousRepresentative_type : Prop :=
  ∀ {w : ℂ} {r : ℝ} {τ : ℂ → ℂ},
    0 < r → ContinuousOn τ (disk w r) → (∀ z ∈ disk w r, ‖τ z‖ = 1) →
    ¬ ∃ h : ℂ → ℂ, ContinuousOn h (disk w r) ∧
      h =ᵐ[planeArea.restrict (disk w r \ {w})]
        (fun z => (z - w) / (‖z - w‖ : ℂ) * τ z)

/-- Every angular singularity has a neighborhood containing no other
angular singularity of the same chart field. -/
def angularSingularities_isolated_type : Prop :=
  ∀ {ι : Type*} {l : Filter ι} [l.NeBot] {domains : ι → Set ℂ}
    {v : ι → ℂ → ℂ} {w : ℂ},
    AngularSingularity l domains v w →
    ∃ r > 0, ∀ z ∈ disk w r, AngularSingularity l domains v z → z = w

def angularSingularities_countable_type : Prop :=
  ∀ {ι : Type*} {l : Filter ι} [l.NeBot] {domains : ι → Set ℂ}
    {v : ι → ℂ → ℂ}, ({w | AngularSingularity l domains v w} : Set ℂ).Countable

/-- A chart change or chart representation of an iterate transports the
singularity in both directions on a regular patch. The plane coefficient
classes can be extended by zero outside the chart domains. The pullback
identity only concerns the overlap where the maps and both fields are defined. -/
def angularSingularity_transport_type : Prop :=
  ∀ {ι : Type*} {l : Filter ι} [l.NeBot] {D W : Set ℂ}
    {domains src tgt : ι → Set ℂ} {G : ι → ℂ → ℂ} {g : ℂ → ℂ}
    (u v : ι → PlaneCoefficient univ) {w : ℂ},
    HolomorphicConvergence (M := .plane) (N := .plane) l domains G D g →
    w ∈ D → IsOpen W → g w ∈ W →
    EventuallyContainsCompacts l src D → EventuallyContainsCompacts l tgt W →
    degree (M := .plane) (N := .plane) g w = 1 →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l,
      (∀ᵐ z ∂planeArea, ‖u i z‖ ≤ C) ∧ (∀ᵐ z ∂planeArea, ‖v i z‖ ≤ C)) →
    (∀ᶠ i in l, (u i : ℂ → ℂ) =ᵐ[planeArea.restrict
      (src i ∩ (domains i ∩ G i ⁻¹' tgt i))] planeBeltramiPull (G i) (v i)) →
    (AngularSingularity l src (fun i z => u i z) w ↔
      AngularSingularity l tgt (fun i z => v i z) (g w))

end YeChenII.HiAngleTransportSpec
