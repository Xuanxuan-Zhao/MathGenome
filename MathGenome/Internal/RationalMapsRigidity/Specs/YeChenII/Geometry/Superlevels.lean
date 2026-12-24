import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.EnergyDefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.RegularJordan

noncomputable section

open Set Filter
open scoped Topology ContDiff ENNReal
open D12Complex (SphereCoordinate sphereCoordinate)
open YeChenII.DiskSpec (S)
open YeChenII.GreenSpec
open YeChenII.EnergySpec
open P202Specs.PlanarRegionTopology (ParameterCircle)

namespace YeChenII.SuperlevelsSpec

abbrev greenCriticalHeights_type := Set S → S → Set ℝ

/-- Values of the Green function at critical points in the punctured pole component. -/
def greenCriticalHeights : greenCriticalHeights_type := fun U x =>
  {t | ∃ y ∈ connectedComponentIn U x \ {x}, sphereGreen U x y = t ∧
    ∃ c : SphereCoordinate, y ∈ (sphereCoordinate c).source ∧
      fderiv ℝ (sphereGreen U x ∘ (sphereCoordinate c).symm) (sphereCoordinate c y) = 0}

def greenSuperlevel_domain_type : Prop :=
  ∀ (U : Set S) (x : S) (t : ℝ), HasBoundaryVanishingGreen U x → 0 < t →
    x ∈ greenSuperlevel U x t ∧ IsOpen (greenSuperlevel U x t) ∧
      IsConnected (greenSuperlevel U x t) ∧
      IsCompact (closure (greenSuperlevel U x t)) ∧
      closure (greenSuperlevel U x t) ⊆ connectedComponentIn U x

def greenSuperlevel_kernel_type : Prop := by
  classical
  exact
    ∀ (U : Set S) (x : S) (t : ℝ), HasBoundaryVanishingGreen U x → 0 < t →
      HasBoundaryVanishingGreen (greenSuperlevel U x t) x ∧
        sphereGreen (greenSuperlevel U x t) x = greenAboveHeight U x t ∧
        sphereGreenExtended (greenSuperlevel U x t) x =
          fun y => if y = x then ⊤ else ENNReal.ofReal (greenAboveHeight U x t y)

def greenCriticalHeights_countable_type : Prop :=
  ∀ (U : Set S) (x : S), HasBoundaryVanishingGreen U x →
    (greenCriticalHeights U x).Countable

def greenRegularHeights_approach_type : Prop :=
  ∀ (U : Set S) (x : S) (M : ℝ), HasBoundaryVanishingGreen U x → 0 ≤ M →
    ∃ t : ℕ → ℝ, StrictAnti t ∧ Tendsto t atTop (𝓝 M) ∧
      ∀ n, M < t n ∧ t n ∉ greenCriticalHeights U x

/-- A smooth embedded circle in the sphere, tested in the canonical charts
on the real lift of its circle parameter. -/
def SmoothRegularSphereLoop (γ : C(ParameterCircle, S)) : Prop :=
  Function.Injective γ ∧
    ∀ (c : SphereCoordinate) (s : ℝ),
      γ (s : ParameterCircle) ∈ (sphereCoordinate c).source →
      let g : ℝ → ℂ := fun r => sphereCoordinate c (γ (r : ParameterCircle))
      ContDiffAt ℝ ∞ g s ∧ deriv g s ≠ 0

def greenRegularSuperlevel_frontier_type : Prop :=
  ∀ (U : Set S) (x : S) (t : ℝ), HasBoundaryVanishingGreen U x → 0 < t →
    t ∉ greenCriticalHeights U x →
    frontier (greenSuperlevel U x t) =
      {y ∈ connectedComponentIn U x \ {x} | sphereGreen U x y = t} ∧
    ∃ (n : ℕ) (γ : Fin n → C(ParameterCircle, S)),
      (∀ i, SmoothRegularSphereLoop (γ i)) ∧
      Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j))) ∧
      frontier (greenSuperlevel U x t) = ⋃ i, range (γ i)

end YeChenII.SuperlevelsSpec
