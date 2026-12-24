import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Base
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Covering.Basic

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace Specs.YeChenExp.Geometry

open Base (Sphere finiteChart infinityChart unitDisk)

abbrev planeCharts_type := Set (PartialEquiv ℂ ℂ)
def planeCharts : planeCharts_type := {PartialEquiv.refl ℂ}

abbrev sphereCharts_type := Set (PartialEquiv Sphere ℂ)
def sphereCharts : sphereCharts_type := {finiteChart, infinityChart}

/-- Holomorphy is tested on open coordinate neighborhoods in the two given atlases. -/
abbrev HolomorphicInChartsOn_type :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y],
    Set (PartialEquiv X ℂ) → Set (PartialEquiv Y ℂ) → Set X → (X → Y) → Prop

def HolomorphicInChartsOn : HolomorphicInChartsOn_type :=
  fun {X Y} [TopologicalSpace X] [TopologicalSpace Y] sourceCharts targetCharts U f =>
    IsOpen U ∧ ContinuousOn f U ∧
    ∀ x ∈ U, ∃ c ∈ sourceCharts, ∃ d ∈ targetCharts,
      x ∈ c.source ∧ f x ∈ d.source ∧
      ∃ W : Set ℂ, c x ∈ W ∧
        MapsTo c.symm W (U ∩ c.source) ∧ W ⊆ c.target ∧
        MapsTo (f ∘ c.symm) W d.source ∧
        D12Complex.HolomorphicOn W (d ∘ f ∘ c.symm)

/-- A surjective topological covering of the subtypes of open sets, with a
holomorphic projection and a holomorphic inverse on a sheet through each point. -/
abbrev IsHolomorphicCover_type :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y],
    Set (PartialEquiv X ℂ) → Set (PartialEquiv Y ℂ) → Set X → Set Y → (X → Y) → Prop

def IsHolomorphicCover : IsHolomorphicCover_type :=
  fun {X Y} [TopologicalSpace X] [TopologicalSpace Y] sourceCharts targetCharts U V f =>
    IsOpen V ∧ HolomorphicInChartsOn sourceCharts targetCharts U f ∧
    (∃ h : MapsTo f U V,
      Function.Surjective (h.restrict f U V) ∧ IsCoveringMap (h.restrict f U V)) ∧
    ∀ x ∈ U, ∃ W : Set X, ∃ Z : Set Y, ∃ g : Y → X,
      x ∈ W ∧ IsOpen W ∧ W ⊆ U ∧ Z ⊆ V ∧
      MapsTo f W Z ∧ MapsTo g Z W ∧ LeftInvOn g f W ∧ RightInvOn g f Z ∧
      HolomorphicInChartsOn targetCharts sourceCharts Z g

abbrev PlaneHolomorphicCover_type := Set ℂ → Set ℂ → (ℂ → ℂ) → Prop
def PlaneHolomorphicCover : PlaneHolomorphicCover_type :=
  IsHolomorphicCover planeCharts planeCharts

abbrev SphereHolomorphicCover_type := Set Sphere → Set Sphere → (Sphere → Sphere) → Prop
def SphereHolomorphicCover : SphereHolomorphicCover_type :=
  IsHolomorphicCover sphereCharts sphereCharts

abbrev PointedDiskCover_type :=
  ∀ {Y : Type} [TopologicalSpace Y],
    Set (PartialEquiv Y ℂ) → Set Y → Y → (ℂ → Y) → Prop

/-- The disk is the covering space, with zero over the specified mark. -/
def PointedDiskCover : PointedDiskCover_type :=
  fun {Y} [TopologicalSpace Y] charts V x p => IsHolomorphicCover planeCharts charts unitDisk V p ∧ p 0 = x

abbrev IsRiemannComponent_type := Set ℂ → ℂ → Prop
def IsRiemannComponent : IsRiemannComponent_type :=
  fun U x => IsOpen U ∧ x ∈ U ∧
    IsSimplyConnected (connectedComponentIn U x) ∧ connectedComponentIn U x ≠ univ

abbrev IsNormalizedRiemannPair_type :=
  Set ℂ → ℂ → (ℂ → ℂ) → (ℂ → ℂ) → Prop

/-- The forward map is normalized at zero, and the inverse is defined on the component. -/
def IsNormalizedRiemannPair : IsNormalizedRiemannPair_type :=
  fun U x ψ φ => IsRiemannComponent U x ∧
    D12Complex.BiholomorphicPair unitDisk (connectedComponentIn U x) ψ φ ∧ ψ 0 = x ∧
    ∃ r : ℝ, 0 < r ∧ deriv ψ 0 = (r : ℂ)

abbrev normalizedRiemannPair_type := Set ℂ → ℂ → (ℂ → ℂ) × (ℂ → ℂ)
/-- The forward disk map and its inverse, both represented by total functions.
The zero pair is used when there is no normalized biholomorphic pair. -/
def normalizedRiemannPair : normalizedRiemannPair_type :=
  fun U x => by
    classical
    exact if h : ∃ p : (ℂ → ℂ) × (ℂ → ℂ), IsNormalizedRiemannPair U x p.1 p.2
      then Classical.choose h else (0, 0)

abbrev conformalRadius_type := Set ℂ → ℂ → ℝ
def conformalRadius : conformalRadius_type :=
  fun U x => ‖deriv (normalizedRiemannPair U x).1 0‖

abbrev IsHyperbolicComponent_type := Set ℂ → ℂ → Prop
def IsHyperbolicComponent : IsHyperbolicComponent_type :=
  fun U x => IsOpen U ∧ ∃ p, PointedDiskCover planeCharts (connectedComponentIn U x) x p

abbrev pointedDiskCover_type := Set ℂ → ℂ → ℂ → ℂ
/-- A choice of pointed cover on a hyperbolic component, with a total representative. -/
def pointedDiskCover : pointedDiskCover_type :=
  fun U x => by
    classical
    exact if h : ∃ p, IsOpen U ∧ PointedDiskCover planeCharts (connectedComponentIn U x) x p
      then Classical.choose h else 0

abbrev coveringRadius_type := Set ℂ → ℂ → ℝ
def coveringRadius : coveringRadius_type :=
  fun U x => ‖deriv (pointedDiskCover U x) 0‖

abbrev hyperbolicDensity_type := Set ℂ → ℂ → ℝ
def hyperbolicDensity : hyperbolicDensity_type :=
  fun U x => 2 / coveringRadius U x

abbrev hyperbolicAreaDensity_type := Set ℂ → ℂ → ℝ≥0∞
def hyperbolicAreaDensity : hyperbolicAreaDensity_type :=
  fun U x => ENNReal.ofReal (hyperbolicDensity U x ^ 2)

abbrev PiecewiseC1_type := ∀ {x y : ℂ}, Path x y → Prop
/-- The path is continuously differentiable on each member of a finite partition. -/
def PiecewiseC1 : PiecewiseC1_type :=
  fun {_ _} γ =>
    ∃ n : ℕ, ∃ t : Fin (n + 1) → ℝ,
      StrictMono t ∧ t 0 = 0 ∧ t (Fin.last n) = 1 ∧
      ∀ i : Fin n, ContDiffOn ℝ 1 γ.extend (Icc (t i.castSucc) (t i.succ))

abbrev hyperbolicLength_type := Set ℂ → ∀ {x y : ℂ}, Path x y → ℝ≥0∞
/-- Integrating the speed against the curvature −1 density. Values of the
derivative at partition points do not affect this integral. -/
def hyperbolicLength : hyperbolicLength_type :=
  fun U {_ _} γ =>
    ∫⁻ t in Icc (0 : ℝ) 1,
      ENNReal.ofReal (hyperbolicDensity U (γ.extend t) * ‖deriv γ.extend t‖)

abbrev hyperbolicDistance_type := Set ℂ → ℂ → ℂ → ℝ≥0∞
/-- The infimum of lengths of piecewise continuously differentiable paths in `U`.
Across connected components the path family is empty, so the distance is infinity. -/
def hyperbolicDistance : hyperbolicDistance_type :=
  fun U x y =>
    ⨅ γ : {γ : Path x y // PiecewiseC1 γ ∧ range γ ⊆ U}, hyperbolicLength U γ.val

abbrev hyperbolicBall_type := Set ℂ → ℂ → ℝ≥0∞ → Set ℂ
def hyperbolicBall : hyperbolicBall_type :=
  fun U x r => {y | hyperbolicDistance U x y < r}

abbrev green_type := Set ℂ → ℂ → ℂ → ℝ≥0∞
/-- Positive Green height on a proper simply connected component, extended by
zero away from that component and with an infinite interior pole. -/
def green : green_type :=
  fun U x y => by
    classical
    exact if x ∉ U then 0 else if y = x then ⊤
      else if IsRiemannComponent U x ∧ y ∈ connectedComponentIn U x
      then ENNReal.ofReal (-Real.log ‖(normalizedRiemannPair U x).2 y‖)
      else 0

end Specs.YeChenExp.Geometry
