import MathGenome.ComplexAnalysis.Topics.D12Complex.Ch07
import MathGenome.ComplexAnalysis.Topics.D12Complex.Ch11
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory Filter
open scoped Topology

universe u

noncomputable section

namespace YeChenII.DiskSpec

open D12Complex (SphereCoordinate sphereCoordinate finiteCoordinate infinityCoordinate)
open D12Complex.Mobius (Coefficients Regular mobiusMap)
open D12Complex.Chordal (chartRotation reciprocal chordal)

abbrev S_type := Type

/-- The Riemann sphere with the one-point compactification topology. -/
abbrev S : S_type := D12Complex.RiemannSphere

instance : MeasurableSpace S := borel S
instance : BorelSpace S := ⟨rfl⟩

abbrev sphereFinite_type := ℂ → S

abbrev sphereFinite : sphereFinite_type := D12Complex.sphereFinite

abbrev sphereInfty_type := S

abbrev sphereInfty : sphereInfty_type := D12Complex.sphereInfty

abbrev finiteChart_type := PartialEquiv S ℂ

abbrev finiteChart : finiteChart_type := D12Complex.finiteChart

abbrev infinityChart_type := PartialEquiv S ℂ

abbrev infinityChart : infinityChart_type := D12Complex.infinityChart

abbrev IsDomain_type := Set ℂ → Prop

abbrev IsDomain : IsDomain_type := D12Complex.IsDomain

abbrev HolomorphicOn_type := Set ℂ → (ℂ → ℂ) → Prop

abbrev HolomorphicOn : HolomorphicOn_type := D12Complex.HolomorphicOn

abbrev PlaneSphereHolomorphicOn_type := Set ℂ → (ℂ → S) → Prop

abbrev PlaneSphereHolomorphicOn : PlaneSphereHolomorphicOn_type := D12Complex.PlaneSphereHolomorphicOn

abbrev SphereHolomorphicOn_type := Set S → (S → S) → Prop

abbrev SphereHolomorphicOn : SphereHolomorphicOn_type := D12Complex.SphereHolomorphicOn

abbrev UnivalentOn_type := Set ℂ → (ℂ → ℂ) → Prop

def UnivalentOn : UnivalentOn_type := fun U f => HolomorphicOn U f ∧ Set.InjOn f U

abbrev PlaneSphereUnivalentOn_type := Set ℂ → (ℂ → S) → Prop

def PlaneSphereUnivalentOn : PlaneSphereUnivalentOn_type := fun U f => PlaneSphereHolomorphicOn U f ∧ Set.InjOn f U

abbrev SphereUnivalentOn_type := Set S → (S → S) → Prop

def SphereUnivalentOn : SphereUnivalentOn_type := fun U f => SphereHolomorphicOn U f ∧ Set.InjOn f U

abbrev SpherePlaneHolomorphicOn_type := Set S → (S → ℂ) → Prop

def SpherePlaneHolomorphicOn : SpherePlaneHolomorphicOn_type := fun U f =>
  SphereHolomorphicOn U (sphereFinite ∘ f)

abbrev SpherePlaneUnivalentOn_type := Set S → (S → ℂ) → Prop

def SpherePlaneUnivalentOn : SpherePlaneUnivalentOn_type := fun U f =>
  SpherePlaneHolomorphicOn U f ∧ Set.InjOn f U

abbrev disk_type := ℂ → ℝ → Set ℂ

def disk : disk_type := Metric.ball

abbrev unitDisk_type := Set ℂ

def unitDisk : unitDisk_type := disk 0 1

abbrev unitCircle_type := Set ℂ

/-- The boundary of the open unit disk. -/
def unitCircle : unitCircle_type := frontier unitDisk

abbrev sphericalDist_type := S → S → ℝ

/-- The spherical distance in the paper's half-unit-sphere normalization. -/
def sphericalDist : sphericalDist_type := fun p q => Real.arcsin (chordal p q)

abbrev sphericalDisk_type := S → ℝ → Set S

def sphericalDisk : sphericalDisk_type := fun p r => {q | sphericalDist p q < r}

abbrev sphericalDistToSet_type := S → Set S → ℝ

/-- The real infimum of distances, with the real infimum of the empty set set to zero. -/
def sphericalDistToSet : sphericalDistToSet_type := fun p U => sInf (sphericalDist p '' U)

abbrev sphericalDiam_type := Set S → ℝ

def sphericalDiam : sphericalDiam_type := fun U => sSup {d | ∃ p ∈ U, ∃ q ∈ U, d = sphericalDist p q}

abbrev planeArea_type := Measure ℂ

def planeArea : planeArea_type := volume

abbrev sphericalDensity_type := ℂ → ℝ

/-- Spherical length density in either of the standard coordinates. -/
def sphericalDensity : sphericalDensity_type := fun z => (1 + ‖z‖ ^ 2)⁻¹

abbrev sphericalArea_type := Measure S

def sphericalArea : sphericalArea_type := 
  Measure.map sphereFinite
    (planeArea.withDensity fun z => ENNReal.ofReal ((sphericalDensity z) ^ 2))

def sphericalArea_infty_type : Prop :=
  sphericalArea {sphereInfty} = 0

abbrev planeSphericalDeriv_type := (ℂ → S) → ℂ → ℝ

def planeSphericalDeriv : planeSphericalDeriv_type := D12Complex.SphericalDerivative.sphericalDeriv

abbrev sphereSphericalDerivIn_type := SphereCoordinate → (S → S) → S → ℝ

/-- Derivative norm for a sphere source point in the source of the chosen chart. -/
def sphereSphericalDerivIn : sphereSphericalDerivIn_type := fun c f p =>
  planeSphericalDeriv (f ∘ (sphereCoordinate c).symm) (sphereCoordinate c p) /
    sphericalDensity (sphereCoordinate c p)

abbrev sphereSphericalDeriv_type := (S → S) → S → ℝ

def sphereSphericalDeriv : sphereSphericalDeriv_type := by
  classical
  exact fun f p =>
    if p = sphereInfty then sphereSphericalDerivIn .reciprocal f p
    else sphereSphericalDerivIn .finite f p

abbrev UnitPhase_type := Type

abbrev UnitPhase : UnitPhase_type := {u : ℂ // ‖u‖ = 1}

abbrev phaseRotation_type := UnitPhase → S → S

/-- Rotation of the finite plane about zero by a fixed unit complex factor. -/
def phaseRotation : phaseRotation_type := fun u p =>
  OnePoint.elim p sphereInfty (fun z => sphereFinite ((u : ℂ) * z))

abbrev rotationAt_type := SphereCoordinate → UnitPhase → S → S → S

/-- A local choice of rotation taking zero to x. Fix c and u on the coordinate neighborhood of the limiting center. Evaluate only at centers in the source of c. -/
def rotationAt : rotationAt_type := fun c u x =>
  match c with
  | .finite => chartRotation (-finiteCoordinate x) ∘ phaseRotation u
  | .reciprocal => reciprocal ∘ chartRotation (-infinityCoordinate x) ∘ phaseRotation u

def rotationAt_center_type : Prop :=
  ∀ (c : SphereCoordinate) (u : UnitPhase) (x : S),
    x ∈ (sphereCoordinate c).source → rotationAt c u x (sphereFinite 0) = x

abbrev A_type := SphereCoordinate → UnitPhase → S → ℝ → ℂ → S

/-- The physical chart A(x,r), used at positive r, with rotation fixed by the same coordinate choice and phase. -/
def A : A_type := fun c u x r Z =>
  rotationAt c u x (sphereFinite ((r : ℂ) * Z))

abbrev mobiusSimilarityChart_type := Coefficients → ℂ → ℂ → ℂ → S

/-- The similarity Z ↦ a + b Z in the fixed Möbius coordinate whose inverse is represented by M. Use regular M and nonzero b. -/
def mobiusSimilarityChart : mobiusSimilarityChart_type := fun M a b Z =>
  mobiusMap M (sphereFinite (a + b * Z))

abbrev ShrinkingPhysicalCharts_type := {ι : Type u} → Filter ι → S →
    (ι → Set ℂ) → (ι → ℂ → S) → Prop

/-- Families in the two physical coordinate models, with a common local rotation phase or a common Möbius chart. The representatives are compared only on their chart domains. -/
def ShrinkingPhysicalCharts : ShrinkingPhysicalCharts_type := fun l x U P =>
  (∀ᶠ i in l, IsOpen (U i) ∧ (0 : ℂ) ∈ U i) ∧
  ((∃ (c : SphereCoordinate) (u : UnitPhase) (xᵢ : _ → S) (r : _ → ℝ),
      x ∈ (sphereCoordinate c).source ∧ Tendsto xᵢ l (𝓝 x) ∧ Tendsto r l (𝓝 0) ∧
      ∀ᶠ i in l, xᵢ i ∈ (sphereCoordinate c).source ∧ 0 < r i ∧
        Set.EqOn (P i) (A c u (xᵢ i) (r i)) (U i)) ∨
   (∃ (M : Coefficients) (a₀ : ℂ) (a b : _ → ℂ),
      Regular M ∧ x = mobiusMap M (sphereFinite a₀) ∧
      Tendsto a l (𝓝 a₀) ∧ Tendsto b l (𝓝 0) ∧
      ∀ᶠ i in l, b i ≠ 0 ∧ Set.EqOn (P i) (mobiusSimilarityChart M (a i) (b i)) (U i)))

end YeChenII.DiskSpec
