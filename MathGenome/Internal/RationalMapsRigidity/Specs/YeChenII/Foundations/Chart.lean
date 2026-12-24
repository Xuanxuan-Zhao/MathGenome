import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.SphereMetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.UniformSpace.UniformConvergence

open Filter Set
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate)
open D12Complex.Mobius (Coefficients Regular mobiusMap)
open YeChenII.DiskSpec

namespace YeChenII.ChartSpec

/-- In each standard coordinate neighborhood the phase can be held fixed as the
center varies. Every limiting center belongs to such a neighborhood. -/
def localPhysicalRotations_type : Prop :=
  (∀ x : S, ∃ c : SphereCoordinate, x ∈ (sphereCoordinate c).source) ∧
  ∀ (c : SphereCoordinate) (u : UnitPhase),
    IsOpen (sphereCoordinate c).source ∧
    (∀ p : S, ContinuousOn (fun x => rotationAt c u x p) (sphereCoordinate c).source) ∧
    (∀ x ∈ (sphereCoordinate c).source, rotationAt c u x (sphereFinite 0) = x) ∧
    ∀ x ∈ (sphereCoordinate c).source,
      (∃ M : Coefficients, Regular M ∧ rotationAt c u x = mobiusMap M) ∧
      Function.Bijective (rotationAt c u x) ∧
      ∀ p q, sphericalDist (rotationAt c u x p) (rotationAt c u x q) = sphericalDist p q

/-- Any two holomorphic spherical rotations sending zero to the same point
differ by a unit phase in the source. -/
def rotationsDifferByPhase_type : Prop :=
  ∀ M N : Coefficients, Regular M → Regular N →
    (∀ p q, sphericalDist (mobiusMap M p) (mobiusMap M q) = sphericalDist p q) →
    (∀ p q, sphericalDist (mobiusMap N p) (mobiusMap N q) = sphericalDist p q) →
    mobiusMap M (sphereFinite 0) = mobiusMap N (sphereFinite 0) →
    ∃ u : UnitPhase, mobiusMap N = mobiusMap M ∘ phaseRotation u

def physicalChart_pullbackLength_type : Prop :=
  YeChenII.SphereMetricSpec.physicalChart_lineElement_type

/-- The same rotation is used in the two evaluations. The estimate is uniform
even in the choice of center and phase. -/
def physicalChart_scaledDist_type : Prop :=
  ∀ K : Set ℂ, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (c : SphereCoordinate) (u : UnitPhase) (x : S) (r : ℝ), 0 < r → r < δ →
    ∀ z ∈ K, ∀ w ∈ K,
      |sphericalDist (A c u x r z) (A c u x r w) / r - dist z w| < ε

/-- Changes of coordinates and their inverses on their actual chart domains.
The derivatives at the center can be compared in any common fixed Möbius
coordinate finite at the limiting center. The errors from the unit phases
converge uniformly on each compact set in every derivative order (including
order zero). Equal first derivatives give phase one. -/
def shrinkingChartChanges_type : Prop :=
  ∀ {ι : Type*} (l : Filter ι) (x : S) (U V : ι → Set ℂ) (P Q : ι → ℂ → S)
    (H : Coefficients) (dP dQ : ι → ℂ),
    ShrinkingPhysicalCharts l x U P → ShrinkingPhysicalCharts l x V Q →
    (∀ K : Set ℂ, IsCompact K → ∀ᶠ i in l, K ⊆ U i ∧ K ⊆ V i) →
    Regular H → mobiusMap H x ≠ sphereInfty →
    (∀ᶠ i in l, P i 0 = Q i 0 ∧
      HasDerivAt (fun z => finiteChart (mobiusMap H (P i z))) (dP i) 0 ∧
      HasDerivAt (fun z => finiteChart (mobiusMap H (Q i z))) (dQ i) 0 ∧
      ‖dP i‖ = ‖dQ i‖) →
    ∃ (T I : ι → ℂ → ℂ) (u : ι → UnitPhase),
      (∀ᶠ i in l, T i 0 = 0 ∧ I i 0 = 0 ∧ (u i : ℂ) = dQ i / dP i) ∧
      ∀ K : Set ℂ, IsCompact K →
        (∀ᶠ i in l, AnalyticOnNhd ℂ (T i) K ∧ AnalyticOnNhd ℂ (I i) K ∧
          (∀ z ∈ K, z ∈ V i ∧ T i z ∈ U i ∧ P i (T i z) = Q i z) ∧
          (∀ z ∈ K, z ∈ U i ∧ I i z ∈ V i ∧ Q i (I i z) = P i z)) ∧
        ∀ n : ℕ,
          TendstoUniformlyOn
            (fun i z => iteratedDeriv n (T i) z -
              iteratedDeriv n (fun w => (u i : ℂ) * w) z) (fun _ => 0) l K ∧
          TendstoUniformlyOn
            (fun i z => iteratedDeriv n (I i) z -
              iteratedDeriv n (fun w => (u i : ℂ)⁻¹ * w) z) (fun _ => 0) l K

end YeChenII.ChartSpec
