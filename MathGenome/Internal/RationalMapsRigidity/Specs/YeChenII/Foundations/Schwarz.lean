import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Disk
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch06.DiskAutomorphisms
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch10.ElementaryMaps
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section

namespace YeChenII.SchwarzSpec

open Set MeasureTheory
open D12Complex (DiskPhi DiskPhiInv IsBiholomorphism BiholomorphicPair)

abbrev diskDensity_type := ℂ → ℝ

/-- Curvature −1 normalization relative to Euclidean length. -/
def diskDensity : diskDensity_type := fun z => 2 / (1 - ‖z‖ ^ 2)

abbrev diskDistance_type := ℂ → ℂ → ℝ

/-- The closed formula for distance between points of the open unit disk. -/
def diskDistance : diskDistance_type := fun a z => 2 * Real.artanh ‖DiskPhi a z‖

/-- Smoothness of the representative is local at points of the parameter interval. -/
def IsSmoothPath (U : Set ℂ) (a b : ℂ) (γ : ℝ → ℂ) : Prop :=
  γ 0 = a ∧ γ 1 = b ∧ MapsTo γ (Icc 0 1) U ∧ ∀ t ∈ Icc 0 1, ContDiffAt ℝ 1 γ t

def weightedLength (ρ : ℂ → ℝ) (γ : ℝ → ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ρ (γ t) * ‖deriv γ t‖

/-- A compatible complete metric with the given distance on the domain. -/
def IsCompleteDomainMetric (U : Set ℂ) (d : ℂ → ℂ → ℝ) : Prop :=
  ∃ m : MetricSpace U,
    (∀ a b : U, @dist U m.toDist a b = d a b) ∧
    m.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace U) ∧
    @CompleteSpace U m.toUniformSpace

def diskDistance_pathLength_type : Prop :=
  ∀ a ∈ DiskSpec.unitDisk, ∀ b ∈ DiskSpec.unitDisk,
    IsLeast {L : ℝ | ∃ γ, IsSmoothPath DiskSpec.unitDisk a b γ ∧
      weightedLength diskDensity γ = L} (diskDistance a b)

def diskDistance_complete_type : Prop :=
  IsCompleteDomainMetric DiskSpec.unitDisk diskDistance

def diskAutomorphism_normalized_type : Prop :=
  ∀ a ∈ DiskSpec.unitDisk,
    BiholomorphicPair DiskSpec.unitDisk DiskSpec.unitDisk (DiskPhi a) (DiskPhiInv a) ∧
      DiskPhi a a = 0 ∧ DiskPhiInv a 0 = a

def diskAutomorphism_classification_type : Prop :=
  (∀ f, IsBiholomorphism DiskSpec.unitDisk DiskSpec.unitDisk f →
    ∃! p : ℂ × ℂ, p.1 ∈ DiskSpec.unitDisk ∧ ‖p.2‖ = 1 ∧
      EqOn f (fun z => p.2 * DiskPhi p.1 z) DiskSpec.unitDisk) ∧
  (∀ a ∈ DiskSpec.unitDisk, ∀ c : ℂ, ‖c‖ = 1 →
    IsBiholomorphism DiskSpec.unitDisk DiskSpec.unitDisk (fun z => c * DiskPhi a z))

def diskAutomorphism_fix_zero_type : Prop :=
  ∀ f, f 0 = 0 →
    (IsBiholomorphism DiskSpec.unitDisk DiskSpec.unitDisk f ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn f (fun z => c * z) DiskSpec.unitDisk)

def diskSchwarzPick_type : Prop :=
  ∀ f, DiskSpec.HolomorphicOn DiskSpec.unitDisk f →
    MapsTo f DiskSpec.unitDisk DiskSpec.unitDisk → ∀ a ∈ DiskSpec.unitDisk,
      (∀ z ∈ DiskSpec.unitDisk, diskDistance (f a) (f z) ≤ diskDistance a z) ∧
      diskDensity (f a) * ‖deriv f a‖ ≤ diskDensity a

def diskSchwarzPick_eq_iff_type : Prop :=
  ∀ f, DiskSpec.HolomorphicOn DiskSpec.unitDisk f →
    MapsTo f DiskSpec.unitDisk DiskSpec.unitDisk → ∀ a ∈ DiskSpec.unitDisk,
      (∀ z ∈ DiskSpec.unitDisk, z ≠ a →
        (diskDistance (f a) (f z) = diskDistance a z ↔
          IsBiholomorphism DiskSpec.unitDisk DiskSpec.unitDisk f)) ∧
      (diskDensity (f a) * ‖deriv f a‖ = diskDensity a ↔
        IsBiholomorphism DiskSpec.unitDisk DiskSpec.unitDisk f)

/-- With a unit phase, the affine coordinate sends the edge to the real axis
and the chosen half-plane to the upper half-plane. -/
def orientedHalfPlane (o u : ℂ) : Set ℂ :=
  {z | 0 < (u * (z - o)).im}

def halfPlaneDensity (o u : ℂ) : ℂ → ℝ :=
  fun z => 1 / (u * (z - o)).im

def halfPlaneToDisk (o u : ℂ) : ℂ → ℂ :=
  fun z => D12Complex.cayley (u * (z - o))

def halfPlaneFromDisk (o u : ℂ) : ℂ → ℂ :=
  fun w => o + u⁻¹ * D12Complex.cayleyInverse w

def halfPlaneDistance (o u : ℂ) : ℂ → ℂ → ℝ :=
  fun a b => diskDistance (halfPlaneToDisk o u a) (halfPlaneToDisk o u b)

def halfPlaneMetric_type : Prop :=
  ∀ o u : ℂ, ‖u‖ = 1 →
    BiholomorphicPair (orientedHalfPlane o u) DiskSpec.unitDisk
      (halfPlaneToDisk o u) (halfPlaneFromDisk o u) ∧
    (∀ z ∈ orientedHalfPlane o u,
      halfPlaneDensity o u z =
        (Metric.infDist z {w : ℂ | (u * (w - o)).im = 0})⁻¹ ∧
      diskDensity (halfPlaneToDisk o u z) * ‖deriv (halfPlaneToDisk o u) z‖ =
        halfPlaneDensity o u z) ∧
    (∀ a ∈ orientedHalfPlane o u, ∀ b ∈ orientedHalfPlane o u,
      IsLeast {L : ℝ | ∃ γ, IsSmoothPath (orientedHalfPlane o u) a b γ ∧
        weightedLength (halfPlaneDensity o u) γ = L} (halfPlaneDistance o u a b)) ∧
    IsCompleteDomainMetric (orientedHalfPlane o u) (halfPlaneDistance o u)


/-- The total length of a finite concatenation of smooth pieces, each
parametrized on the unit interval. Consecutive pieces share their endpoints. -/
inductive PiecewiseSmoothLength (U : Set ℂ) (ρ : ℂ → ℝ) : ℂ → ℂ → ℝ → Prop
  | nil {a} (ha : a ∈ U) : PiecewiseSmoothLength U ρ a a 0
  | cons {a b c : ℂ} {γ : ℝ → ℂ} {L : ℝ}
      (hγ : IsSmoothPath U a b γ) (hL : PiecewiseSmoothLength U ρ b c L) :
      PiecewiseSmoothLength U ρ a c (weightedLength ρ γ + L)

def diskDistance_piecewisePathLength_type : Prop :=
  ∀ a ∈ DiskSpec.unitDisk, ∀ b ∈ DiskSpec.unitDisk,
    IsLeast {L | PiecewiseSmoothLength DiskSpec.unitDisk diskDensity a b L} (diskDistance a b)

def halfPlaneDistance_piecewisePathLength_type : Prop :=
  ∀ o u : ℂ, ‖u‖ = 1 →
    ∀ a ∈ orientedHalfPlane o u, ∀ b ∈ orientedHalfPlane o u,
      IsLeast {L | PiecewiseSmoothLength (orientedHalfPlane o u) (halfPlaneDensity o u) a b L}
        (halfPlaneDistance o u a b)

end YeChenII.SchwarzSpec
