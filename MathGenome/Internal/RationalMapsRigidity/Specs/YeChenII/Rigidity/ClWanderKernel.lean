import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClChain
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Dyn
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

open Set MeasureTheory
open scoped ENNReal

namespace YeChenII.ClWanderKernelSpec

open DiskSpec RatdefsSpec DynSpec CoefficientSpec QcSpec QcweakSpec ClSectionSpec

def kernel_zero_on_julia_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (V : SphereVectorField),
    (∀ c, ContinuousOn (sphereVectorIn c V) (sourceCoordinateDomain univ c)) →
    infinitesimalConjugacy f.val (vectorFieldSection V) = 0 →
    ∀ p ∈ juliaSet f, vectorFieldSection V p = 0

def disk_boundary_distance_type : Prop :=
  ∀ (g : OpenPartialHomeomorph ℂ ℂ),
    ConformalPlaneCoordinate g → g.source = unitDisk →
    Bornology.IsBounded g.target →
    ∀ z ∈ unitDisk, let τ := 1 - ‖z‖
      let δ := Metric.infDist (g z) (frontier g.target)
      τ * ‖deriv g z‖ / 4 ≤ δ ∧ δ ≤ 2 * τ * ‖deriv g z‖ ∧
      ‖deriv g 0‖ / 32 * τ ^ 2 ≤ δ

def kernel_disk_pullback_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (V : SphereVectorField) (ν : SphereCoefficient univ)
    (x : S) (g : OpenPartialHomeomorph ℂ ℂ) (ω : ℂ → ℂ),
    (∀ c, ContinuousOn (sphereVectorIn c V) (sourceCoordinateDomain univ c)) →
    infinitesimalConjugacy f.val (vectorFieldSection V) = 0 →
    HasSphereVectorDbar univ V ν →
    ConformalPlaneCoordinate g → g.source = unitDisk →
    sphereFinite '' g.target = fatouComponent f x →
    Bornology.IsBounded g.target →
    MemLp ω ∞ (planeArea.restrict unitDisk) →
    (ω =ᵐ[planeArea.restrict unitDisk] planeBeltramiPull g (sphereCoefficientIn .finite ν)) →
    let M := (eLpNorm ω ∞ (planeArea.restrict unitDisk)).toReal
    HasWeakDbar unitDisk (planeVectorPull g V.finite) ω ∧
    ContinuousOn (planeVectorPull g V.finite) unitDisk ∧
    ∀ B ε : ℝ, 0 ≤ B → 0 < ε →
      (∀ a ∈ closure g.target, ∀ b ∈ closure g.target, 0 < dist a b → dist a b < ε →
        ‖V.finite a - V.finite b‖ ≤ B * M * dist a b * (1 + |Real.log (dist a b)|)) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ unitDisk,
        let τ := 1 - ‖z‖
        ‖planeVectorPull g V.finite z‖ ≤ C * M * τ * (1 + |Real.log τ|)

end YeChenII.ClWanderKernelSpec
