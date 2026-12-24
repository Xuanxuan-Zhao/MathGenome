import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClMotionhomeo
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClVelocity

open Set Metric D12Complex

noncomputable section

namespace YeChenII.ClInfconjSpec

open DiskSpec (S)
open RatdefsSpec (ratIterate)
open DynSpec (fatouSet)
open ClBallSpec (ParameterBall)
open ClRecorddefsSpec (BasinRecords BasinPhase ConstantBasinDataDisk)
open ClSectionSpec
open ClVelocitySpec (DiskMotion motionVelocity)
open DegreeDefsSpec (degreeCoordinate)

/-- The parameter on the record domain, extended by the base off the disk. -/
def basinDiskParameter {d : ℕ} {B : ParameterBall d} {R : BasinRecords B}
    {base : R.toBasinCoordinates.domain} (D : ConstantBasinDataDisk R base)
    (t : ℂ) : R.toBasinCoordinates.domain := by
  classical
  exact if ht : t ∈ ball 0 D.radius then ⟨D.parameter t, D.mapsTo ht⟩ else base

/-- Holomorphicity of the tangent coefficients on an open subset of the sphere. -/
def HolomorphicVectorFieldOn (U : Set S) (X : SectionAlong id) : Prop :=
  ∀ p ∈ U, ∀ c : SphereCoordinate, p ∈ (sphereCoordinate c).source →
    AnalyticAt ℂ (sectionIn id c c X) (sphereCoordinate c p)

/-- The motion on a constant-data disk induces an infinitesimal conjugacy on the
whole sphere. Its velocity is holomorphic in the phase disks and their successive
preimages, which exhaust the Fatou set. -/
def basinInfinitesimalConjugacy_type : Prop :=
  ∀ {d : ℕ} {B : ParameterBall d} {R : BasinRecords B}
    {base : R.toBasinCoordinates.domain} (D : ConstantBasinDataDisk R base),
    let C := R.toBasinCoordinates
    let f := C.rat base
    let X₀ := C.trappingSet base
    let b := basinDiskParameter D
    let F : ℂ → S → S := fun t => (C.rat (b t)).val
    let c := fun (i : Fin (2 * d - 2)) t => B.criticalPoint i (b t).val
    fatouSet f = ⋃ n : ℕ, ratIterate f n ⁻¹' X₀ →
    ∃ (r : ℝ), r ≤ D.radius ∧ ∃ h : ℂ → S → S,
      DiskMotion r h ∧
      (∀ t ∈ ball 0 r,
        (∃ H : S ≃ₜ S, ∀ p, H p = h t p) ∧
        (∀ p : S, h t (f.val p) = F t (h t p)) ∧
        (∀ (j : BasinPhase B) p,
          p ∈ (C.phaseChart j).disk base.val (C.phaseRadius j.1) →
          h t p = ((C.phaseChart j).chart.symm
            ((b t).val, ((C.phaseChart j).chart (base.val, p)).2)).2) ∧
        ∀ i, h t (c i 0) = c i t) ∧
      let X := motionVelocity h
      let δf := familyDerivative F 0
      (∀ a : SphereCoordinate, Continuous (sectionIn id a a X)) ∧
      infinitesimalConjugacy f.val X = δf ∧
      (∀ i, X (c i 0) =
        deriv (fun t => sphereCoordinate (degreeCoordinate (c i 0)) (c i t)) 0 ∧
        X (f.val (c i 0)) = δf (c i 0)) ∧
      (∀ n : ℕ, HolomorphicVectorFieldOn (ratIterate f n ⁻¹' X₀) X) ∧
      HolomorphicVectorFieldOn (fatouSet f) X

end YeChenII.ClInfconjSpec
