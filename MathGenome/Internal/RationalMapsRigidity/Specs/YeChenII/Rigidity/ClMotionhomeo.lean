import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClMotionlift

open Set Metric

namespace YeChenII.ClMotionhomeoSpec

open DiskSpec (S)
open DynSpec (fatouSet)
open RatdefsSpec (ratIterate)
open DegreeDefsSpec (localDegree)
open ClBallSpec (ParameterBall)
open ClRecorddefsSpec (BasinRecords BasinPhase ConstantBasinDataDisk)
open ClParamdefsSpec (ParameterSpace IsHolomorphicMotion)

/-- The lifted motion on a disk with constant basin data extends to the sphere.
The critical points and all their orbit relations are respected on the same disk. -/
def basinMotionHomeomorph_type : Prop :=
  ∀ {d : ℕ} {B : ParameterBall d} {R : BasinRecords B}
    {base : R.toBasinCoordinates.domain} (D : ConstantBasinDataDisk R base),
    let C := R.toBasinCoordinates
    let f := C.rat base
    let X₀ := C.trappingSet base
    let T := ball (0 : ParameterSpace 1) D.radius
    let e := (OrthonormalBasis.singleton (Fin 1) ℂ).repr
    let b : T → C.domain := fun t =>
      ⟨D.parameter (e.symm t.val), D.mapsTo (by
        rw [mem_ball, ← e.symm.map_zero, e.symm.dist_map]
        exact t.property)⟩
    fatouSet f = ⋃ l : ℕ, ratIterate f l ⁻¹' X₀ →
    ∃ (r : ℝ), 0 < r ∧ r ≤ D.radius ∧
      ∃ h : ParameterSpace 1 → S → S,
        IsHolomorphicMotion 0 r 0 univ (fun t x => h t x.val) ∧
        Continuous (fun p : (ball (0 : ParameterSpace 1) r) × S => h p.1.val p.2) ∧
        ∀ (t : T), t.val ∈ ball (0 : ParameterSpace 1) r →
          (∃ H : S ≃ₜ S, ∀ x, H x = h t.val x) ∧
          (∀ x : S, h t.val (f.val x) = (C.rat (b t)).val (h t.val x)) ∧
          (∀ (j : BasinPhase B) x,
            x ∈ (C.phaseChart j).disk base.val (C.phaseRadius j.1) →
            h t.val x = ((C.phaseChart j).chart.symm
              ((b t).val, ((C.phaseChart j).chart (base.val, x)).2)).2) ∧
          (∀ x : S, localDegree (C.rat (b t)).val (h t.val x) = localDegree f.val x) ∧
          (∀ i, h t.val (B.criticalPoint i base.val) = B.criticalPoint i (b t).val) ∧
          (∀ (x : S) i (a n : ℕ),
            ratIterate f n x = ratIterate f a (B.criticalPoint i base.val) →
            ratIterate (C.rat (b t)) n (h t.val x) = C.criticalOrbit (b t) i a)

end YeChenII.ClMotionhomeoSpec
