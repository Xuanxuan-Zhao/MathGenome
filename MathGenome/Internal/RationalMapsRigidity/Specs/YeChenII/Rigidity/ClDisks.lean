import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClRecorddefs

open Set
open D12Complex (SphereCoordinate sphereCoordinate)

namespace YeChenII.ClDisksSpec

open DiskSpec (S SphereHolomorphicOn)
open ClBallSpec (ParameterBall)
open ClRecorddefsSpec (BasinRecords ConstantBasinDataDisk)

/-- Joint holomorphy of a parameterized sphere map in local source and target coordinates. -/
def JointDiskHolomorphicOn (T : Set ℂ) (X : Set S) (h : ℂ → S → S) : Prop :=
  ∀ t ∈ T, ∀ x ∈ X, ∃ (c e : SphereCoordinate) (V : Set (ℂ × ℂ)),
    x ∈ (sphereCoordinate c).source ∧ IsOpen V ∧ (t, sphereCoordinate c x) ∈ V ∧
    (∀ q ∈ V, q.1 ∈ T ∧ q.2 ∈ (sphereCoordinate c).target ∧
      (sphereCoordinate c).symm q.2 ∈ X ∧
      h q.1 ((sphereCoordinate c).symm q.2) ∈ (sphereCoordinate e).source) ∧
    DifferentiableOn ℂ (fun q => sphereCoordinate e (h q.1 ((sphereCoordinate c).symm q.2))) V

/-- The phasewise change of basin coordinates on a disk of constant data. -/
def basinDiskConjugacy_type : Prop :=
  ∀ {d : ℕ} {B : ParameterBall d} {R : BasinRecords B}
    {base : R.toBasinCoordinates.domain} (D : ConstantBasinDataDisk R base),
    let C := R.toBasinCoordinates
    let T := Metric.ball 0 D.radius
    let X₀ := C.trappingSet base
    ∃ h : ℂ → S → S,
      JointDiskHolomorphicOn T X₀ h ∧
      (∀ x ∈ X₀, h 0 x = x) ∧
      ∀ (t : ℂ) (ht : t ∈ T),
        let b : C.domain := ⟨D.parameter t, D.mapsTo ht⟩
        let Xₜ := C.trappingSet b
        (∀ (j : ClRecorddefsSpec.BasinPhase B) x,
          x ∈ (C.phaseChart j).disk base.val (C.phaseRadius j.1) →
          h t x = ((C.phaseChart j).chart.symm
            (b.val, ((C.phaseChart j).chart (base.val, x)).2)).2) ∧
        BijOn (h t) X₀ Xₜ ∧ SphereHolomorphicOn X₀ (h t) ∧
        (∃ g : S → S, SphereHolomorphicOn Xₜ g ∧
          LeftInvOn g (h t) X₀ ∧ RightInvOn g (h t) Xₜ) ∧
        (∀ x ∈ X₀, h t ((C.rat base).val x) = (C.rat b).val (h t x)) ∧
        (∀ x ∈ X₀, ∀ (m : ℕ), 1 ≤ m → ∀ i,
          h t x = C.criticalOrbit b i m ↔ x = C.criticalOrbit base i m) ∧
        ∀ l : ℕ, 1 ≤ l →
          h t '' (X₀ ∩ ⋃ m ∈ Icc 1 l, (RatdefsSpec.ratIterate (C.rat base) m) ''
            DegreeDefsSpec.criticalSet univ (C.rat base).val) =
          Xₜ ∩ ⋃ m ∈ Icc 1 l, (RatdefsSpec.ratIterate (C.rat b) m) ''
            DegreeDefsSpec.criticalSet univ (C.rat b).val

end YeChenII.ClDisksSpec
