import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClRank
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClRecorddefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.Tangent

noncomputable section

namespace YeChenII.TransverseSpec

open Set Metric
open ClBallSpec ClRecorddefsSpec ClParamdefsSpec ClRankSpec ClSectionSpec ClHyperSpec

/-- In a record neighborhood with holomorphic basin data, a generic point of a
maximal-rank subball admits a constant-data disk transverse to Möbius conjugation.
The base of the disk and the normalization base are separate choices. -/
def transverseBasinDisk_type : Prop :=
  ∀ {d : ℕ} {B : ParameterBall d} (R : BasinRecords B) [Fintype R.DataIndex],
    DifferentiableOn ℂ R.data R.toBasinCoordinates.domain →
    Fintype.card R.DataIndex = B.attracted.card →
    ∃ (a : ParameterSpace (2 * d + 1)) (ρ : ℝ) (r : ℕ),
      0 < ρ ∧ ball a ρ ⊆ R.toBasinCoordinates.domain ∧
      (∀ x ∈ R.toBasinCoordinates.domain, complexDerivativeRank R.data x ≤ r) ∧
      (∀ x ∈ ball a ρ, complexDerivativeRank R.data x = r) ∧
      ∃ base : R.toBasinCoordinates.domain,
        base.val ∈ ball a ρ ∧
        Generic (R.toBasinCoordinates.rat base) ∧
        let D := fderiv ℂ R.data base.val
        let I := LinearMap.range D.toLinearMap
        let K := LinearMap.ker D.toLinearMap
        Module.finrank ℂ K = 2 * d + 1 - r ∧
        2 * d + 1 - B.attracted.card ≤ 2 * d + 1 - r ∧
        3 < 2 * d + 1 - B.attracted.card ∧
        ∃ e : OpenPartialHomeomorph (ParameterSpace (2 * d + 1)) (I × K),
          base.val ∈ e.source ∧ e.source ⊆ ball a ρ ∧
          DifferentiableOn ℂ e e.source ∧ DifferentiableOn ℂ e.symm e.target ∧
          (∀ x ∈ e.source, R.data x = R.data base.val ↔
            (e x).1 = (e base.val).1) ∧
          ∃ (disk : ConstantBasinDataDisk R base) (F : ℂ → DiskSpec.S → DiskSpec.S),
            Set.MapsTo disk.parameter (ball 0 disk.radius) e.source ∧
            (∀ t (ht : t ∈ ball 0 disk.radius),
              F t = (R.toBasinCoordinates.rat ⟨disk.parameter t, disk.mapsTo ht⟩).val) ∧
            (∀ t ∈ ball 0 disk.radius, ∀ p,
              D12Complex.PlaneSphereHolomorphicAt (fun s => F s p) t) ∧
            F 0 = (R.toBasinCoordinates.rat base).val ∧
            familyDerivative F 0 ∈ holomorphicSections (R.toBasinCoordinates.rat base).val ∧
            familyDerivative F 0 ∉
              infinitesimalConjugacyDirections (R.toBasinCoordinates.rat base).val

end YeChenII.TransverseSpec
