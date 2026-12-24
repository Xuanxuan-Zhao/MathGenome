import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtLargest
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtFlowData

open Filter Set
open scoped Topology

noncomputable section

namespace YeChenII.RtCylCaseSpec

open DiskSpec RtTwoSpec RtShiftSpec RtRadiusDefSpec RtCylDataSpec RtFlowDataSpec LimitSpec

/-- The identity branch of the largest-disk argument supplies the fixed-map
cylinder and the microscopic hypotheses for the flow in that very cylinder. -/
def rtCylCase_type : Prop :=
  ∀ (f : AffineReturnMap) (u : Option FreeUltrafilter)
    (x ℓ : ℕ → ℂ) (h : ℕ → ℕ) (η : ℕ → ℝ) (v : ℂ) (hh : ∀ n, 1 ≤ h n),
    let l := fixedReturnFilter u
    let R := fun n => iterateUnivalenceRadius f.map (h n) f.degree_ge_two
      f.infinity_critical (hh n) (x n)
    SmallReturnShift l f.map x ℓ h η v →
    SmallReturnSeparation l f.map x ℓ h →
    TendstoLocallyUniformlyOn l dist
      (fun n => smallReturnAffineDomain f.map (h n) (x n) (R n : ℂ))
      (fun n => largestDiskReturn f.map (h n) f.degree_ge_two f.infinity_critical (hh n) (x n))
      unitDisk id →
    ∃ (r : ℕ → CylinderReturn) (C : ℕ → CylinderData) (mStar : ℝ → ℝ),
      FixedCylinderFlowInput f u r C η mStar ∧
      (∀ᶠ n in l, (r n).h = h n ∧ (r n).p = x n ∧
        0 < ‖returnStep f.map.val (h n) (x n)‖ ∧
        ∀ a : ℕ, 0 < a → a < h n →
          ‖returnStep f.map.val (r n).k (x n)‖ ≤ ‖returnStep f.map.val a (x n)‖) ∧
      ScaleIsLittleO l ℓ (fun n => ‖(r n).displacement (r n).p‖) ∧
      ScaleIsLittleO l (fun n => (r n).displacement (r n).p) R ∧
      FlowMicroscopic l (fun n => .cylinder (C n)) η x ℓ
        (fun n => ℓ n / (r n).displacement (r n).p) v

end YeChenII.RtCylCaseSpec
