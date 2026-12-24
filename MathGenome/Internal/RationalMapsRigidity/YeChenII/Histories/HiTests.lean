import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiTests
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiActiveDefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiTwoDefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrDefWitness
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Angular

open scoped ENNReal

noncomputable section

namespace YeChenII

@[inherit_doc HiTestsSpec.IsFirstEntrySetup]
abbrev IsFirstEntrySetup : HiTestsSpec.IsFirstEntrySetup_type :=
  @HiTestsSpec.IsFirstEntrySetup

@[inherit_doc HiTestsSpec.firstEntryGood]
abbrev firstEntryGood : HiTestsSpec.firstEntryGood_type :=
  @HiTestsSpec.firstEntryGood

@[inherit_doc HiTestsSpec.firstEntryBad]
abbrev firstEntryBad : HiTestsSpec.firstEntryBad_type :=
  @HiTestsSpec.firstEntryBad

@[inherit_doc HiTestsSpec.IsFirstEntryTestSizes]
abbrev IsFirstEntryTestSizes : HiTestsSpec.IsFirstEntryTestSizes_type :=
  @HiTestsSpec.IsFirstEntryTestSizes

@[inherit_doc HiTestsSpec.IsRetainedFirstEntryTest]
abbrev IsRetainedFirstEntryTest : HiTestsSpec.IsRetainedFirstEntryTest_type :=
  @HiTestsSpec.IsRetainedFirstEntryTest

@[inherit_doc HiTestsSpec.firstVisitTime]
abbrev firstVisitTime : HiTestsSpec.firstVisitTime_type :=
  @HiTestsSpec.firstVisitTime

@[inherit_doc HiTestsSpec.badFirstVisit]
abbrev badFirstVisit : HiTestsSpec.badFirstVisit_type :=
  @HiTestsSpec.badFirstVisit

@[inherit_doc HiTestsSpec.IsFirstEntryDepth]
abbrev IsFirstEntryDepth : HiTestsSpec.IsFirstEntryDepth_type :=
  @HiTestsSpec.IsFirstEntryDepth

@[inherit_doc HiTestsSpec.hitsFirstEntryTest]
abbrev hitsFirstEntryTest : HiTestsSpec.hitsFirstEntryTest_type :=
  @HiTestsSpec.hitsFirstEntryTest

@[inherit_doc HiTestsSpec.firstEntryHit]
abbrev firstEntryHit : HiTestsSpec.firstEntryHit_type :=
  @HiTestsSpec.firstEntryHit

@[inherit_doc HiTestsSpec.firstEntryCutoff]
abbrev firstEntryCutoff : HiTestsSpec.firstEntryCutoff_type :=
  @HiTestsSpec.firstEntryCutoff

@[inherit_doc HiTestsSpec.firstEntryUnit]
abbrev firstEntryUnit : HiTestsSpec.firstEntryUnit_type :=
  @HiTestsSpec.firstEntryUnit

@[inherit_doc HiTestsSpec.IsFirstEntrySlack]
abbrev IsFirstEntrySlack : HiTestsSpec.IsFirstEntrySlack_type :=
  @HiTestsSpec.IsFirstEntrySlack

theorem firstVisitTime_eq_coe : HiTestsSpec.firstVisitTime_eq_coe_type := by
  classical
  intro visit j
  change firstVisitTime visit = (j : WithTop ℕ) ↔ visit j ∧ ∀ k < j, ¬ visit k
  unfold firstVisitTime HiTestsSpec.firstVisitTime
  by_cases h : ∃ k, visit k
  · rw [dite_eq_left h]
    exact WithTop.coe_inj.trans (Nat.find_eq_iff h)
  · rw [dite_eq_right h]
    simp only [WithTop.top_ne_natCast, false_iff]
    exact fun hj => h ⟨j, hj.1⟩

theorem firstVisitTime_eq_top : HiTestsSpec.firstVisitTime_eq_top_type := by
  classical
  intro visit
  change firstVisitTime visit = ⊤ ↔ ∀ j, ¬ visit j
  unfold firstVisitTime HiTestsSpec.firstVisitTime
  by_cases h : ∃ k, visit k
  · rw [dite_eq_left h]
    simp only [WithTop.natCast_ne_top, false_iff]
    exact fun hnone => hnone _ (Nat.find_spec h)
  · rw [dite_eq_right h]
    exact ⟨fun _ j hj => h ⟨j, hj⟩, fun _ => rfl⟩

/-- Any time at which a visit occurs bounds the first visit from above. -/
theorem firstVisitTime_le_of_visit {visit : ℕ → Prop} {j : ℕ} (hj : visit j) :
    firstVisitTime visit ≤ (j : WithTop ℕ) := by
  classical
  unfold firstVisitTime HiTestsSpec.firstVisitTime
  rw [dite_eq_left (show ∃ k, visit k from ⟨j, hj⟩)]
  exact WithTop.coe_le_coe.2 (Nat.find_min' _ hj)

theorem firstEntry_avoidance : HiTestsSpec.firstEntry_avoidance_type := by
  classical
  intro d f xStar H u b n D lam t z _ j hj hjm c hc
  apply lt_of_not_ge
  intro hhit
  have hvisit : hitsFirstEntryTest f xStar H (b n) lam t z j :=
    ⟨hj, c, hc, hhit⟩
  have hfirst := firstVisitTime_le_of_visit hvisit
  change firstEntryHit f xStar H (b n) lam t z ≤ (j : WithTop ℕ) at hfirst
  change j < firstEntryCutoff f xStar H u b n D lam t z at hjm
  unfold firstEntryCutoff HiTestsSpec.firstEntryCutoff at hjm
  by_cases hz : z ∈ firstEntryGood f xStar H u b
  · rw [ite_eq_left hz] at hjm
    have hfinite : firstEntryHit f xStar H (b n) lam t z ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hfirst (WithTop.coe_lt_top j))
    have hbound : (firstEntryHit f xStar H (b n) lam t z).untopD D ≤ j :=
      (WithTop.untopD_le_iff hfinite).2 hfirst
    exact (not_lt_of_ge hbound) (lt_min_iff.mp hjm).1
  · rw [ite_eq_right hz] at hjm
    exact (Nat.not_lt_zero _) hjm

end YeChenII
