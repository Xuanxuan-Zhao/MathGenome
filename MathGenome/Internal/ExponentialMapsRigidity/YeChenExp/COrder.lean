import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.COrder
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLiftLocal

open Filter Set
open Specs.YeChenExp.COrder

namespace YeChenExp

private theorem earlier_or_eq_or_earlier {m : ℕ} (T : Fin m → ℕ) (p q : ℕ × Fin m) :
    earlier T p q ∨ p = q ∨ earlier T q p := by
  rcases lt_trichotomy (p.1 + T p.2) (q.1 + T q.2) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lt_trichotomy p.2 q.2 with hlt | hi | hgt
    · exact Or.inl (Or.inr ⟨heq, hlt⟩)
    · have hk : p.1 = q.1 := Nat.add_right_cancel (by simpa only [hi] using heq)
      exact Or.inr (Or.inl (Prod.ext hk hi))
    · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, hgt⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

theorem recover_entry_of_earlier : recover_entry_of_earlier_type := by
  intro ι M f _ F s hdiv hbounded
  obtain ⟨C, hC⟩ := hbounded
  unfold EventuallyRecoversEntry
  filter_upwards [hdiv C, hC] with n hdeep hbound
  have noEarlierCollision (x y : (s n).lift.A)
      (hxy : Specs.YeChenExp.CLiftDef.endpoint (s n).lift x =
        Specs.YeChenExp.CLiftDef.endpoint (s n).lift y)
      (hp : earlier (s n).T ((s n).lift.label x) ((s n).lift.label y)) : False := by
    have hunavailable hmem := (s n).minimal y ((s n).lift.label x) hmem hp
    have hle := hbound y ((s n).lift.label x) hp hunavailable
    have hdepth : (s n).outputDepth x ((s n).lift.label x) =
        (s n).outputDepth y ((s n).lift.label x) := by
      simp only [EntryOrderStage.outputDepth, hxy]
    exact (not_le_of_gt (hdeep x)) (hdepth.trans_le hle)
  have hlabel : ∀ ⦃x y : (s n).lift.A⦄,
      Specs.YeChenExp.CLiftDef.endpoint (s n).lift x =
        Specs.YeChenExp.CLiftDef.endpoint (s n).lift y →
      (s n).lift.label x = (s n).lift.label y := by
    intro x y hxy
    rcases earlier_or_eq_or_earlier (s n).T ((s n).lift.label x) ((s n).lift.label y)
      with hp | heq | hp
    · exact (noEarlierCollision x y hxy hp).elim
    · exact heq
    · exact (noEarlierCollision y x hxy.symm hp).elim
  exact ⟨hlabel, fun _ _ hxy => CLiftData.endpoint_recovery (s n).lift (hlabel hxy) hxy⟩

theorem recover_entry : recover_entry_type := by
  intro ι M f hf F s hdiv hbounded
  apply recover_entry_of_earlier hf F s hdiv
  obtain ⟨C, hC⟩ := hbounded
  refine ⟨C, hC.mono ?_⟩
  intro n hbound x p hp hunavailable
  have hend : p.1 + (s n).T p.2 ≤ ((s n).lift.label x).1 + (s n).T ((s n).lift.label x).2 := by
    rcases hp with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le
  exact hbound x p hend hunavailable

theorem entry_return_interval : entry_return_interval_type := by
  intro m T p q hend j hj
  exact ⟨Nat.zero_le j, hj.2.trans hend⟩

end YeChenExp
