import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.OmegaPosition

namespace PC2D1.FND04.OmegaPosition
open OmegaCalc InductionOrders

theorem positionSup : Expected.positionSup := by
  intro p h n
  let : IsWellOrder p.domain p.rel := h
  unfold position
  apply le_antisymm
  · by_contra! lt
    have b := lt.trans (Ordinal.typein_lt_type p.rel n)
    have e := Ordinal.typein_enum p.rel b
    have r := (Ordinal.typein_lt_typein p.rel).mp (e.trans_lt lt)
    exact (Ordinal.lt_iSup_add_one
      (fun m : {x : p.domain // p.rel x n} => Ordinal.typein p.rel m.val)
      ⟨_, r⟩).ne e
  · exact Ordinal.iSup_add_one_le fun m => (Ordinal.typein_lt_typein p.rel).mpr m.property

theorem memberBound : Expected.memberBound := by
  classical
  intro p h γ Γ d onlyX
  induction d with
  | initial ini =>
    rcases ini with ⟨s,m,n,mem,_⟩ | ⟨n,_,mem⟩
    · obtain ⟨_,eq⟩ := onlyX _ mem
      cases eq
    · obtain ⟨_,eq⟩ := onlyX _ mem
      cases eq
  | conj mem c _ _ _ _ =>
    obtain ⟨n,eq⟩ := onlyX _ mem
    subst_vars
    cases c
  | disj mem c _ _ _ _ =>
    obtain ⟨n,eq⟩ := onlyX _ mem
    subst_vars
    cases c
  | cut _ low => exact (Nat.not_lt_zero _ low).elim
  | @prog α Δ q j useP hj mem β lt _ ih =>
    cases Option.some.inj useP
    by_contra bad
    apply bad
    refine ⟨⟨j,hj⟩,mem,?_⟩
    rw [positionSup p h]
    apply Ordinal.iSup_add_one_le
    intro m
    let k : Preds (progression p) j := ⟨m.val.val,m.val.property,m.property⟩
    obtain ⟨x,hx,bound⟩ := ih k (by
      intro A ha
      rcases Finset.mem_insert.mp ha with eq | old
      · exact ⟨m.val,eq⟩
      · exact onlyX A old)
    have small := bound.trans_lt (lt k)
    rcases Finset.mem_insert.mp hx with eq | old
    · have same : x = m.val := Subtype.ext (Sum.inl.inj (Form.pred.inj eq).2)
      exact same ▸ small
    · exact (bad ⟨x,old,small.le⟩).elim

end PC2D1.FND04.OmegaPosition
