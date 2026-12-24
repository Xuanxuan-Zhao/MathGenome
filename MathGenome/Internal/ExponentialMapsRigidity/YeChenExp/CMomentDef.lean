import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CMomentDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CShiftData
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CChainDef

noncomputable section

namespace YeChenExp

open Specs.YeChenExp.CPuzzleDef (centralPiece centralRadius puzzlePiece)

abbrev momentChain : Specs.YeChenExp.CMomentDef.momentChain_type :=
  Specs.YeChenExp.CMomentDef.momentChain

abbrev momentTime : Specs.YeChenExp.CMomentDef.momentTime_type :=
  Specs.YeChenExp.CMomentDef.momentTime

abbrev momentPoisson : Specs.YeChenExp.CMomentDef.momentPoisson_type :=
  Specs.YeChenExp.CMomentDef.momentPoisson

abbrev momentHeight : Specs.YeChenExp.CMomentDef.momentHeight_type :=
  Specs.YeChenExp.CMomentDef.momentHeight

abbrev momentTerm : Specs.YeChenExp.CMomentDef.momentTerm_type :=
  Specs.YeChenExp.CMomentDef.momentTerm

abbrev momentSum : Specs.YeChenExp.CMomentDef.momentSum_type :=
  Specs.YeChenExp.CMomentDef.momentSum

abbrev momentLagGreen : Specs.YeChenExp.CMomentDef.momentLagGreen_type :=
  Specs.YeChenExp.CMomentDef.momentLagGreen

theorem momentTime_realizes_piece :
    Specs.YeChenExp.CMomentDef.momentTime_realizes_piece_type := by
  intro c Γ S g U hprog hinterp i hi
  change U (momentTime c Γ S g i) = shiftPiece c Γ S g i
  obtain ⟨hlag, _, hzero⟩ := hprog.2.2.2.2.2.1 i hi
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hlag
  change S.lo + 2 * g.T ≤ shiftLag g i at hlo
  change shiftLag g i ≤ S.hi at hhi
  have hlo' : S.lo ≤ shiftLag g i := by omega
  let r : Fin (S.hi - S.lo + 1) := ⟨shiftLag g i - S.lo, by omega⟩
  have hr : S.lo + r.val = shiftLag g i := Nat.add_sub_of_le hlo'
  have hpiece : momentChain c Γ S r = shiftPiece c Γ S g i := by
    change centralPiece c Γ (S.m + (S.lo + r.val)) =
      puzzlePiece c Γ (S.m + shiftLag g i) (shiftMark c S g i)
    rw [hr]
    exact (connectedComponentIn_eq hzero).symm
  have htime : momentTime c Γ S g i = chainTime (momentChain c Γ S) r := by
    change Real.log (centralRadius c Γ (S.m + S.lo) /
      conformalRadius (shiftPiece c Γ S g i) 0) =
        Real.log (centralRadius c Γ (S.m + S.lo) /
          conformalRadius (momentChain c Γ S r) 0)
    rw [hpiece]
  rw [htime]
  exact (hinterp.2.2 r).trans hpiece

theorem momentChain_endTime : Specs.YeChenExp.CMomentDef.momentChain_endTime_type := by
  intro c Γ S h
  change Real.log (centralRadius c Γ (S.m + S.lo) /
    centralRadius c Γ (S.m + (S.lo + (S.hi - S.lo)))) =
      Real.log (centralRadius c Γ (S.m + S.lo) / centralRadius c Γ (S.m + S.hi))
  rw [Nat.add_sub_of_le h]

theorem momentLagGreen_terminal :
    Specs.YeChenExp.CMomentDef.momentLagGreen_terminal_type := by
  intro c Γ S g k
  have hout : shiftMiddleLast c Γ S g + 1 ∉ shiftMiddle c Γ S g := by
    intro hj
    have hne : (shiftMiddle c Γ S g).Nonempty := ⟨_, hj⟩
    have hmax : shiftMiddleLast c Γ S g + 1 ≤ (shiftMiddle c Γ S g).max' hne :=
      (shiftMiddle c Γ S g).le_max' _ hj
    have hlast : shiftMiddleLast c Γ S g = (shiftMiddle c Γ S g).max' hne := by
      exact dite_eq_left hne
    rw [← hlast] at hmax
    omega
  exact ite_eq_right hout

end YeChenExp
