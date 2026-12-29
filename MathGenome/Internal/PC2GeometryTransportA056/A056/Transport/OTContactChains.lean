import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTContactChains
import Mathlib.Tactic.Linarith

namespace A056.OTContactChains
universe u v
variable {X : Type u} {Y : Type v} {Γ : Set (X × Y)}
  {c : X × Y → ℝ} {a : Γ}

private theorem candidate {n : ℕ} (z : Fin (n+1) → Γ) (hz : z (Fin.last n) = a)
    (x : X) : potential c a x ≤ (value c z x : EReal) :=
  iInf_le_of_le n <| iInf_le_of_le z <| iInf_le_of_le hz le_rfl

theorem potential_upper (c : X × Y → ℝ) (a : Γ) (x : X) :
    potential c a x ≤ ((c (x,a.val.2) - c a.val : ℝ) : EReal) := by
  simpa [value] using candidate (c := c) (n := 0) (fun _ => a) rfl x

theorem at_anchor (hm : CostCyclicallyMonotone (fun p => (c p : EReal)) Γ)
    (a : Γ) : potential c a a.val.1 = 0 := by
  apply le_antisymm
  · simpa using potential_upper c a a.val.1
  refine le_iInf fun n => le_iInf fun z => le_iInf fun hz => ?_
  have h := hm n (fun i => (z i).val) (fun i => (z i).property)
  dsimp only at h
  rw [← EReal.coe_finsetSum, ← EReal.coe_finsetSum, EReal.coe_le_coe_iff,
    Fin.sum_univ_castSucc (fun i => c ((z i).val.1, (z (finRotate (n+1) i)).val.2)),
    finRotate_last, hz] at h
  have rot (i : Fin n) : finRotate (n+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
  simp only [rot] at h
  exact EReal.coe_nonneg.mpr (sub_nonneg.mpr h)

private theorem prepend {n : ℕ} (z : Fin (n+1) → Γ) (p : Γ) (x : X) :
    value c (Fin.cons p z : Fin (n+2) → Γ) x =
      value c z p.val.1 + c (x,p.val.2) - c p.val := by
  unfold value
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun i => c ((Fin.cons p z : Fin (n+2) → Γ) i).val)]
  simp only [Fin.castSucc_zero, ← Fin.succ_castSucc, Fin.cons_zero, Fin.cons_succ]
  linarith

theorem potential_lower (p : Γ) (x : X) (t : ℝ) (ht : potential c a x = t) :
    ((c p.val + t - c (x,p.val.2) : ℝ) : EReal) ≤ potential c a p.val.1 := by
  refine le_iInf fun n => le_iInf fun z => le_iInf fun hz => ?_
  have last : (Fin.cons p z : Fin (n+2) → Γ) (Fin.last (n+1)) = a := by
    change (Fin.cons p z : Fin (n+2) → Γ) (Fin.last n).succ = a
    rw [Fin.cons_succ, hz]
  have h := candidate (c := c) _ last x
  rw [ht, prepend, EReal.coe_le_coe_iff] at h
  apply EReal.coe_le_coe_iff.mpr
  linarith

private theorem transform_upper {f : X → EReal} (c : X × Y → ℝ) (x : X) (r : ℝ)
    (h : f x = r) (y : Y) : transform c f y ≤ ((c (x,y) - r : ℝ) : EReal) :=
  iInf_le_of_le x <| iInf_le_of_le r <| iInf_le_of_le h le_rfl

theorem contact : contactType.{u,v} := by
  intro X Y _ _ c Γ hc hm a
  have ha := at_anchor hm a
  have ha' : potential c a a.val.1 = ((0 : ℝ) : EReal) := by simpa using ha
  refine ⟨?_, ?_, ha, potential_upper c a, ?_, ?_, ?_⟩
  · unfold potential
    refine upperSemicontinuous_iInf fun n => upperSemicontinuous_iInf fun z =>
      upperSemicontinuous_iInf fun _ => ?_
    unfold value
    apply Continuous.upperSemicontinuous
    apply EReal.continuous_coe_iff.mpr
    exact (continuous_const.add (hc.comp (continuous_id.prodMk continuous_const))).sub
      continuous_const
  · unfold transform
    refine upperSemicontinuous_iInf fun x => upperSemicontinuous_iInf fun r =>
      upperSemicontinuous_iInf fun _ => ?_
    apply Continuous.upperSemicontinuous
    apply EReal.continuous_coe_iff.mpr
    exact (hc.comp (continuous_const.prodMk continuous_id)).sub continuous_const
  · intro y
    simpa using transform_upper c _ _ ha' y
  · intro x y r s hr hs
    have h := transform_upper c x r hr y
    rw [hs, EReal.coe_le_coe_iff] at h
    linarith
  · intro p hp
    have lo := potential_lower (⟨p,hp⟩ : Γ) _ _ ha'
    have hi := potential_upper c a p.1
    let r := (potential c a p.1).toReal
    have hr : potential c a p.1 = (r : EReal) :=
      (EReal.coe_toReal (lt_of_le_of_lt hi (EReal.coe_lt_top _)).ne
        (lt_of_lt_of_le (EReal.bot_lt_coe _) lo).ne').symm
    refine ⟨r, c p - r, hr, le_antisymm (transform_upper c _ _ hr _) ?_, by linarith⟩
    refine le_iInf fun x => le_iInf fun t => le_iInf fun ht => ?_
    have h := potential_lower (⟨p,hp⟩ : Γ) x t ht
    dsimp only at h
    rw [hr, EReal.coe_le_coe_iff] at h
    apply EReal.coe_le_coe_iff.mpr
    linarith

end A056.OTContactChains
