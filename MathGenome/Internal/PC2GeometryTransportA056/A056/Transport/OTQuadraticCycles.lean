import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTQuadraticCycles
import Mathlib.Tactic.Linarith

open scoped RealInnerProductSpace
namespace A056

private theorem cycle_iff_reversed {d n : ℕ} (z : Fin (n+1) → E d × E d) :
    (∑ i, ((‖(z i).1 - (z i).2‖ ^ 2 / 2 : ℝ) : EReal) ≤
      ∑ i, ((‖(z i).1 - (z (finRotate (n+1) i)).2‖ ^ 2 / 2 : ℝ) : EReal)) ↔
    ∑ i, ⟪(z (-i)).2, (z (-(finRotate (n+1) i))).1 - (z (-i)).1⟫ ≤ 0 := by
  let r := finRotate (n+1)
  let e : Equiv.Perm (Fin (n+1)) := Equiv.neg _
  have hcross : (∑ i, ⟪(z (-i)).2, (z (-(r i))).1⟫) =
      ∑ i, ⟪(z i).1, (z (r i)).2⟫ := by
    refine Fintype.sum_equiv (r.trans e) _ _ ?_
    intro i
    change ⟪(z (-i)).2, (z (-(r i))).1⟫ = ⟪(z (-(r i))).1, (z (r (-(r i)))).2⟫
    rw [real_inner_comm]
    simp [r, finRotate_apply, neg_add_rev, add_comm, add_left_comm]
  have hdiag : (∑ i, ⟪(z (-i)).2, (z (-i)).1⟫) = ∑ i, ⟪(z i).1, (z i).2⟫ :=
    Fintype.sum_equiv e _ _ fun i => real_inner_comm _ _
  have hy := Equiv.sum_comp r (fun i => ‖(z i).2‖ ^ 2)
  simp only [← EReal.coe_finsetSum, EReal.coe_le_coe_iff, norm_sub_sq_real,
    ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, inner_sub_right]
  rw [hcross, hdiag, hy]
  constructor <;> intro h <;> linarith

theorem quadraticCycles {d : ℕ} (Γ : Set (E d × E d)) :
    CostCyclicallyMonotone (fun p => ((‖p.1 - p.2‖ ^ 2 / 2 : ℝ) : EReal)) Γ ↔
      InnerCyclicallyMonotone Γ := by
  constructor
  · intro h n z hz
    simpa only [neg_neg] using
      (cycle_iff_reversed (fun i => z (-i))).mp (h n _ fun i => hz (-i))
  · intro h n z hz
    exact (cycle_iff_reversed z).mpr (h n (fun i => z (-i)) fun i => hz (-i))

end A056
