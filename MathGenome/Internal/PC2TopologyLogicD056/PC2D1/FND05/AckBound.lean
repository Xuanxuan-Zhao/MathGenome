import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.AckBound
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.PR

namespace PC2D1.FND05

private def coord : ℕ → ℕ → ℕ
  | 0, k => k.unpair.1
  | i+1, k => coord i k.unpair.2

private theorem coordPR (i : ℕ) : Primrec (coord i) := by
  induction i with
  | zero => exact Primrec.nat_iff.mpr .left
  | succ i ih => exact ih.comp (Primrec.nat_iff.mpr .right)

/-- One level of pairing costs at most four rows, uniformly in the starting row. -/
private theorem tupleCode {n M : ℕ} (x : Fin n → ℕ) (hx : ∀ i, x i ≤ M) :
    ∃ k : ℕ, (∀ i : Fin n, coord i.val k = x i) ∧
      ∀ m : ℕ, ack m k ≤ ack (m + 4*n) M := by
  induction n with
  | zero =>
    exact ⟨0, fun i => Fin.elim0 i, fun m => ack_le_ack (by omega) (Nat.zero_le _)⟩
  | succ n ih =>
    obtain ⟨k, hk, hb⟩ := ih (fun i => x i.succ) (fun i => hx i.succ)
    refine ⟨Nat.pair (x 0) k, ?_, fun m => ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [coord]
      · simpa [coord] using hk j
    · refine (ack_pair_lt m (x 0) k).le.trans ?_
      rw [max_ack_right]
      apply max_le
      · exact ack_le_ack (by omega) (hx 0)
      · exact (hb (m+4)).trans (ack_mono_left M (by omega))

theorem ackBound : Spec.ackBound := by
  intro n s
  let decode := fun k : ℕ => fun i : Fin n => coord i.val k
  have hd : Primrec decode := by
    apply Primrec.fin_curry.mpr
    exact (Primrec.fin_curry₁.mpr (fun i : Fin n => coordPR i.val)).swap
  obtain ⟨m, hm⟩ := exists_lt_ack_of_nat_primrec
    (Primrec.nat_iff.mp (s.evalPR.comp hd))
  refine ⟨max 2 (m + 4*n), 1, le_max_left _ _, le_rfl, fun x => ?_⟩
  let M := max 2 (Finset.univ.sup x)
  have hx : ∀ i, x i ≤ M := fun i =>
    (Finset.le_sup (f := x) (Finset.mem_univ i)).trans (le_max_right _ _)
  obtain ⟨k, hk, hb⟩ := tupleCode x hx
  have h : s.eval (decode k) < ack m k := hm k
  rw [show decode k = x from funext hk] at h
  exact (h.le.trans (hb m)).trans (ack_mono_left M (le_max_right _ _))

end PC2D1.FND05
