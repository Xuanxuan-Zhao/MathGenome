import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.CantorSurjection
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.CantorCodes

namespace PC2D1.FND04.Cantor
open Pack Ordinal

theorem surjection : Spec.surjection := by
  intro v fold inj cmp ξ
  change ξ < ε₀ → ∃ x, Term x ∧ v x = ξ
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    intro bound
    by_cases hz : ξ = 0
    · subst ξ
      have hs : Sorted [] := by simp [Sorted]
      exact ⟨payload [], (term_payload []).mpr hs, fold [] hs⟩
    have power := opow_log_le_self ω hz
    have he : log ω ξ < ξ := by
      by_contra! h
      exact bound.not_ge (epsilon_zero_le_of_omega0_opow_le
        ((opow_le_opow_right omega0_pos h).trans power))
    have hr := sub_omega0_opow_log_lt hz
    obtain ⟨a, ha, va⟩ := ih _ he (he.trans bound)
    obtain ⟨t, ht, vt⟩ := ih _ hr (hr.trans bound)
    obtain ⟨xs, rfl, hs⟩ := (terms t).mp ht
    have tail := (fold xs hs).symm.trans vt
    have sorted : Sorted (a :: xs) := by
      refine ⟨List.forall_mem_cons.mpr ⟨ha, hs.1⟩, ?_⟩
      cases xs with
      | nil => simp
      | cons b bs =>
        refine List.isChain_cons_cons.mpr ⟨?_, hs.2⟩
        have hb := hs.1 b (by simp)
        -- The first summand of the remainder is bounded by ξ.
        have hpow : ω ^ v b ≤ ξ := by
          apply le_trans _ hr.le
          rw [← tail, List.foldr_cons]
          exact le_self_add
        have hle : v b ≤ v a := by
          rw [va]
          exact (opow_le_iff_le_log one_lt_omega0 hz).mp hpow
        rcases hle.eq_or_lt with eq | lt
        · exact Or.inl (inj hb ha eq)
        · exact Or.inr ((cmp b a hb ha).mpr lt)
    refine ⟨payload (a :: xs), (term_payload _).mpr sorted, ?_⟩
    rw [fold _ sorted, List.foldr_cons, va, tail]
    exact Ordinal.add_sub_cancel_of_le power

end PC2D1.FND04.Cantor
