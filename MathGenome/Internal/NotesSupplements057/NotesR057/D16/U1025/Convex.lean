import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D16.U1025.Convex
import MathGenome.Internal.NotesSupplements057.NotesR057.D16.U1025.Slopes

namespace NotesR057.D16.U1025
open Finset

theorem log_majorization_bridge : Spec.LogMajorizationBridge := by
  intro n x y hx hy ha hp g hg hn hm hc
  induction n with
  | zero => simp
  | succ n ih =>
    rcases (hx n (Nat.lt_succ_self n)).eq_or_lt with hz | hlast
    · rw [sum_range_succ, sum_range_succ, ← hz, hg]
      exact add_le_add (ih (fun i hi => hx i (Nat.lt_succ_of_lt hi))
        (fun i hi => hy i (Nat.lt_succ_of_lt hi))
        (ha.mono (Set.Iio_subset_Iio (Nat.le_succ n)))
        (fun k hk => hp k (hk.trans (Nat.le_succ n))))
        (hn _ (hy n (Nat.lt_succ_self n)))
    have px (i : ℕ) (hi : i < n + 1) : 0 < x i :=
      hlast.trans_le (ha hi (Nat.lt_succ_self n) (Nat.le_of_lt_succ hi))
    have py (i : ℕ) (hi : i < n + 1) : 0 < y i := by
      have hpos : 0 < ∏ j ∈ range (n + 1), y j :=
        (prod_pos fun j hj => px j (mem_range.mp hj)).trans_le (hp _ le_rfl)
      exact (hy i hi).lt_of_ne fun he =>
        hpos.ne' (prod_eq_zero (mem_range.mpr hi) he.symm)
    have hlog (k : ℕ) (hk : k ≤ n + 1) :
        ∑ i ∈ range k, Real.log (x i) ≤ ∑ i ∈ range k, Real.log (y i) := by
      have hxk (i : ℕ) (hi : i ∈ range k) := px i ((mem_range.mp hi).trans_le hk)
      have hyk (i : ℕ) (hi : i ∈ range k) := py i ((mem_range.mp hi).trans_le hk)
      rw [← Real.log_prod (fun i hi => (hxk i hi).ne'),
          ← Real.log_prod (fun i hi => (hyk i hi).ne')]
      exact Real.log_le_log (prod_pos hxk) (hp k hk)
    have hs := convex_sum_of_prefix_sums (n + 1) (fun i => Real.log (x i))
      (fun i => Real.log (y i))
      (fun _ hi _ hj hij => Real.log_le_log (px _ hj) (ha hi hj hij))
      hlog (fun t => g (Real.exp t)) hm hc
    exact le_trans (le_of_eq (sum_congr rfl fun i hi =>
      congrArg g (Real.exp_log (px i (mem_range.mp hi))).symm))
      (hs.trans (le_of_eq (sum_congr rfl fun i hi =>
        congrArg g (Real.exp_log (py i (mem_range.mp hi))))))

end NotesR057.D16.U1025
