import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D12.U239.Main
import Mathlib.Analysis.Complex.SqrtDeriv

open Metric D12Complex D12Complex.NodeExample

namespace NotesR057.D12.U239

/-- R057-D12-239. Translate to the disk about one to use the principal root. -/
theorem unitDiskBranches : unitDiskBranchesType := by
  let s : ℂ → ℂ := fun z => Complex.sqrt (1 + z)
  have slit : ∀ z ∈ ball (0 : ℂ) 1, 1 + z ∈ Complex.slitPlane :=
    fun _ hz => Complex.mem_slitPlane_of_norm_lt_one (mem_ball_zero_iff.mp hz)
  have hs : HolomorphicOn (ball 0 1) s := by
    refine ⟨isOpen_ball, fun z hz => ?_⟩
    exact (Complex.differentiableAt_sqrt (slit z hz)).comp z
      (differentiableAt_id.const_add 1)
  have root (z : ℂ) : s z ^ 2 = 1 + z := Complex.cpow_ofNat_inv_pow _ 2
  have hn : ∀ z ∈ ball (0 : ℂ) 1, s z ≠ 0 := by
    intro z hz h
    apply Complex.slitPlane_ne_zero (slit z hz)
    exact (root z).symm.trans (by simp [h])
  have meet : ∀ x ∈ ball (0 : ℂ) 1, x * s x = -(x * s x) ↔ x = 0 := by
    intro x hx
    constructor
    · intro h
      have hzero : (2 : ℂ) * (x * s x) = 0 := by
        rw [two_mul, ← eq_neg_iff_add_eq_zero]
        exact h
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left two_ne_zero)).resolve_right
        (hn x hx)
    · rintro rfl
      simp
  refine ⟨s, hs, by simp [s], fun z hz => ⟨root z, hn z hz⟩,
    ⟨isOpen_ball, fun z hz => differentiableAt_id.mul (hs.2 z hz)⟩,
    ⟨isOpen_ball, fun z hz => (differentiableAt_id.mul (hs.2 z hz)).neg⟩,
    ?_, meet, ?_, branch_parameter 1 s hs⟩
  · intro x _ y
    change y ^ 2 = x ^ 2 * (x + 1) ↔ _
    rw [add_comm x, ← root x, ← mul_pow, sq_eq_sq_iff_eq_or_eq_neg]
  · ext ⟨x, y⟩
    simp only [graph, Set.mem_inter_iff, Set.mem_ofPred_eq, one_mul, neg_mul,
      Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx, rfl⟩, _, h⟩
      obtain rfl := (meet x hx).mp h
      simp
    · rintro ⟨rfl, rfl⟩
      simp

end NotesR057.D12.U239
