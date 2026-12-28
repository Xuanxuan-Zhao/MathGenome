import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.PeanoArithmetic
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.PeanoComparison
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.Ring.Nat

namespace JointFoundations.FND01

universe u

theorem peanoArithmetic : Specs.JointFoundations.FND01.peanoArithmetic.{u} := by
  classical
  intro P z s hp
  obtain ⟨e, ⟨hz, hs⟩, _⟩ := peanoComparison P z s hp
  let R : CommSemiring P := e.symm.commSemiring
  let O : LinearOrder P := e.symm.linearOrder
  have ha (m n : ℕ) : e (m + n) = e m + e n := by
    change _ = e (e.symm (e m) + e.symm (e n))
    rw [e.symm_apply_apply, e.symm_apply_apply]
  have hm (m n : ℕ) : e (m * n) = e m * e n := by
    change _ = e (e.symm (e m) * e.symm (e n))
    rw [e.symm_apply_apply, e.symm_apply_apply]
  have hl (m n : ℕ) : e m ≤ e n ↔ m ≤ n := by
    change e.symm (e m) ≤ e.symm (e n) ↔ _
    rw [e.symm_apply_apply, e.symm_apply_apply]
  have hlt (m n : ℕ) : e m < e n ↔ m < n := by
    change e.symm (e m) < e.symm (e n) ↔ _
    rw [e.symm_apply_apply, e.symm_apply_apply]
  have hzero : (0 : P) = z := hz
  have hone : (1 : P) = s z := (hs 0).trans (congrArg s hz)
  have hsucc (a : P) : s a = a + 1 := by
    obtain ⟨m, rfl⟩ := e.surjective a
    exact (hs m).symm.trans (ha m 1)
  have az (a : P) : a + z = a := hzero ▸ add_zero a
  have asuc (a b : P) : a + s b = s (a + b) := by
    rw [hsucc, hsucc, add_assoc]
  have mz (a : P) : a * z = z := hzero ▸ mul_zero a
  have msuc (a b : P) : a * s b = a * b + a := by
    rw [hsucc, mul_add, mul_one]
  refine ⟨R, O, e, hz, hs, hzero, hone, ha, hm, hl, az, asuc, mz, msuc,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f fz fs
    funext a b
    obtain ⟨n, rfl⟩ := e.surjective b
    induction n with
    | zero => rw [hz, fz, az]
    | succ n ih => rw [hs, fs, asuc, ih]
  · intro g gz gs
    funext a b
    obtain ⟨n, rfl⟩ := e.surjective b
    induction n with
    | zero => rw [hz, gz, mz]
    | succ n ih => rw [hs, gs, msuc, ih]
  · intro a b c
    obtain ⟨m, rfl⟩ := e.surjective a
    obtain ⟨n, rfl⟩ := e.surjective b
    obtain ⟨k, rfl⟩ := e.surjective c
    rw [← ha, ← ha, e.injective.eq_iff, e.injective.eq_iff]
    exact Nat.add_right_cancel
  · intro a b
    obtain ⟨m, rfl⟩ := e.surjective a
    obtain ⟨n, rfl⟩ := e.surjective b
    rw [hl]
    constructor
    · intro h
      exact ⟨e (n - m), by rw [← ha, Nat.add_sub_of_le h]⟩
    · rintro ⟨c, hc⟩
      obtain ⟨k, rfl⟩ := e.surjective c
      rw [← ha] at hc
      rw [e.injective hc]
      exact Nat.le_add_right m k
  · intro a b c
    obtain ⟨m, rfl⟩ := e.surjective a
    obtain ⟨n, rfl⟩ := e.surjective b
    obtain ⟨k, rfl⟩ := e.surjective c
    rw [← ha, ← ha, hl, hl]
    exact fun h => Nat.add_le_add_right h k
  · intro a b c
    obtain ⟨m, rfl⟩ := e.surjective a
    obtain ⟨n, rfl⟩ := e.surjective b
    obtain ⟨k, rfl⟩ := e.surjective c
    rw [← hm, ← hm, hlt, hlt, ← hz, ne_eq, e.injective.eq_iff]
    exact fun hk h => Nat.mul_lt_mul_of_pos_right h (Nat.pos_of_ne_zero hk)

end JointFoundations.FND01
