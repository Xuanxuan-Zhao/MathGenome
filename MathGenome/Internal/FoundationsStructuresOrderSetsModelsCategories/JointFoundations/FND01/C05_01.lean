import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.C05_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.InductiveSet
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.PeanoArithmetic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Nat.Cast.Basic

namespace JointFoundations.FND01

universe u v

theorem orderedArithmetic : Specs.JointFoundations.FND01.orderedArithmetic.{u,v} := by
  intro P z s hp
  obtain ⟨R, O, e, ez, es, hz, ho, ha, hm, hl, az, asuc, mz, msuc, _, _, hc, hd, _⟩ :=
    peanoArithmetic P z s hp
  let _ := R
  let _ := O
  let E : ℕ ≃+* P := { toEquiv := e, map_add' := ha, map_mul' := hm }
  have value (A : Type v) [CommSemiring A] (g : P →+* A) (n : ℕ) :
      g (e n) = (n : A) :=
    DFunLike.congr_fun (RingHom.eq_natCast' (g.comp E.toRingHom)) n
  refine ⟨R, O, e, ez, es, hz, ho, az, asuc, mz, msuc, hc, hd, hl, ?_, ?_⟩
  · intro A inst
    let f := (Nat.castRingHom A).comp E.symm.toRingHom
    refine ⟨f, fun n => (value A f n).trans (nsmul_one n).symm, ?_⟩
    intro g
    apply RingHom.ext
    intro a
    obtain ⟨n, rfl⟩ := e.surjective a
    exact (value A g n).trans (value A f n).symm
  · intro K field order compat f
    have h (a b : P) : f a ≤ f b ↔ a ≤ b := by
      obtain ⟨m, rfl⟩ := e.surjective a
      obtain ⟨n, rfl⟩ := e.surjective b
      rw [value K f, value K f, Nat.cast_le, hl]
    exact ⟨fun a b hab => lt_of_not_ge (fun hba => hab.not_ge ((h b a).mp hba)), h⟩

private theorem compareStrict {P : Type*} (O : LinearOrder P) (e : ℕ ≃ P)
    (hl : ∀ m n, O.le (e m) (e n) ↔ m ≤ n) (m n : ℕ) :
    O.lt (e m) (e n) ↔ m < n := by
  let _ := O
  rw [← not_le, hl, not_le]

theorem countingAgreement : Specs.JointFoundations.FND01.countingAgreement.{u} := by
  intro I hi
  obtain ⟨z, s, _, hz, hs, hp, _⟩ := Counting.model I hi
  refine ⟨z, s, hz, hs, hp, ?_⟩
  intro O e ez es hl
  have he (n : ℕ) : (e n).val = Counting.numeral n := by
    induction n with
    | zero => rw [ez]; exact hz
    | succ n ih => rw [es, hs, ih, Counting.numeral_succ]
  intro a b
  obtain ⟨m, rfl⟩ := e.surjective a
  obtain ⟨n, rfl⟩ := e.surjective b
  rw [he, he, ← Counting.numeral_order]
  exact compareStrict O e hl m n

end JointFoundations.FND01
