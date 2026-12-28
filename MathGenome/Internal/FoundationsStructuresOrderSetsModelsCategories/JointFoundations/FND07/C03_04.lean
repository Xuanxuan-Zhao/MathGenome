import Mathlib.Order.FixedPoints

open Function (fixedPoints)

universe u

theorem JointFoundations.FND07.knasterTarski {L : Type u} [CompleteLattice L] (f : L →o L) :
    (∀ x y : fixedPoints f, x ≤ y ↔ x.val ≤ y.val) ∧
    (∀ S : Set (fixedPoints f), IsLUB S (sSup S) ∧ IsGLB S (sInf S)) ∧
    f.lfp = sInf {x : L | f x ≤ x} ∧
    f.gfp = sSup {x : L | x ≤ f x} ∧
    IsLeast (fixedPoints f) f.lfp ∧
    IsGreatest (fixedPoints f) f.gfp :=
  ⟨fun _ _ => Iff.rfl, fun S => ⟨isLUB_sSup S, isGLB_sInf S⟩,
    rfl, rfl, f.isLeast_lfp, f.isGreatest_gfp⟩
