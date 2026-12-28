import Mathlib.Order.FixedPoints

open Function (fixedPoints)

universe u

def Specs.JointFoundations.FND07.knasterTarski : Prop :=
  ∀ {L : Type u} [CompleteLattice L] (f : L →o L),
    (∀ x y : fixedPoints f, x ≤ y ↔ x.val ≤ y.val) ∧
    (∀ S : Set (fixedPoints f), IsLUB S (sSup S) ∧ IsGLB S (sInf S)) ∧
    f.lfp = sInf {x : L | f x ≤ x} ∧
    f.gfp = sSup {x : L | x ≤ f x} ∧
    IsLeast (fixedPoints f) f.lfp ∧
    IsGreatest (fixedPoints f) f.gfp
