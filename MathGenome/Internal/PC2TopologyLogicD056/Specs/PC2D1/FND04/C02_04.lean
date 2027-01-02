import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C02_03

namespace PC2D1.FND04.Beta.FixedPointExpected
open PC2D1.FND04.Binding

def uniform : Prop :=
  ∃ Y : Lam, Y.raw.pointers.freeLeaves = [] ∧ ∀ f : Lam,
    ∃ x : Nat, ¬ f.raw.pointers.FV ((), x) ∧
      let D := Lam.abs x (.app f (.app (.var x) (.var x)))
      Step (.app Y f) (.app D D) ∧
      Step (.app D D) (.app f (.app D D)) ∧
      Zigzag (.app Y f) (.app f (.app Y f))

def divergence : Prop :=
  ∀ x y : Nat, x ≠ y →
    let d := Lam.abs x (.app (.var x) (.var x))
    let Ω := Lam.app d d
    let k := Lam.abs x (.var y)
    let m := Lam.app k Ω
    Step Ω Ω ∧ Step m (.var y) ∧ Normal (.var y) ∧
    (∀ n, Many m n → Normal n → n.Alpha (.var y)) ∧
    ∃ a : Nat → Lam, a 0 = Ω ∧ ∀ i,
      Step (a i) (a (i+1)) ∧ Step (.app k (a i)) (.app k (a (i+1)))

end PC2D1.FND04.Beta.FixedPointExpected
