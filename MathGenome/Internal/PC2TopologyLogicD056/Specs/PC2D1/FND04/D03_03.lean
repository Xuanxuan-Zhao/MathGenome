import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.WeakFunext

namespace PC2D1.FND04.TheoryT.D03_03
open Expr Syntax Judgment PathOps D03_02 IdToEquiv

def Expected.funext : Prop :=
  ∀ {Γ u a b f g}, T (tm Γ u univalence) → T (tm Γ a univ) →
    T (tm (el a :: Γ) b univ) → T (tm Γ f (pi (el a) (el b))) →
    T (tm Γ g (pi (el a) (el b))) →
    Holds Γ (isEquiv (ident (pi (el a) (el b)) f g)
      (pointwise (el a) (el b) f g) (happly (el a) (el b) f g))

end PC2D1.FND04.TheoryT.D03_03
