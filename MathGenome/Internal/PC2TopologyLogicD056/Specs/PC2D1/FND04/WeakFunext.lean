import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Univalence

namespace PC2D1.FND04.TheoryT.WeakFunext
open Expr Syntax Judgment PathOps D03_02 IdToEquiv

def post (D X Y f : Expr) :=
  lam (arr D X) (up 1 (arr D Y))
    (comp (up 1 D) (up 1 X) (up 1 Y) (var 0) (up 1 f))

def Expected.postcomposition : Prop :=
  ∀ {Γ u D a b e}, T (tm Γ u univalence) → T (ty Γ D) →
    T (tm Γ a univ) → T (tm Γ b univ) → T (tm Γ e (equivCodes a b)) →
    Holds Γ (isEquiv (arr D (el a)) (arr D (el b))
      (post D (el a) (el b) (underlying a b e)))

def Expected.products : Prop :=
  ∀ {Γ u a b}, T (tm Γ u univalence) → T (tm Γ a univ) →
    T (tm (el a :: Γ) b univ) → Holds (el a :: Γ) (isContr (el b)) →
    Holds Γ (isContr (pi (el a) (el b)))

end PC2D1.FND04.TheoryT.WeakFunext
