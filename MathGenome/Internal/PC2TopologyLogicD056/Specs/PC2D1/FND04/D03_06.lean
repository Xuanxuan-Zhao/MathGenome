import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.IntSet
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.CircleRules
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Univalence

namespace PC2D1.FND04.TheoryT.D03_06
open Expr Syntax Judgment PathOps IntSet CircleRules IdToEquiv

def family (c : Expr) := el (ev S univ (up 1 c) (var 0))

def Expected.integerTransport : Prop :=
  IntSet.Expected.small ∧ IntSet.Expected.decidability ∧ IntSet.Expected.maps ∧
  IntSet.Expected.inverseLaws ∧
  ∀ {R Γ u}, Includes R → Provable R (valid Γ) → Provable R (tm Γ u univalence) →
  ∃ p, Provable R (tm Γ p (codePath zCode zCode)) ∧
    let c := recursor univ zCode p
    let C := family c
    Provable R (tm Γ c (arr S univ)) ∧
    Provable R (tm (S :: Γ) (ev S univ (up 1 c) (var 0)) univ) ∧
    Provable R (ty (S :: Γ) C) ∧
    Provable R (tmEq Γ (ev S univ c b) zCode univ) ∧
    Provable R (tyEq Γ (inst C [b]) Z) ∧
    ∀ {n}, Provable R (tm Γ n Z) →
      (∃ w, Provable R (tm Γ w (ident Z (tr S C b b loop n) (ev Z Z forward n)))) ∧
      (∃ w, Provable R (tm Γ w (ident Z (tr S C b b (inv S b b loop) n) (ev Z Z backward n))))

end PC2D1.FND04.TheoryT.D03_06
