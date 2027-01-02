import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.LoopDecode

namespace PC2D1.FND04.TheoryT.D03_07
open Expr Syntax Judgment PathOps IntSet CircleRules D03_06 LoopDecode

open IdToEquiv (univalence codePath)

def iterateZ (f m n : Expr) := natRec Z m (ev Z Z f (var 0)) n
/-- Iterate successor n times on P n, predecessor n+1 times on M n. -/
def plusZ (m n : Expr) :=
  cases nat nat Z (iterateZ forward (up 1 m) (var 0))
    (iterateZ backward (ev Z Z backward (up 1 m)) (var 0)) n

def encoder (c x : Expr) := lam (pathsTo x) (up 1 (fiber c x))
  (enc (up 1 c) (up 1 x) (var 0))

def loopLaw (c : Expr) :=
  let e := enc (up 1 (up 1 c)) b
  pi loops (pi loops (ident Z (e (append (var 1) (var 0))) (plusZ (e (var 1)) (e (var 0)))))

/-- The equivalence is given by its map and the dependent family of
contractible-fiber witnesses for that very map. -/
def Expected.encoding : Prop := ∀ {R Γ u}, Includes R → Provable R (valid Γ) →
  Provable R (tm Γ u univalence) →
  ∃ r, Provable R (tm Γ r (codePath zCode zCode)) ∧
    let c := recursor univ zCode r
    Provable R (tm Γ c (arr S univ)) ∧ Provable R (tmEq Γ (ev S univ c b) zCode univ) ∧
    Provable R (tyEq Γ (fiber c b) Z) ∧
    (∀ {n}, Provable R (tm Γ n Z) →
      ∃ w, Provable R (tm Γ w (ident Z (tr S (family c) b b loop n) (ev Z Z forward n)))) ∧
    Provable R (tm Γ (lam S (arr (pathsTo (var 0)) (fiber (up 1 c) (var 0)))
      (encoder (up 1 c) (var 0))) (pi S (arr (pathsTo (var 0)) (fiber (up 1 c) (var 0))))) ∧
    (∃ w, Provable R (tm Γ w (pi S
      (D03_02.isEquiv (pathsTo (var 0)) (fiber (up 1 c) (var 0)) (encoder (up 1 c) (var 0)))))) ∧
    (∀ {x p}, Provable R (tm Γ x S) → Provable R (tm Γ p (pathsTo x)) →
      Provable R (tmEq Γ (ev (pathsTo x) (fiber c x) (encoder c x) p) (enc c x p) (fiber c x))) ∧
    (∃ w, Provable R (tm Γ w (loopLaw c))) ∧
    ∀ {p q}, Provable R (tm Γ p loops) → Provable R (tm Γ q loops) →
      Provable R (tm Γ (plusZ (enc c b p) (enc c b q)) Z) ∧
      ∃ w, Provable R (tm Γ w (ident Z (enc c b (append p q)) (plusZ (enc c b p) (enc c b q))))
end PC2D1.FND04.TheoryT.D03_07
