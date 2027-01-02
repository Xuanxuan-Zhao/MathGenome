import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.IdToEquiv

namespace PC2D1.FND04.TheoryT.Univalence
open Expr Syntax Judgment PathOps D03_02 IdToEquiv

def atCodes (a b : Expr) :=
  isEquiv (codePath a b) (equivCodes a b) (idtoeqv a b)

def atFirst (a : Expr) := pi univ (atCodes (up 1 a) (var 0))

def specialize (u a b : Expr) :=
  app univ (atCodes (up 1 a) (var 0)) (app univ (atFirst (var 0)) u a) b

def fiberCenter (u a b e : Expr) :=
  let P := codePath a b
  let E := equivCodes a b
  let f := idtoeqv a b
  let F := fiberTy P E f e
  fst F (contractions F) (app E (over P E f) (specialize u a b) e)

def ua (u a b e : Expr) :=
  fst (codePath a b) (fib (codePath a b) (equivCodes a b) (idtoeqv a b) e)
    (fiberCenter u a b e)

def uaPath (u a b e : Expr) :=
  snd (codePath a b) (fib (codePath a b) (equivCodes a b) (idtoeqv a b) e)
    (fiberCenter u a b e)

def Expected.construction : Prop :=
  ∀ {Γ u a b}, T (tm Γ u univalence) → T (tm Γ a univ) → T (tm Γ b univ) →
    T (tm Γ (specialize u a b) (atCodes a b)) ∧
    ∀ {e}, T (tm Γ e (equivCodes a b)) →
      T (tm Γ (ua u a b e) (codePath a b)) ∧
      T (tm Γ (uaPath u a b e) (ident (equivCodes a b) (image a b (ua u a b e)) e))

end PC2D1.FND04.TheoryT.Univalence
