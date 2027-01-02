import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.HilbertSyntax

namespace PC2D1.FND04.HilbertSyntax.Interface

def Formula := @PC2D1.FND04.HilbertSyntax.Formula
def Formula_toFOL := @PC2D1.FND04.HilbertSyntax.Formula.toFOL
def Formula_fv := @PC2D1.FND04.HilbertSyntax.Formula.fv
def Formula_Alpha := @PC2D1.FND04.HilbertSyntax.Formula.Alpha
def Formula_conj := @PC2D1.FND04.HilbertSyntax.Formula.conj
def Formula_disj := @PC2D1.FND04.HilbertSyntax.Formula.disj
def Formula_ex := @PC2D1.FND04.HilbertSyntax.Formula.ex
def Formula_falsum := @PC2D1.FND04.HilbertSyntax.Formula.falsum
def Formula_expand := @PC2D1.FND04.HilbertSyntax.Formula.expand
def Formula_subst := @PC2D1.FND04.HilbertSyntax.Formula.subst
def Formula_inst := @PC2D1.FND04.HilbertSyntax.Formula.inst
def Sentence := @PC2D1.FND04.HilbertSyntax.Sentence
def Theory := @PC2D1.FND04.HilbertSyntax.Theory
def Pattern := @PC2D1.FND04.HilbertSyntax.Pattern
def Pattern_eval := @PC2D1.FND04.HilbertSyntax.Pattern.eval
def Pattern_fill := @PC2D1.FND04.HilbertSyntax.Pattern.fill
def HilbertTree := @PC2D1.FND04.HilbertSyntax.HilbertTree
def Derives := @PC2D1.FND04.HilbertSyntax.Derives
def Proves := @PC2D1.FND04.HilbertSyntax.Proves

end PC2D1.FND04.HilbertSyntax.Interface

namespace PC2D1.FND04.HilbertSyntax.Formula
variable {L : FirstOrder.Language}

theorem toFOL_subst (a : Formula L) (σ : Nat → FOL.Term L) :
    (a.subst σ).toFOL = a.toFOL.subst σ := by
  induction a generalizing σ <;>
    simp [subst, toFOL, FOL.Formula.neg, FOL.Formula.subst, *]

theorem toFOL_inst (a : Formula L) (x : Nat) (t : FOL.Term L) :
    (a.inst x t).toFOL = a.toFOL.inst x t :=
  toFOL_subst a (FOL.single x t)

theorem expand_toFOL (a : Formula L) : expand a.toFOL = a := by
  induction a with
  | imp a b ha hb =>
    cases b <;> simp [toFOL, FOL.Formula.neg, expand, ha] at hb ⊢ <;> simp_all
  | _ => simp [toFOL, FOL.Formula.neg, expand, *]

end PC2D1.FND04.HilbertSyntax.Formula
