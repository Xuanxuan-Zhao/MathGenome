import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Evidence

/-! Definition bindings for FND-04 C05. The canonical syntax and relations
are shared with downstream specifications, including their recursors. -/
namespace PC2D1.FND04.Evidence.Interface

def Ty := @PC2D1.FND04.Evidence.Ty
def Ctx := @PC2D1.FND04.Evidence.Ctx
def Ctx_empty := @PC2D1.FND04.Evidence.Ctx.empty
def Ctx_Fresh := @PC2D1.FND04.Evidence.Ctx.Fresh
def Ctx_extend := @PC2D1.FND04.Evidence.Ctx.extend
def Deduction := @PC2D1.FND04.Evidence.Deduction
def Expr := @PC2D1.FND04.Evidence.Expr
def Expr_raw := @PC2D1.FND04.Evidence.Expr.raw
def Expr_Alpha := @PC2D1.FND04.Evidence.Expr.Alpha
def Tm := @PC2D1.FND04.Evidence.Tm
def Tm_expr := @PC2D1.FND04.Evidence.Tm.expr
def HasType := @PC2D1.FND04.Evidence.HasType
def Deduction_term := @PC2D1.FND04.Evidence.Deduction.term
def Tm_Alpha := @PC2D1.FND04.Evidence.Tm.Alpha
def Deduction_Alpha := @PC2D1.FND04.Evidence.Deduction.Alpha
def EvidenceClass := @PC2D1.FND04.Evidence.EvidenceClass
def DeductionClass := @PC2D1.FND04.Evidence.DeductionClass
def Assignment := @PC2D1.FND04.Evidence.Assignment
noncomputable def Assignment_image := @PC2D1.FND04.Evidence.Assignment.image
def Substitutes := @PC2D1.FND04.Evidence.Substitutes
def Instantiates := @PC2D1.FND04.Evidence.Instantiates
def Beta := @PC2D1.FND04.Evidence.Beta
def Equiv := @PC2D1.FND04.Evidence.Equiv
def equationSetoid := @PC2D1.FND04.Evidence.equationSetoid

end PC2D1.FND04.Evidence.Interface
