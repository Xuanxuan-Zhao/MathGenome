import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Binding

/-! Public definition bindings. The shared inductives and recursive
operations live in the independent specification so downstream Specs
can refer directly to their constructors and equations. -/
namespace PC2D1.FND04.Binding.Interface

def Raw := @PC2D1.FND04.Binding.Raw
def Ptr := @PC2D1.FND04.Binding.Ptr
def Assignment := @PC2D1.FND04.Binding.Assignment
def Lam := @PC2D1.FND04.Binding.Lam
def Lam_raw := @PC2D1.FND04.Binding.Lam.raw
def Lam_Alpha := @PC2D1.FND04.Binding.Lam.Alpha
def Raw_erase := @PC2D1.FND04.Binding.Raw.erase
def Raw_pointers := @PC2D1.FND04.Binding.Raw.pointers
def Raw_Alpha := @PC2D1.FND04.Binding.Raw.Alpha
def Ptr_Scoped := @PC2D1.FND04.Binding.Ptr.Scoped
def Ptr_freeLeaves := @PC2D1.FND04.Binding.Ptr.freeLeaves
def Ptr_FV := @PC2D1.FND04.Binding.Ptr.FV
def Ptr_readback := @PC2D1.FND04.Binding.Ptr.readback
def Ptr_realize := @PC2D1.FND04.Binding.Ptr.realize
def Raw_freshen := @PC2D1.FND04.Binding.Raw.freshen
def Assignment_identity := @PC2D1.FND04.Binding.Assignment.identity
def Assignment_single := @PC2D1.FND04.Binding.Assignment.single
def Ptr_graft := @PC2D1.FND04.Binding.Ptr.graft
def Ptr_subst := @PC2D1.FND04.Binding.Ptr.subst
def Raw_subst := @PC2D1.FND04.Binding.Raw.subst

end PC2D1.FND04.Binding.Interface
