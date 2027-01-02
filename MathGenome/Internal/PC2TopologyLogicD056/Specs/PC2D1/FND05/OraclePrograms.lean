import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.OracleBlocks
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C01_06

namespace PC2D1.FND05.OraclePrograms.Spec
open Oracle OracleBlocks FND04.PairData

def universal : Prop := ∃ u, ∀ e X x, phi u X (pairT e x) = phi e X x

def specialization : Prop :=
  ∃ k : ℕ → ℕ → ℕ, Primrec₂ k ∧ Computable₂ k ∧
    ∀ e a X x, phi (k e a) X x = phi e X (pairT a x)

def padding : Prop :=
  Primrec₂ C01_06.padding ∧ Computable₂ C01_06.padding ∧
  Function.Injective (Function.uncurry C01_06.padding) ∧
  ∀ e b X, phi (C01_06.padding e b) X = phi e X

def strictComposition : Prop :=
  ∃ c : ℕ → ℕ → ℕ, Primrec₂ c ∧
    ∀ e d X x, phi (c e d) X x = (phi e X x).bind (phi d X)

def substitution : Prop := OracleBlocks.Spec.substitution

def ordinary : Prop :=
  ∃ k : ℕ → ℕ, Primrec k ∧ ∀ e,
    decodeProgram (k e) = embed (Register.decodeProgram e) ∧
    ∀ a x, eval (k e) a x = Register.phi e x

def closure : Prop :=
  OracleBlocks.Spec.basic ∧ OracleBlocks.Spec.composition ∧
  OracleBlocks.Spec.recursion ∧ OracleBlocks.Spec.minimization

/-- Race the computations on (x,i) for all i. Return (i,y) for a successful branch. -/
def dovetail : Prop :=
  ∃ k : ℕ → ℕ, Primrec k ∧ ∀ e X x,
    ((phi (k e) X x).Dom ↔ ∃ i, (phi e X (pairT x i)).Dom) ∧
    ∀ z ∈ phi (k e) X x, sndT z ∈ phi e X (pairT x (fstT z))

end PC2D1.FND05.OraclePrograms.Spec
