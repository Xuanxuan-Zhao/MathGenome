import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

open scoped TensorProduct
open IntermediateField
namespace Specs.FND03

def tensorDomain : Prop :=
  ∀ (k A B : Type*) [Field k] [Field A] [Field B] [IsAlgClosed k]
    [Algebra k A] [Algebra k B], IsDomain (A ⊗[k] B)

/-- F = k(t), L = K(t), with the same parameter under the given embedding. -/
def constantDisjoint : Prop :=
  ∀ (k K F L R : Type*) [Field k] [Field K] [Field F] [Field L] [Field R]
    [IsAlgClosed k] [Algebra k K] [Algebra k F] [Algebra k L]
    [Algebra K L] [Algebra F L] [IsScalarTower k K L] [IsScalarTower k F L]
    [Algebra F R] [FiniteDimensional F R] (t : F),
    adjoin k {t} = ⊤ → adjoin K {algebraMap F L t} = ⊤ →
    Transcendental K (algebraMap F L t) →
    ∀ (E : Type*) [Field E] [Algebra F E] (f : R →ₐ[F] E) (g : L →ₐ[F] E),
      f.fieldRange.LinearDisjoint g.fieldRange

end Specs.FND03
