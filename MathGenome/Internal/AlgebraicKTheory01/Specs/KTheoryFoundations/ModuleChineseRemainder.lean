import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.RingTheory.Ideal.Operations

open scoped Pointwise

namespace Specs.KTheoryFoundations

/-- SA03: the simultaneous residue map for a finite pairwise comaximal family. -/
def moduleChineseRemainder : Prop :=
  ∀ {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Finite ι]
    (I : ι → Ideal R), Pairwise (fun i j => IsCoprime (I i) (I j)) →
    Function.Surjective (LinearMap.pi fun i => (I i • (⊤ : Submodule R M)).mkQ)

end Specs.KTheoryFoundations
