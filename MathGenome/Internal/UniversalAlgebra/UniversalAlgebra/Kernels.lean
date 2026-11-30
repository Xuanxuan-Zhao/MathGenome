import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruence
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Homomorphisms

universe s u v

namespace UniversalAlgebra.Hom

variable {S : Signature.{s}} {A : Type u} {B : Type v}
  {M : Algebra S A} {N : Algebra S B}

/-- The kernel congruence relates elements with equal images under a homomorphism. -/
def ker (h : Hom M N) : Congruence M :=
  Congruence.ofSetoid (Setoid.ker (h : A → B)) (by
    intro σ a b hab
    change h (M.op σ a) = h (M.op σ b)
    simpa only [h.map_op] using congrArg (N.op σ) (funext hab))

@[simp]
theorem ker_iff (h : Hom M N) (a b : A) : h.ker a b ↔ h a = h b :=
  Iff.rfl

end UniversalAlgebra.Hom
