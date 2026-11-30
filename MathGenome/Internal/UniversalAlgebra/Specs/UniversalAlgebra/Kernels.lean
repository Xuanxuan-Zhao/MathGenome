import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Congruence
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Homomorphisms

universe s u v

namespace UniversalAlgebra.KernelSpec

set_option linter.checkUnivs false in
def KernelType :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v}
    {M : Algebra S A} {N : Algebra S B}, Hom M N → Congruence M

def kernelValue : KernelType.{s, u, v} := fun {S A B M N} h =>
  { toSetoid :=
      { r := fun a b => h a = h b
        iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ }
    compatible := fun σ a b hab => by
      change h.toFun (M.op σ a) = h.toFun (M.op σ b)
      have images : (fun i => h.toFun (a i)) = (fun i => h.toFun (b i)) :=
        funext hab
      rw [h.map_op' σ a, h.map_op' σ b, images] }

def KernelIff : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v}
    {M : Algebra S A} {N : Algebra S B} (h : Hom M N) (a b : A),
    kernelValue h a b ↔ h a = h b

end UniversalAlgebra.KernelSpec
