import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Congruences.TermConditions

universe s u

namespace UniversalAlgebra

/-- The two operation symbols of the lattice signature. -/
inductive LatticeSymbol
  | sup
  | inf

namespace MajoritySpec

def AlgebraDistributiveOfMajority : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {t : Term S (Fin 3)},
    TermConditionsSpec.majorityValue t M → TermConditionsSpec.algebraDistributiveValue M

def ClassDistributiveOfMajority : Prop :=
  ∀ {S : Signature.{s}} {K : VarietyOperatorSpec.classValue.{s, u} S},
    TermConditionsSpec.hasMajorityValue K → TermConditionsSpec.classDistributiveValue K

def SetClassDistributiveOfMajority : Prop :=
  ∀ {S : Signature.{s}} {K : SetAlgClass.{s, u} S},
    SetTermConditionsSpec.hasMajorityValue K → SetTermConditionsSpec.classDistributiveValue K

def LatticeSignatureType := Signature.{0}

def latticeSignatureValue : LatticeSignatureType :=
  ⟨LatticeSymbol, fun _ => 2⟩

def LatticeAlgebraType := ∀ (A : Type u) [Lattice A], Algebra latticeSignatureValue A

def latticeAlgebraValue : LatticeAlgebraType.{u} := fun _ _ =>
  ⟨fun
    | .sup, v => v (0 : Fin 2) ⊔ v (1 : Fin 2)
    | .inf, v => v (0 : Fin 2) ⊓ v (1 : Fin 2)⟩

def LatticeMajorityTermType := Term latticeSignatureValue (Fin 3)

def latticeMajorityTermValue : LatticeMajorityTermType :=
  .app .inf ![
    .app .inf ![
      .app .sup ![.var 0, .var 1],
      .app .sup ![.var 0, .var 2]],
    .app .sup ![.var 1, .var 2]]

def LatticeMajorityEval : Prop :=
  ∀ {A : Type u} [Lattice A] (x y z : A),
    TermSyntaxSpec.evalValue (latticeAlgebraValue A) ![x, y, z] latticeMajorityTermValue =
      ((x ⊔ y) ⊓ (x ⊔ z)) ⊓ (y ⊔ z)

def LatticeMajority : Prop :=
  ∀ (A : Type u) [Lattice A], TermConditionsSpec.majorityValue latticeMajorityTermValue
    (latticeAlgebraValue A)

def LatticeCongruenceDistributive : Prop :=
  ∀ (A : Type u) [Lattice A], TermConditionsSpec.algebraDistributiveValue (latticeAlgebraValue A)

end MajoritySpec
end UniversalAlgebra
