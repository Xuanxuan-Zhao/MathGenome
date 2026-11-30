import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.GroupModuleSignatures
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Varieties.QuasiIdentitySemantics
import Mathlib.Data.ZMod.Basic

universe s

namespace UniversalAlgebra.QuasiIdentityCounterexampleSpec

def GroupSquareQuasiIdentityType :=
  QuasiIdentity GroupModuleSignatureSpec.groupSignatureValue.{s}

def groupSquareQuasiIdentityValue : GroupSquareQuasiIdentityType.{s} :=
  let x : Term GroupModuleSignatureSpec.groupSignatureValue.{s} (Fin 1) := .var 0
  let square : Term GroupModuleSignatureSpec.groupSignatureValue.{s} (Fin 1) :=
    .app ⟨.mul⟩ (fun _ => x)
  let unit : Term GroupModuleSignatureSpec.groupSignatureValue.{s} (Fin 1) :=
    .app ⟨.one⟩ Fin.elim0
  ⟨1, 1, fun _ => (square, unit), (x, unit)⟩

def IntSatisfiesGroupSquareQuasiIdentity : Prop :=
  QuasiIdentitySemanticsSpec.satisfiesQuasiIdentityValue
    (GroupModuleSignatureSpec.groupAlgebraValue.{0, s} (Multiplicative ℤ))
    groupSquareQuasiIdentityValue.{s}

def ZModTwoNotSatisfiesGroupSquareQuasiIdentity : Prop :=
  ¬ QuasiIdentitySemanticsSpec.satisfiesQuasiIdentityValue
    (GroupModuleSignatureSpec.groupAlgebraValue.{0, s} (Multiplicative (ZMod 2)))
    groupSquareQuasiIdentityValue.{s}

def IntToZModTwoSurjectiveHom : Prop :=
  ∃ h : Hom (GroupModuleSignatureSpec.groupAlgebraValue.{0, s} (Multiplicative ℤ))
      (GroupModuleSignatureSpec.groupAlgebraValue.{0, s} (Multiplicative (ZMod 2))),
    Function.Surjective h.toFun ∧
      ∀ z : ℤ, h.toFun (Multiplicative.ofAdd z) = Multiplicative.ofAdd (z : ZMod 2)

end UniversalAlgebra.QuasiIdentityCounterexampleSpec
