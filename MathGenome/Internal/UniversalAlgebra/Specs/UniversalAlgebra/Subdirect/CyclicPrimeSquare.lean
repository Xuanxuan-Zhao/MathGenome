import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Subdirect.IntegerCongruences
import Mathlib.Data.ZMod.Basic

universe s

namespace UniversalAlgebra.CyclicPrimeSquareSpec

open GroupModuleSignatureSpec SubdirectClassificationSpec

attribute [local instance] CongruenceLatticeSpec.latticeValue

private def signature : Signature.{s} := groupSignatureValue.{s}

private def cyclicGroup (n : ℕ) :
    Algebra signature.{s} (Multiplicative (ZMod n)) :=
  groupAlgebraValue.{0, s} (Multiplicative (ZMod n))

/-- Pullback along the residue homomorphism, expressed as a subgroup of the integers. -/
def CyclicCongruenceCorrespondence : Prop :=
  ∀ n : ℕ, ∃ e : Congruence (cyclicGroup.{s} n) ≃o
      Set.Ici (AddSubgroup.zmultiples (n : ℤ)),
    ∀ (θ : Congruence (cyclicGroup.{s} n)) (a b : ℤ),
      a - b ∈ (e θ).val ↔ θ (Multiplicative.ofAdd (a : ZMod n))
        (Multiplicative.ofAdd (b : ZMod n))

/-- The three subgroups of the integers that contain the prime-square kernel. -/
def PrimeSquareInterval : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ H : AddSubgroup ℤ,
    AddSubgroup.zmultiples (↑(p ^ 2 : ℕ) : ℤ) ≤ H ↔
      H = AddSubgroup.zmultiples (↑(p ^ 2 : ℕ) : ℤ) ∨
      H = AddSubgroup.zmultiples (p : ℤ) ∨ H = ⊤

/-- The image of the multiples of p determines the unique proper nonzero congruence. -/
def PrimeSquareMonolith : Prop :=
  ∀ (p : ℕ), p.Prime →
    ∃ μ : Congruence (cyclicGroup.{s} (p ^ 2)),
      monolithValue μ ∧ μ < ⊤ ∧
      (∀ θ, θ ≠ ⊥ → θ ≠ ⊤ → θ = μ) ∧
      (∀ x y : ZMod (p ^ 2), μ (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) ↔
        x - y ∈ (AddSubgroup.zmultiples (p : ℤ)).map (Int.castAddHom (ZMod (p ^ 2))))

def PrimeSquareStrictness : Prop :=
  ∀ (p : ℕ), p.Prime →
    subdirectlyIrreducibleValue (cyclicGroup.{s} (p ^ 2)) ∧
    ¬simpleValue (cyclicGroup.{s} (p ^ 2))

end UniversalAlgebra.CyclicPrimeSquareSpec
