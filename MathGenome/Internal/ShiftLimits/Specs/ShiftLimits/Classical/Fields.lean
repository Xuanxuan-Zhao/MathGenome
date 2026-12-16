import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApFields
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApFrobenius
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApPolynomialEuler

open Polynomial
open scoped Polynomial BigOperators

namespace Specs.ShiftLimits.Classical.Fields

universe u v

def PolynomialDivision : Prop := Specs.OrdinaryV89.ApFields.PolynomialDivision.{u}
def PolynomialBezout : Prop := Specs.OrdinaryV89.ApFields.PolynomialBezout.{u}
def MonicFactorization : Prop := Specs.OrdinaryV89.ApFields.MonicFactorization.{u}
def PolynomialCRT : Prop := Specs.OrdinaryV89.ApFields.PolynomialCRT.{u, v}
def IrreducibleQuotient : Prop := Specs.OrdinaryV89.ApFields.IrreducibleQuotient.{u}
def FiniteSplittingField : Prop := Specs.OrdinaryV89.ApFields.FiniteSplittingField.{u}
def CommonFiniteSplittingField : Prop := Specs.OrdinaryV89.ApFields.CommonFiniteSplittingField.{u, v}
def AddPowCharacteristic : Prop := Specs.OrdinaryV89.ApFields.AddPowCharacteristic.{u}
def FiniteFieldRoots : Prop := Specs.OrdinaryV89.ApFields.FiniteFieldRoots
def FiniteFieldFrobenius : Prop := Specs.OrdinaryV89.ApFields.FiniteFieldFrobenius

def FrobeniusFactorization : Prop := Specs.OrdinaryV89.ApFrobenius.FrobeniusFactorization.{u}
def FrobeniusPeriod : Prop := Specs.OrdinaryV89.ApFrobenius.FrobeniusPeriod.{u}
def FiniteFieldNorm : Prop := Specs.OrdinaryV89.ApFrobenius.FiniteFieldNorm

def LocalFactorExpansion : Prop := Specs.OrdinaryV89.ApPolynomialEuler.LocalFactorExpansion.{u, v}
def EulerExpansion : Prop := Specs.OrdinaryV89.ApPolynomialEuler.EulerExpansion.{u, v}
def TermwiseDifferentiation : Prop := Specs.OrdinaryV89.ApPolynomialEuler.TermwiseDifferentiation.{u, v}
def EulerProductRule : Prop := Specs.OrdinaryV89.ApPolynomialEuler.EulerProductRule.{u, v}
def GeometricFactor : Prop := Specs.OrdinaryV89.ApPolynomialEuler.GeometricFactor.{u, v}

/-- A finite family, including possible zero polynomials, splits in a common
finite extension. The splitting field of the product of nonzero members suffices. -/
def CommonSplittingExtension : Prop := by
  classical
  exact ∀ {K : Type u} [Field K] {ι : Type v} [Fintype ι] (f : ι → K[X]),
    let g := ∏ i ∈ Finset.univ.filter (fun i => f i ≠ 0), f i
    Module.Finite K g.SplittingField ∧
      ∀ i, ((f i).map (algebraMap K g.SplittingField)).Splits

/-- In a field that splits the defining polynomial, its simple roots are exactly
the image of the canonical finite field. A root of an irreducible belongs to that
image exactly when its degree divides the extension degree. -/
def FiniteFieldInSplittingExtension : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime], n ≠ 0 →
    ∀ {L : Type u} [Field L] [Algebra (ZMod p) L],
      let f : (ZMod p)[X] := X ^ (p ^ n) - X
      (f.map (algebraMap (ZMod p) L)).Splits →
      ∃ e : GaloisField p n →ₐ[ZMod p] L,
        Set.range e = f.rootSet L ∧
        ∀ (P : (ZMod p)[X]) (α : L), Irreducible P → aeval α P = 0 →
          (α ∈ Set.range e ↔ P.natDegree ∣ n)

/-- An irreducible splits over the canonical finite field exactly when its
degree divides the extension degree, equivalently when it has a root there. -/
def IrreducibleSplitsInFiniteField : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime], n ≠ 0 →
    ∀ (P : (ZMod p)[X]), Irreducible P →
      (((P.map (algebraMap (ZMod p) (GaloisField p n))).Splits) ↔ P.natDegree ∣ n) ∧
      ((∃ α : GaloisField p n, aeval α P = 0) ↔ P.natDegree ∣ n)

end Specs.ShiftLimits.Classical.Fields
