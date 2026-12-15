import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

open Polynomial
open scoped Polynomial BigOperators

namespace Specs.OrdinaryV89.ApFields

universe u v

def PolynomialDivision : Prop :=
  ∀ {K : Type u} [Field K] (f g : K[X]), g ≠ 0 →
    ∃! qr : K[X] × K[X], f = g * qr.1 + qr.2 ∧ qr.2.degree < g.degree

def PolynomialBezout : Prop :=
  ∀ {K : Type u} [Field K] (f g : K[X]),
    ∃ d a b : K[X], d = a * f + b * g ∧ d ∣ f ∧ d ∣ g ∧
      ∀ c : K[X], c ∣ f → c ∣ g → c ∣ d

def MonicFactorization : Prop :=
  ∀ {K : Type u} [Field K] (f : K[X]), f.Monic →
    ∃! factors : Multiset K[X],
      factors.prod = f ∧ ∀ g ∈ factors, g.Monic ∧ Irreducible g

def PolynomialCRT : Prop :=
  ∀ {K : Type u} [Field K] {ι : Type v} [Fintype ι] (f : ι → K[X]),
    Pairwise (fun i j => IsCoprime (f i) (f j)) →
    ∃ e : (K[X] ⧸ Ideal.span {∏ i, f i}) ≃+* (∀ i, K[X] ⧸ Ideal.span {f i}),
      ∀ (g : K[X]) (i : ι), e (Ideal.Quotient.mk _ g) i = Ideal.Quotient.mk _ g

def IrreducibleQuotient : Prop :=
  ∀ {K : Type u} [Field K] (f : K[X]), Irreducible f →
    IsField (AdjoinRoot f) ∧ aeval (AdjoinRoot.root f) f = 0

def FiniteSplittingField : Prop :=
  ∀ {K : Type u} [Field K] (f : K[X]),
    Module.Finite K f.SplittingField ∧ IsSplittingField K f.SplittingField f

def CommonFiniteSplittingField : Prop :=
  ∀ {K : Type u} [Field K] {ι : Type v} [Fintype ι] (f : ι → K[X]),
    (∀ i, f i ≠ 0) →
    let g := ∏ i, f i
    Module.Finite K g.SplittingField ∧ IsSplittingField K g.SplittingField g ∧
      ∀ i, ((f i).map (algebraMap K g.SplittingField)).Splits

def AddPowCharacteristic : Prop :=
  ∀ {K : Type u} [CommRing K] (p : ℕ) [Fact p.Prime] [CharP K p] (x y : K),
    (x + y) ^ p = x ^ p + y ^ p

def FiniteFieldRoots : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime], n ≠ 0 →
    let f : (ZMod p)[X] := X ^ (p ^ n) - X
    f.derivative = -1 ∧ f.Separable ∧
      f.rootSet (GaloisField p n) = Set.univ ∧ Nat.card (GaloisField p n) = p ^ n

def FiniteFieldFrobenius : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime], n ≠ 0 →
    ∃ φ : GaloisField p n ≃ₐ[ZMod p] GaloisField p n,
      (∀ x, φ x = x ^ p) ∧
      ∀ x, φ x = x ↔ ∃ a : ZMod p, algebraMap (ZMod p) (GaloisField p n) a = x

end Specs.OrdinaryV89.ApFields
