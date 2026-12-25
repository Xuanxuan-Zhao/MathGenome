import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_03_Presentation
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C03_05_Standard
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C02_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_02
import Mathlib.RingTheory.AdjoinRoot

namespace Specs.GEO02.D02_03.FibreRadical

open _root_.JointGeometry _root_.JointGeometry.Normalization
open _root_.JointGeometry.Specs.TraceNilradical
open Specs.GEO02.Division
open scoped Polynomial

universe u v w

/-- Reduction modulo a nonzero base polynomial in a tower of finite modules.
The monic plane presentation supplies the first module-finiteness instance. -/
def finiteFibre : Prop :=
  ∀ (A : Type u) (B : Type v) [CommRing A] [CommRing B]
    [Algebra ℚ[X] A] [Algebra A B] [Algebra ℚ[X] B] [Algebra ℚ B]
    [IsScalarTower ℚ[X] A B] [IsScalarTower ℚ ℚ[X] B]
    [Module.Finite ℚ[X] A] [Module.Finite A B] (a : ℚ[X]), a ≠ 0 →
    FiniteDimensional ℚ (B ⧸ Ideal.span {algebraMap ℚ[X] B a})

/-- Coded multiplication in the basis indexed by the listed standard exponents. -/
structure MultiplicationData (E : EffectiveField ℚ) (n : ℕ) where
  size : ℕ
  exponents : Fin size → Exponent n
  table : Table E size

def MultiplicationData.Correct {E : EffectiveField ℚ} {n : ℕ}
    (D : MultiplicationData E n) (m : MonomialOrder.{0,w} (Fin n))
    (I : Ideal (MvPolynomial (Fin n) ℚ)) : Prop :=
  Function.Injective D.exponents ∧
  (∀ a : Exponent n, a ∈ Set.range D.exponents ↔
    a.toFinsupp ∈ Specs.JointGeometry.Groebner.standardExponentsValue m I) ∧
  ∃ b : Module.Basis (Fin D.size) ℚ (MvPolynomial (Fin n) ℚ ⧸ I),
    (∀ i, b i = Ideal.Quotient.mk I (MvPolynomial.monomial (D.exponents i).toFinsupp 1)) ∧
    ∀ i j l, _root_.JointGeometry.GEO02.IncrementalLinear.value (D.table i j l) =
      b.repr (b i * b j) l

/-- Starting from finite generators, compute the standard-monomial multiplication
table of a finite-dimensional quotient. This includes the empty table. -/
def multiplicationType :=
  ∀ {n : ℕ} {E : EffectiveField ℚ} {m : MonomialOrder.{0,w} (Fin n)}
    (c : Comparison m) (F : List (Stored E c.toStorageOrder)),
    let I := Ideal.span {p | p ∈ F.map (denote (E := E))}
    FiniteDimensional ℚ (MvPolynomial (Fin n) ℚ ⧸ I) →
      {D : MultiplicationData E n // D.Correct m I}

/-- Lift a vector in the standard basis to the same linear combination of
monomials in the presenting ring. -/
def liftVector {E : EffectiveField ℚ} {n : ℕ} (D : MultiplicationData E n)
    (v : Vector (_root_.JointGeometry.GEO02.IncrementalLinear.Code E) D.size) :
    PolynomialCode :=
  List.ofFn fun i : Fin D.size => (List.ofFn (D.exponents i), (v[i]).val)

/-- The ideal obtained by lifting the computed trace-kernel basis and adjoining
the given representative of the test element in the current presentation. -/
def radicalFromRepresentativeType :=
  ∀ {A : Type u} [CommRing A] [Algebra ℚ A] {K : Type v} [Field K]
    [Algebra A K] [Algebra ℚ K] {E : EffectiveField ℚ}
    (P : BasePresentation E.toScalarCoding A) (Q : EmbeddedPresentation)
    {m : MonomialOrder.{0,w} (Fin Q.presentation.1)} (c : Comparison m)
    (a : A) (r : PolynomialCode),
    Q.Valid K P → r.Valid E.toScalarCoding Q.presentation.1 →
    (Q.evalCode K P r : K) = algebraMap A K a →
    FiniteDimensional ℚ ((Q.image K P) ⧸ Ideal.span {Q.evalCode K P r}) →
    {gs : List PolynomialCode // Q.RadicalGenerators K P a gs}

def multiplication : Prop := Nonempty multiplicationType.{w}

def radicalFromRepresentative : Prop := Nonempty radicalFromRepresentativeType.{u,v,w}

/-- Compute the radical for an intermediate presentation using the test element
given in the original presentation and known to be a nonzero base polynomial. -/
def planeFibreRadicalType :=
  ∀ {A : Type u} [CommRing A] [IsDomain A] [Algebra ℚ A] [Algebra ℚ[X] A]
    [IsScalarTower ℚ ℚ[X] A] [Module.Finite ℚ[X] A]
    {K : Type v} [Field K] [Algebra A K] [Algebra ℚ K]
    [IsFractionRing A K] [IsScalarTower ℚ A K] {E : EffectiveField ℚ}
    (P : BasePresentation E.toScalarCoding A) (Q : EmbeddedPresentation)
    {m₀ : MonomialOrder.{0,w} (Fin P.code.1)} (_c₀ : Comparison m₀)
    {m : MonomialOrder.{0,w} (Fin Q.presentation.1)} (_c : Comparison m)
    (a : ℚ[X]) (r₀ : PolynomialCode), a ≠ 0 →
    r₀.Valid E.toScalarCoding P.code.1 →
    P.evalCode r₀ = algebraMap ℚ[X] A a →
    Q.Intermediate K P →
    {gs : List PolynomialCode // Q.RadicalGenerators K P (algebraMap ℚ[X] A a) gs}

def planeFibreRadical : Prop := Nonempty planeFibreRadicalType.{u,v,w}

end Specs.GEO02.D02_03.FibreRadical
