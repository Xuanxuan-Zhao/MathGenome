import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_05_Divisors
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_04_Charts
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C05_05
import Mathlib.RingTheory.AdjoinRoot

noncomputable section

open AlgebraicGeometry
open scoped AlgebraicGeometry

namespace Specs.JointGeometry.PlaneCurveLines

open PlaneCurve
attribute [local instance] MvPolynomial.gradedAlgebra
open PlaneCurveCharts (chartPolynomials)
open Specs.SchemeFoundations.ProjectiveDehomogenization (dehomogenize)
open Specs.GEO02.RationalFactorization (RationalCode rationalPolynomial Correct)

/-- A rational line, solving for coordinate 2 in the specified coordinate order. -/
structure Line where
  order : Equiv.Perm (Fin 3)
  a : ℚ
  b : ℚ

/-- The homogeneous linear equation of the line. -/
def Line.form (L : Line) : MvPolynomial (Fin 3) ℚ :=
  MvPolynomial.X (L.order 2) -
    MvPolynomial.C L.a * MvPolynomial.X (L.order 0) -
    MvPolynomial.C L.b * MvPolynomial.X (L.order 1)

/-- The homogeneous coordinates of the parametrization at [s:t]. -/
def Line.param {R : Type*} [CommRing R] [Algebra ℚ R] (L : Line) (s t : R)
    (i : Fin 3) : R :=
  if i = L.order 0 then s else if i = L.order 1 then t else
    algebraMap ℚ R L.a * s + algebraMap ℚ R L.b * t

def restriction (C : Data ℚ) (L : Line) : Polynomial ℚ :=
  MvPolynomial.aeval (L.param 1 Polynomial.X) C.equation.val

def otherRestriction (C : Data ℚ) (L : Line) : Polynomial ℚ :=
  MvPolynomial.aeval (L.param Polynomial.X 1) C.equation.val

def infinityOrder (C : Data ℚ) (L : Line) : ℕ :=
  C.degree - (restriction C L).natDegree

/-- The local representative of the line section in the coordinate frame X_i. -/
def lineFunction (C : Data ℚ) [IsIntegral (scheme C)] (L : Line)
    (i : Fin 3) (P : ClosedPoint C) (hi : P.val ∈ standardOpen C i) : functionField C :=
  letI : Nonempty (standardOpen C i) := ⟨⟨P.val, hi⟩⟩
  (scheme C).germToFunctionField (standardOpen C i)
    (chartPolynomials C i (dehomogenize ℚ i L.form))

/-- A finite entry has the residue presentation ℚ[t]/(g).
The entry with no polynomial denotes the rational point at infinity. -/
abbrev PointCode := Option RationalCode

def pointRing (p : PointCode) : Type :=
  match p with
  | none => ℚ
  | some g => AdjoinRoot (rationalPolynomial g)

instance (p : PointCode) : CommRing (pointRing p) := by
  cases p <;> unfold pointRing <;> infer_instance

instance (p : PointCode) : Algebra ℚ (pointRing p) := by
  cases p <;> unfold pointRing <;> infer_instance

def pointCoordinates (L : Line) (p : PointCode) : Fin 3 → pointRing p :=
  match p with
  | none => L.param (R := ℚ) 0 1
  | some g => L.param (R := AdjoinRoot (rationalPolynomial g)) 1 (AdjoinRoot.root _)

/-- Homogeneous equations identify the closed point independently of its chart. -/
def Represents (C : Data ℚ) (L : Line) (p : PointCode) (P : ClosedPoint C) : Prop :=
  ∀ (m : ℕ) (f : MvPolynomial (Fin 3) ℚ), f.IsHomogeneous m →
    (f ∈ (inclusion C P.val).asHomogeneousIdeal ↔
      MvPolynomial.aeval (pointCoordinates L p) f = 0)

abbrev Entry := PointCode × ℕ

def entries (C : Data ℚ) (L : Line) (factors : List (RationalCode × ℕ)) : List Entry :=
  factors.map (fun (g, m) => (some g, m)) ++
    (if infinityOrder C L = 0 then [] else [(none, infinityOrder C L)])

def RestrictionNonzero : Prop :=
  ∀ (C : Data ℚ), IsGeometricallyIntegral C → 2 ≤ C.degree →
    ∀ L : Line, restriction C L ≠ 0

def InfinityMultiplicity : Prop :=
  ∀ (C : Data ℚ) (L : Line), restriction C L ≠ 0 →
    multiplicity Polynomial.X (otherRestriction C L) = infinityOrder C L

/-- Codes for factors, the scalar, and the missing degree, computed from a finite input. -/
abbrev FactorLineType :=
  (C : Data ℚ) → (L : Line) → restriction C L ≠ 0 →
    Specs.GEO02.RationalFactorization.Output × List Entry

def FactorLineCorrect (run : FactorLineType) : Prop :=
  ∀ C L h, Correct (restriction C L) (run C L h).1 ∧
    (run C L h).2 = entries C L (run C L h).1.2

/-- The computed points have exactly the stated residue fields and homogeneous coordinates.
Every closed point on the line occurs in the list. -/
def LineSupport : Prop :=
  ∀ (C : Data ℚ) (L : Line) (out : Specs.GEO02.RationalFactorization.Output),
    restriction C L ≠ 0 → Correct (restriction C L) out →
    (∀ p ∈ entries C L out.2,
      ∃ (P : ClosedPoint C) (e : pointRing p.1 ≃+* residueField C P),
        Represents C L p.1 P ∧
        e.toRingHom.comp (algebraMap ℚ (pointRing p.1)) = residueScalars C P ∧
        ∀ Q, Represents C L p.1 Q → Q = P) ∧
    ∀ P : ClosedPoint C, L.form ∈ (inclusion C P.val).asHomogeneousIdeal ↔
      ∃ p ∈ entries C L out.2, Represents C L p.1 P

/-- The multiplicities computed on the line are the normalized orders on the curve. -/
def LineOrders : Prop :=
  open Classical in
  ∀ (C : Data ℚ) [IsIntegral (scheme C)], (hC : IsSmooth C) →
    IsGeometricallyIntegral C → 2 ≤ C.degree →
    ∀ (L : Line) (out : Specs.GEO02.RationalFactorization.Output),
      Correct (restriction C L) out →
      ∀ (P : ClosedPoint C) (i : Fin 3) (hi : P.val ∈ standardOpen C i),
        lineFunction C L i P hi ≠ 0 ∧
        functionOrder C hC P (lineFunction C L i P hi) =
          ((entries C L out.2).map fun (p, n) =>
            if Represents C L p P then (n : ℤ) else 0).sum

/-- The equality tests used for collecting orders across several line sections
and rational input points. Their inputs contain just rational data. -/
abbrev CompareLinePointType := Line → PointCode → Line → PointCode → Bool
abbrev CompareRationalPointType := Line → PointCode → (Fin 3 → ℚ) → Bool

def IrreducibleCode (p : PointCode) : Prop :=
  match p with
  | none => True
  | some g => (rationalPolynomial g).Monic ∧ Irreducible (rationalPolynomial g)

def CompareLinePointCorrect (compare : CompareLinePointType) : Prop :=
  ∀ (C : Data ℚ) L p M q (P Q : ClosedPoint C),
    IrreducibleCode p → IrreducibleCode q →
    Represents C L p P → Represents C M q Q →
    (compare L p M q = true ↔ P = Q)

def CompareRationalPointCorrect (compare : CompareRationalPointType) : Prop :=
  ∀ (C : Data ℚ) L p (v : RationalTriple C) (P Q : ClosedPoint C),
    IrreducibleCode p → Represents C L p P → RepresentsPoint C v Q →
    (compare L p v.coordinates = true ↔ P = Q)

def FactorLine : Prop :=
  ∃ run : FactorLineType, FactorLineCorrect run

def ComparePoints : Prop :=
  ∃ (compare : CompareLinePointType) (compareRational : CompareRationalPointType),
    CompareLinePointCorrect compare ∧ CompareRationalPointCorrect compareRational

/-- Every nonzero rational linear equation is represented, up to a nonzero scalar. -/
def LineParametrization : Prop :=
  ∀ (c : Fin 3 → ℚ), c ≠ 0 →
    ∃ (L : Line) (r : ℚ), r ≠ 0 ∧
      L.form = MvPolynomial.C r * ∑ i, MvPolynomial.C (c i) * MvPolynomial.X i


/-- A representative retained when collecting the coefficients from line
intersections and input rational points. -/
abbrev SupportCode := (Line × PointCode) ⊕ (Fin 3 → ℚ)

/-- The projective closed point represented by a line entry or rational triple. -/
def representsSupport (C : Data ℚ) (x : SupportCode) (P : ClosedPoint C) : Prop :=
  match x with
  | .inl (L, p) => IrreducibleCode p ∧ Represents C L p P
  | .inr w => ∃ v : RationalTriple C, v.coordinates = w ∧ RepresentsPoint C v P

noncomputable def supportWeight (C : Data ℚ) (P : ClosedPoint C) (l : List (SupportCode × ℤ)) : ℤ := by
  classical
  exact (l.map fun (x, n) => if representsSupport C x P then n else 0).sum

/-- Collect all weights at each point using rational input data. Each retained
representative is valid and no two retained entries represent the same point. -/
def MergeSupport : Prop :=
  ∃ merge : List (SupportCode × ℤ) → List (SupportCode × ℤ),
    ∀ (C : Data ℚ) (l : List (SupportCode × ℤ)),
      (∀ y ∈ l, ∃ P, representsSupport C y.1 P) →
      (∀ y ∈ merge l, ∃ P, representsSupport C y.1 P) ∧
      ((merge l).map Prod.fst).Pairwise (fun x y =>
        ∀ P, ¬ (representsSupport C x P ∧ representsSupport C y P)) ∧
      ∀ P, supportWeight C P (merge l) = supportWeight C P l

end Specs.JointGeometry.PlaneCurveLines
