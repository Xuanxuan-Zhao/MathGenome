import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_PlaneCurve
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.NormalSchemes
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Smooth.Field

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace Specs.JointGeometry.PlaneCurveCharts

open PlaneCurve
open Specs.SchemeFoundations.ProjectiveDehomogenization
  (Coordinates coordinate dehomogenize ratios)
open Specs.SchemeFoundations.RelativeProjectiveSpace (grading)
open Specs.SchemeFoundations.PlaneHypersurfaceTwistSequence (fixedChart)

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k]

/-- The two coordinates on the chart indexed by the nonvanishing coordinate. -/
abbrev Indices (i : Fin 3) := {j : Fin 3 // j ≠ i}

def equation (C : Data k) (i : Fin 3) : Coordinates k i :=
  dehomogenize k i C.equation.val

abbrev ChartRing (C : Data k) (i : Fin 3) :=
  Coordinates k i ⧸ Ideal.span {equation C i}

/-- The polynomial map to actual chart sections sends each variable to its
homogeneous ratio, restricted to the curve. -/
def chartPolynomials (C : Data k) (i : Fin 3) :
    Coordinates k i →+* Γ(scheme C, standardOpen C i) :=
  ((inclusion C).app (fixedChart k i)).hom.comp
    ((Proj.awayToSection (grading k 2) (MvPolynomial.X i)).hom.comp
      (ratios k i).toRingHom)

def ChartPresentation : Prop :=
  ∀ {k : Type u} [Field k] (C : Data k) (i : Fin 3),
    ∃ e : ChartRing C i ≃+* Γ(scheme C, standardOpen C i),
      e.toRingHom.comp (Ideal.Quotient.mk _) = chartPolynomials C i ∧
      ∀ a : k, e (algebraMap k (ChartRing C i) a) =
        ((Scheme.ΓSpecIso (.of k)).inv ≫
          (structureMap C).appLE ⊤ (standardOpen C i) (by simp)).hom a

def ChartCover : Prop :=
  ∀ {k : Type u} [Field k] (C : Data k),
    (∀ i, IsAffineOpen (standardOpen C i)) ∧ (⨆ i, standardOpen C i) = ⊤

def Proper : Prop :=
  ∀ {k : Type u} [Field k] (C : Data k), IsProper (structureMap C)

def Dimension : Prop :=
  ∀ {k : Type u} [Field k] (C : Data k),
    IsGeometricallyIntegral C → topologicalKrullDim (scheme C) = 1

def Normal : Prop :=
  ∀ {k : Type u} [Field k] (C : Data k),
    IsSmooth C → IsGeometricallyIntegral C → Specs.SchemeFoundations.NormalSchemes.isNormal (scheme C)

def ClosedPointDVR : Prop :=
  ∀ {k : Type u} [Field k] (C : Data k),
    IsSmooth C → IsGeometricallyIntegral C → ∀ P : ClosedPoint C,
      ∃ hD : IsDomain (localRing C P), @IsDiscreteValuationRing (localRing C P) _ hD

/-- The pointwise Jacobian criterion in the two actual chart variables. -/
def ChartJacobian : Prop :=
  ∀ {k : Type u} [Field k] (C : Data k) (i : Fin 3) (q : PrimeSpectrum (ChartRing C i)),
    Algebra.IsSmoothAt k q.asIdeal ↔
      ∃ j : Indices i, Ideal.Quotient.mk (Ideal.span {equation C i})
        (MvPolynomial.pderiv j (equation C i)) ∉ q.asIdeal

def ChartSmooth : Prop :=
  ∀ {k : Type u} [Field k] (C : Data k),
    IsSmooth C ↔ ∀ (i : Fin 3) (q : PrimeSpectrum (ChartRing C i)),
      ∃ j : Indices i, Ideal.Quotient.mk (Ideal.span {equation C i})
        (MvPolynomial.pderiv j (equation C i)) ∉ q.asIdeal

/-- Evaluate a chart polynomial in the actual residue field of a closed point. -/
def evaluation (C : Data k) (P : ClosedPoint C) (i : Fin 3)
    (h : P.val ∈ standardOpen C i) : Coordinates k i →+* residueField C P :=
  ((scheme C).residue P.val).hom.comp
    (((scheme C).presheaf.germ (standardOpen C i) P.val h).hom.comp
      (chartPolynomials C i))

def ClosedPointCoordinates : Prop :=
  ∀ {k : Type u} [Field k] (C : Data k) (P : ClosedPoint C) (i : Fin 3)
    (h : P.val ∈ standardOpen C i),
    letI : Algebra k (residueField C P) := (residueScalars C P).toAlgebra
    Module.Finite k (residueField C P) ∧
    Function.Surjective (evaluation C P i h) ∧
    (MvPolynomial.aeval (fun j : Indices i => evaluation C P i h (MvPolynomial.X j))).toRingHom =
      evaluation C P i h ∧
    evaluation C P i h (equation C i) = 0

def CoordinatesClosedPoint : Prop :=
  ∀ {k : Type u} [Field k] (C : Data k) (i : Fin 3)
    (K : Type u) [Field K] [Algebra k K] [Module.Finite k K]
    (x : Indices i → K), MvPolynomial.aeval x (equation C i) = 0 →
      ∃ (P : ClosedPoint C) (h : P.val ∈ standardOpen C i)
        (e : residueField C P →+* K),
        Function.Injective e ∧ e.comp (residueScalars C P) = algebraMap k K ∧
        e.comp (evaluation C P i h) = (MvPolynomial.aeval x).toRingHom ∧
        ∀ (Q : ClosedPoint C) (hQ : Q.val ∈ standardOpen C i)
          (eQ : residueField C Q →+* K),
          eQ.comp (evaluation C Q i hQ) = (MvPolynomial.aeval x).toRingHom → Q = P

def CoordinateChange : Prop :=
  ∀ {k : Type u} [Field k] (C : Data k) (P : ClosedPoint C) (i : Fin 3)
    (hi : P.val ∈ standardOpen C i) (j : Fin 3),
    (P.val ∈ standardOpen C j ↔ evaluation C P i hi (coordinate k i j) ≠ 0) ∧
    ∀ (hj : P.val ∈ standardOpen C j) (l : Fin 3),
      evaluation C P j hj (coordinate k j l) =
        evaluation C P i hi (coordinate k i l) / evaluation C P i hi (coordinate k i j)

end Specs.JointGeometry.PlaneCurveCharts
