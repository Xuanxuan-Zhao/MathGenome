import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_04_Charts
import Mathlib.Algebra.Polynomial.Div
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.TensorProduct.Basic

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry TensorProduct Polynomial

universe u w

namespace Specs.JointGeometry.PlaneCurveJets

open PlaneCurve PlaneCurveCharts
open Specs.SchemeFoundations.ProjectiveDehomogenization (Coordinates dehomogenize)

section Arithmetic

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {σ : Type w} [DecidableEq σ]

/-- The variable v is solved for, and the other chart variable is translated by X. -/
noncomputable def substitute (x : σ → K) (v : σ) (V : K[X]) : MvPolynomial σ k →ₐ[k] K[X] :=
  MvPolynomial.aeval (fun j => if j = v then V else Polynomial.C (x j) + Polynomial.X)

/-- The successive polynomial representatives of the solution, one per length. -/
noncomputable def solution (F : MvPolynomial σ k) (x : σ → K) (v : σ) : ℕ → K[X]
  | 0 => 0
  | 1 => Polynomial.C (x v)
  | n + 2 =>
    let V := solution F x v (n + 1)
    let D := MvPolynomial.aeval x (MvPolynomial.pderiv v F)
    V + Polynomial.monomial (n + 1) (-(substitute x v V F).coeff (n + 1) / D)

abbrev Truncated (K : Type u) [Field K] (N : ℕ) :=
  K[X] ⧸ (Ideal.span ({Polynomial.X ^ N} : Set K[X]))

/-- Reduction to the constant coefficient at positive length. -/
noncomputable def constantTerm {N : ℕ} (hN : 0 < N) : Truncated K N →+* K :=
  Ideal.Quotient.lift _ Polynomial.constantCoeff (by
    change Ideal.span ({Polynomial.X ^ N} : Set K[X]) ≤ RingHom.ker Polynomial.constantCoeff
    rw [Ideal.span_le, Set.singleton_subset_iff]
    change Polynomial.constantCoeff (Polynomial.X ^ N : K[X]) = 0
    rw [map_pow]
    change (Polynomial.X : K[X]).coeff 0 ^ N = 0
    rw [Polynomial.coeff_X_zero, zero_pow (Nat.ne_of_gt hN)])

/-- Substitution on ternary forms after dehomogenization in the chosen chart. -/
noncomputable def formEvaluation (C : Data k) (i : Fin 3) (x : Indices i → K)
    (v : Indices i) (N : ℕ) : MvPolynomial (Fin 3) k →ₗ[k] Truncated K N :=
  ((Ideal.Quotient.mkₐ k _).comp
    ((substitute x v (solution (equation C i) x v N)).comp (dehomogenize k i))).toLinearMap

end Arithmetic

def TriangularStep : Prop :=
  ∀ {k K : Type u} [Field k] [Field K] [Algebra k K]
    {σ : Type w} [DecidableEq σ] (F : MvPolynomial σ k) (x : σ → K) (v : σ)
    (V : K[X]) (n : ℕ) (a : K), V.coeff 0 = x v → 0 < n →
    Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ (n + 1)} : Set K[X]))
      (substitute x v (V + Polynomial.monomial n a) F) =
    Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ (n + 1)} : Set K[X]))
      (substitute x v V F +
        Polynomial.monomial n (MvPolynomial.aeval x (MvPolynomial.pderiv v F) * a))

def SolutionSpec : Prop :=
  ∀ {k K : Type u} [Field k] [Field K] [Algebra k K]
    {σ : Type w} [DecidableEq σ] (F : MvPolynomial σ k) (x : σ → K) (v : σ),
    MvPolynomial.aeval x F = 0 →
    MvPolynomial.aeval x (MvPolynomial.pderiv v F) ≠ 0 →
    ∀ N, let IsSolution := fun V : K[X] =>
      (∀ d ≥ N, V.coeff d = 0) ∧ (0 < N → V.coeff 0 = x v) ∧
        Polynomial.X ^ N ∣ substitute x v V F
    IsSolution (solution F x v N) ∧ ∃! V, IsSolution V

section ExactArithmetic

/-- A finite arithmetic expression representing a polynomial in its variables. -/
inductive Expression (k : Type u) (σ : Type w) where
  | scalar : k → Expression k σ
  | var : σ → Expression k σ
  | add : Expression k σ → Expression k σ → Expression k σ
  | mul : Expression k σ → Expression k σ → Expression k σ

namespace Expression

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type w}

noncomputable def polynomial : Expression k σ → MvPolynomial σ k
  | .scalar a => MvPolynomial.C a
  | .var j => MvPolynomial.X j
  | .add f g => f.polynomial + g.polynomial
  | .mul f g => f.polynomial * g.polynomial

/-- Convolution computes the requested coefficient with only finite field arithmetic. -/
def coefficient (y : σ → ℕ → K) : Expression k σ → ℕ → K
  | .scalar a, n => if n = 0 then algebraMap k K a else 0
  | .var j, n => y j n
  | .add f g, n => coefficient y f n + coefficient y g n
  | .mul f g, n =>
    ∑ ij ∈ Finset.antidiagonal n, coefficient y f ij.1 * coefficient y g ij.2

variable [DecidableEq σ]

/-- Differentiate the expression using the product rule. -/
def differentiate (v : σ) : Expression k σ → Expression k σ
  | .scalar _ => .scalar 0
  | .var j => .scalar (if j = v then 1 else 0)
  | .add f g => .add (differentiate v f) (differentiate v g)
  | .mul f g => .add (.mul f (differentiate v g)) (.mul (differentiate v f) g)

def chartCoefficients (x : σ → K) (v : σ) (s : ℕ → K) (j : σ) (n : ℕ) : K :=
  if j = v then s n else
    if n = 0 then x j else if n = 1 then 1 else 0

/-- Each iteration computes only coefficients already known and performs one division. -/
def solutionCoefficients (F : Expression k σ) (x : σ → K) (v : σ) : ℕ → ℕ → K
  | 0 => fun _ => 0
  | 1 => fun j => if j = 0 then x v else 0
  | n + 2 =>
    let prev := solutionCoefficients F x v (n + 1)
    let D := coefficient (fun j d => if d = 0 then x j else 0) (F.differentiate v) 0
    fun j =>
      if j = n + 1 then prev j - coefficient (chartCoefficients x v prev) F (n + 1) / D
      else prev j

end Expression

/-- The finite algorithm returns the coefficients of the same substitution
used in the truncated local isomorphism. Every polynomial has a finite input
expression. -/
noncomputable def ExactArithmetic : Prop :=
  (∀ {k : Type u} [Field k] {σ : Type w} (f : MvPolynomial σ k),
    ∃ p : Expression k σ, p.polynomial = f) ∧
  ∀ {k K : Type u} [Field k] [Field K] [Algebra k K]
    {σ : Type w} [DecidableEq σ] (F f : Expression k σ) (x : σ → K) (v : σ) (N d : ℕ),
    Expression.coefficient
      (Expression.chartCoefficients x v (Expression.solutionCoefficients F x v N)) f d =
      (substitute x v (solution F.polynomial x v N) f.polynomial).coeff d

end ExactArithmetic

section Curve

variable {k : Type u} [Field k]

/-- Chart polynomials mapped to the actual jet by taking their germs. -/
noncomputable def polynomialJet (C : Data k) (P : ClosedPoint C) (i : Fin 3)
    (hi : P.val ∈ standardOpen C i) (N : ℕ) :
    Coordinates k i →+* Jet C P N :=
  (Ideal.Quotient.mk _).comp
    (((scheme C).presheaf.germ (standardOpen C i) P.val hi).hom.comp (chartPolynomials C i))

/-- Reduction of a positive-length stalk jet to its actual residue field. -/
noncomputable def jetResidue (C : Data k) (P : ClosedPoint C) (N : ℕ) (hN : 0 < N) :
    Jet C P N →+* residueField C P :=
  Ideal.Quotient.lift _ (IsLocalRing.residue (localRing C P)) (by
    change (IsLocalRing.maximalIdeal (localRing C P)) ^ N ≤
      RingHom.ker (IsLocalRing.residue (localRing C P))
    rw [IsLocalRing.ker_residue]
    exact Ideal.pow_le_self (Nat.ne_of_gt hN))

open Specs.SchemeFoundations.ProjectiveTwistCohomology (ProjectiveComparison)

def ChartJetRepresentative : Prop :=
  ∀ {k : Type u} [Field k] (C : Data k) (M : ProjectiveComparison (.of k) 2)
    (m : ℤ) (P : ClosedPoint C) (i : Fin 3) (hU : modelOpen C M i = standardOpen C i)
    (hi : P.val ∈ modelOpen C M i) (N : ℕ) (s : Γ(twist C M m, modelOpen C M i)),
    ∃ p : Coordinates k i,
      (scheme C).presheaf.map (eqToHom hU).op (chartPolynomials C i p) =
        chartCoefficient C M m i s ∧
      polynomialJet C P i (hU ▸ hi) N p = localJet C M m P i hi N s

/-- The truncated local isomorphism in actual residue coordinates, compatible
with germs of chart polynomials, hence with polynomial chart coefficients. -/
noncomputable def ResidueJet : Prop :=
  ∀ {k : Type u} [Field k] (C : Data k), IsSmooth C → IsGeometricallyIntegral C →
    ∀ (P : ClosedPoint C) (i : Fin 3) (hi : P.val ∈ standardOpen C i),
    let L := residueField C P
    letI : Algebra k L := (residueScalars C P).toAlgebra
    ∀ (_ : Algebra.IsSeparable k L),
    let x := fun j : Indices i => evaluation C P i hi (MvPolynomial.X j)
    (∃ v : Indices i, MvPolynomial.aeval x (MvPolynomial.pderiv v (equation C i)) ≠ 0) ∧
    ∀ v : Indices i, MvPolynomial.aeval x (MvPolynomial.pderiv v (equation C i)) ≠ 0 →
    ∀ N, ∃ e : Jet C P N ≃+* Truncated L N,
      (∀ hN : 0 < N, (constantTerm hN).comp e.toRingHom = jetResidue C P N hN) ∧
      ∀ f : Coordinates k i, e (polynomialJet C P i hi N f) =
        Ideal.Quotient.mk _ (substitute x v (solution (equation C i) x v N) f)

/-- In a finite separable field presenting the point, extend the residue
coefficients. Injectivity of the map from the original jet detects membership
in the same maximal-ideal power. -/
noncomputable def ExtensionJet : Prop :=
  ∀ {k : Type u} [Field k] (C : Data k), IsSmooth C → IsGeometricallyIntegral C →
    ∀ (P : ClosedPoint C) (i : Fin 3) (hi : P.val ∈ standardOpen C i),
    let L := residueField C P
    letI : Algebra k L := (residueScalars C P).toAlgebra
    ∀ (K : Type u) [Field K] [Algebra k K] [Module.Finite k K] [Algebra.IsSeparable k K]
      (ι : L →ₐ[k] K),
    let x := fun j : Indices i => ι (evaluation C P i hi (MvPolynomial.X j))
    ∀ v : Indices i, MvPolynomial.aeval x (MvPolynomial.pderiv v (equation C i)) ≠ 0 →
    ∀ N, ∃ (s : L →+* Jet C P N),
      (∀ hN : 0 < N, (jetResidue C P N hN).comp s = RingHom.id L) ∧
      letI : Algebra L (Jet C P N) := s.toAlgebra
      letI : Algebra L K := ι.toRingHom.toAlgebra
      ∃ e : K ⊗[L] Jet C P N ≃ₐ[K] Truncated K N,
        Function.Injective (fun a : Jet C P N => e (1 ⊗ₜ[L] a)) ∧
        (∀ f : Coordinates k i, e (1 ⊗ₜ[L] polynomialJet C P i hi N f) =
          Ideal.Quotient.mk _ (substitute x v (solution (equation C i) x v N) f)) ∧
        ∀ f : MvPolynomial (Fin 3) k,
          e (1 ⊗ₜ[L] polynomialJet C P i hi N (dehomogenize k i f)) =
            formEvaluation C i x v N f

end Curve

end Specs.JointGeometry.PlaneCurveJets
