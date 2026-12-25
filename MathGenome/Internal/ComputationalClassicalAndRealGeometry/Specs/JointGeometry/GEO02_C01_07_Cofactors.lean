import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_SubresultantDefs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Localization.FractionRing

namespace JointGeometry.SubresultantCofactorSpec

open Polynomial SubresultantSpec
open scoped Classical

noncomputable section

universe u v

/-- A signed cofactor is the determinant obtained by putting a coordinate unit
vector into the last column. The other columns are the high-degree columns. -/
def cofactorVector {R : Type u} [CommRing R] (f g : R[X]) {m n j : ℕ}
    (hm : n ≤ m) (hj : j < n) (r : Fin (rowCount m n j)) : R :=
  let last : Fin (rowCount m n j) := ⟨rowCount m n j - 1, by
    dsimp [rowCount]
    omega⟩
  ((minorMatrix f g hm hj (0 : Fin (j + 1))).updateCol last
    (Pi.single r 1)).det

def combinationType : Prop :=
  ∀ {R : Type u} [CommRing R] [IsDomain R] (f g : R[X]) {m n j : ℕ}
    (_hf : f.natDegree = m) (_hg : g.natDegree = n) (hm : n ≤ m) (hj : j < n),
    ∃ ab : Multipliers R m n j,
      combination f g m n j ab = subresultantPolynomial f g hm hj ∧
      Fin.addCases (degreeLTEquiv R (n - j) ab.1) (degreeLTEquiv R (m - j) ab.2) =
        cofactorVector f g hm hj

def degreeType : Prop :=
  ∀ {R : Type u} [CommRing R] (f g : R[X]) {m n j : ℕ}
    (hm : n ≤ m) (hj : j < n), (subresultantPolynomial f g hm hj).degree ≤ j

def gcdDvdType : Prop :=
  ∀ {R : Type u} [CommRing R] [IsDomain R] (K : Type v) [Field K] [Algebra R K]
    [IsFractionRing R K] (f g : R[X]) {m n j : ℕ}
    (_hf : f.natDegree = m) (_hg : g.natDegree = n) (hm : n ≤ m) (hj : j < n),
    normalize (EuclideanDomain.gcd (f.map (algebraMap R K)) (g.map (algebraMap R K))) ∣
      (subresultantPolynomial f g hm hj).map (algebraMap R K)

def zeroBelowGcdDegreeType : Prop :=
  ∀ {R : Type u} [CommRing R] [IsDomain R] (K : Type v) [Field K] [Algebra R K]
    [IsFractionRing R K] (f g : R[X]) {m n j : ℕ}
    (_hf : f.natDegree = m) (_hg : g.natDegree = n) (hm : n ≤ m) (hj : j < n),
    j < (normalize (EuclideanDomain.gcd (f.map (algebraMap R K))
      (g.map (algebraMap R K)))).natDegree →
      subresultantPolynomial f g hm hj = 0

end

end JointGeometry.SubresultantCofactorSpec
