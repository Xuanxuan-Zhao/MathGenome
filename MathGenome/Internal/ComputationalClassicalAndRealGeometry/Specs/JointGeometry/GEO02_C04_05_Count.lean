import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C04_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_FreeSeries

namespace Specs.JointGeometry.GEO02.HilbertCount

open ModuleDefs ResolutionDefs FreeSeries

/-- Indices of the leading monomials in the given position. Equal heads at
different indices are retained. -/
def positionIndices {n r s : ℕ} (H : Fin s → Term n r) (i : Fin r) : Finset (Fin s) :=
  Finset.univ.filter (fun j => (H j).2 = i)

/-- The least common multiple of the selected monomials, placed in position
`i`. The supremum of the empty family of exponents is zero. -/
noncomputable def lcmTerm {n r s : ℕ} (H : Fin s → Term n r) (i : Fin r)
    (J : Finset (Fin s)) : Term n r :=
  (J.sup fun j => (H j).1, i)

/-- The coefficients of the alternating sum of shifted copies of
`1 / (1 - t)^n`, indexed by subsets of the head list in each position. -/
noncomputable def headSeries {n r s : ℕ} (shifts : Fin r → ℤ) (H : Fin s → Term n r) :
    ℤ → ℤ :=
  fun d => ∑ i, ∑ J ∈ (positionIndices H i).powerset,
    (-1 : ℤ) ^ J.card *
      shiftedCoeff (polynomialRingSeries n) (termDegree shifts (lcmTerm H i J)) d

abbrev StandardDegreeTerm {n r s : ℕ} (shifts : Fin r → ℤ) (H : Fin s → Term n r)
    (d : ℤ) :=
  {t : Term n r // termDegree shifts t = d ∧ ∀ j, ¬ divides (H j) t}

def degreeBasisType : Prop :=
  ∀ {k : Type*} [Field k] {n r s : ℕ} (shifts : Fin r → ℤ)
    (N : Submodule (Polynomial k n) (FreeModule k n r))
    (o : TermOrder n r) (G : Fin s → FreeModule k n r) (hG : ∀ j, G j ≠ 0),
    isHomogeneousSubmodule shifts N →
    StandardTerms.generated G = N →
    StandardTerms.generated (fun j => termVector (leadingTerm o (G j) (hG j))) =
      initialSubmodule o N →
    ∀ d, ∃ b : Module.Basis (StandardDegreeTerm shifts (fun j => leadingTerm o (G j) (hG j)) d)
        k (quotientDegreePiece shifts N d),
      ∀ t, (b t).val = N.mkQ (termVector t.val)

def standardCountType : Prop :=
  ∀ {n r s : ℕ} (shifts : Fin r → ℤ) (H : Fin s → Term n r) (d : ℤ),
    (Nat.card (StandardDegreeTerm shifts H d) : ℤ) = headSeries shifts H d

def hilbertSeriesType : Prop :=
  ∀ {k : Type*} [Field k] {n r s : ℕ} (shifts : Fin r → ℤ)
    (N : Submodule (Polynomial k n) (FreeModule k n r))
    (o : TermOrder n r) (G : Fin s → FreeModule k n r) (hG : ∀ j, G j ≠ 0),
    isHomogeneousSubmodule shifts N →
    StandardTerms.generated G = N →
    StandardTerms.generated (fun j => termVector (leadingTerm o (G j) (hG j))) =
      initialSubmodule o N →
    hilbertSeries shifts N = headSeries shifts (fun j => leadingTerm o (G j) (hG j))

end Specs.JointGeometry.GEO02.HilbertCount
