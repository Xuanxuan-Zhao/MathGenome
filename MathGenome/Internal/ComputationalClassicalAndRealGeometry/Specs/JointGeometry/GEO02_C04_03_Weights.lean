import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C04_01

namespace Specs.JointGeometry.GEO02.Schreyer

open ModuleDefs ModuleDivision StandardTerms

noncomputable section

variable {k : Type*} [Field k] {n r s : ℕ}

/-- The common target term of the two monomial multiples for a same-position pair. -/
def commonHead (H : Fin s → Term n r) (i j : Fin s) : Term n r :=
  ((H i).1 ⊔ (H j).1, (H i).2)

def pairLeft (H : Fin s → Term n r) (i j : Fin s) : Term n s :=
  ((commonHead H i j).1 - (H i).1, i)

def pairRight (H : Fin s → Term n r) (i j : Fin s) : Term n s :=
  ((commonHead H i j).1 - (H j).1, j)

/-- The map sending the i-th source generator to G i. -/
def relationMap (G : Fin s → FreeModule k n r) :
    FreeModule k n s →ₗ[Polynomial k n] FreeModule k n r where
  toFun v := ∑ i, v i • G i
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a v := by simp [smul_smul, Finset.smul_sum]

/-- The two monomials of the S-vector in source coordinates, minus the quotients. -/
def liftVector (H : Fin s → Term n r) (i j : Fin s)
    (es : List (Entry k n r s)) : FreeModule k n s :=
  termVector (pairLeft H i j) - termVector (pairRight H i j) - quotients es

def liftVectorValue := @liftVector
def relationMapValue := @relationMap

private def typeOf {α : Sort u} (_ : α) : Sort u := α

def relationMapType := typeOf (@relationMap)
def liftVectorType := typeOf (@liftVector)

def orderComparisonType : Prop := ModuleDefs.schreyerOrder_lt_iffType

/-- Cancellation at the common target term, and the strict bound for every quotient term. -/
def pairBoundsType : Prop :=
  ∀ {k : Type*} [Field k] {n r s : ℕ} (o : TermOrder n r)
    (G : Fin s → FreeModule k n r) (hG : ∀ l, G l ≠ 0)
    (_hm : ∀ l, leadingCoefficient o (G l) (hG l) = 1)
    (i j : Fin s) (hpos : (heads o G hG i).2 = (heads o G hG j).2)
    (es : List (Entry k n r s)),
    Runs o G hG (sVector o (G i) (G j) (hG i) (hG j) hpos) es →
    (∀ t ∈ support (sVector o (G i) (G j) (hG i) (hG j) hpos),
      o.order.lt t (commonHead (heads o G hG) i j))
      ∧ (∀ u ∈ support (quotients es : FreeModule k n s),
        o.order.lt (weightedTerm (heads o G hG) u) (commonHead (heads o G hG) i j))

/-- Every division of a pair from the ordered monic Gröbner basis gives the stated lift. -/
def pairLiftType : Prop :=
  ∀ {k : Type*} [Field k] {n r s : ℕ} (o : TermOrder n r)
    (G : Fin s → FreeModule k n r) (hG : ∀ l, G l ≠ 0)
    (_hm : ∀ l, leadingCoefficient o (G l) (hG l) = 1)
    (_hgb : isGroebnerBasis o G (generated G))
    (i j : Fin s) (_hij : i < j) (hpos : (heads o G hG i).2 = (heads o G hG j).2)
    (es : List (Entry k n r s)),
    Runs o G hG (sVector o (G i) (G j) (hG i) (hG j) hpos) es →
    let H := heads o G hG
    let v := liftVector H i j es
    remainder es = 0 ∧ v ∈ LinearMap.ker (relationMap G) ∧
      ∃ hv : v ≠ 0, leadingTerm (schreyerOrder o H) v hv = pairRight H i j ∧
        leadingCoefficient (schreyerOrder o H) v hv = -1

/-- Homogeneity uses the degrees of G as the source shifts. -/
def pairHomogeneousType : Prop :=
  ∀ {k : Type*} [Field k] {n r s : ℕ} (o : TermOrder n r)
    (G : Fin s → FreeModule k n r) (hG : ∀ l, G l ≠ 0)
    (_hm : ∀ l, leadingCoefficient o (G l) (hG l) = 1)
    (shifts : Fin r → ℤ) (degrees : Fin s → ℤ)
    (_hgen : ∀ l, isHomogeneous shifts (degrees l) (G l))
    (i j : Fin s) (hpos : (heads o G hG i).2 = (heads o G hG j).2)
    (es : List (Entry k n r s)),
    Runs o G hG (sVector o (G i) (G j) (hG i) (hG j) hpos) es →
    let H := heads o G hG
    let d := termDegree shifts (commonHead H i j)
    isHomogeneous shifts d (sVector o (G i) (G j) (hG i) (hG j) hpos) ∧
      isHomogeneous degrees d (liftVector H i j es)

end

end Specs.JointGeometry.GEO02.Schreyer
