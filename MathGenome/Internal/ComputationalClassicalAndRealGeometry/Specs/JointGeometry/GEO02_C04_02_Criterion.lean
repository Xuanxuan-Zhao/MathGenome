import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C04_01

namespace Specs.JointGeometry.GEO02.ModuleBuchberger

open ModuleDefs ModuleDivision StandardTerms

noncomputable section

variable {k : Type*} [Field k] {n r s : ℕ}

def pairLCM (H : Fin s → Term n r) (i j : Fin s) : Term n r :=
  ((H i).1 ⊔ (H j).1, (H i).2)

/-- Bound the individual monomial multiples before adding the products. -/
def BoundedRepresentation (o : TermOrder n r) (G : Fin s → FreeModule k n r)
    (hG : ∀ i, G i ≠ 0) (f : FreeModule k n r) (T : Term n r) : Prop :=
  ∃ q : Fin s → Polynomial k n, f = ∑ i, q i • G i ∧
    ∀ i a, a ∈ (q i).support → o.order.lt (multiplyTerm a (heads o G hG i)) T

def SamePositionPairs (o : TermOrder n r) (G : Fin s → FreeModule k n r)
    (hG : ∀ i, G i ≠ 0)
    (P : FreeModule k n r → Term n r → Prop) : Prop :=
  ∀ i j, ∀ hij : (heads o G hG i).2 = (heads o G hG j).2,
    P (sVector o (G i) (G j) (hG i) (hG j) hij) (pairLCM (heads o G hG) i j)

def boundedCriterionType : Prop :=
  ∀ {k : Type*} [Field k] {n r s : ℕ}
    (o : TermOrder n r) (G : Fin s → FreeModule k n r)
    (hG : ∀ i, G i ≠ 0) (_hm : ∀ i, leadingCoefficient o (G i) (hG i) = 1),
    isGroebnerBasis o G (generated G) ↔
      SamePositionPairs o G hG (BoundedRepresentation o G hG)

def divisionCriterionType : Prop :=
  ∀ {k : Type*} [Field k] {n r s : ℕ}
    (o : TermOrder n r) (G : Fin s → FreeModule k n r)
    (hG : ∀ i, G i ≠ 0) (_hm : ∀ i, leadingCoefficient o (G i) (hG i) = 1),
    isGroebnerBasis o G (generated G) ↔
      SamePositionPairs o G hG (fun f _ =>
        ∀ es : List (Entry k n r s), Runs o G hG f es → remainder es = 0)

def existsDivisionCriterionType : Prop :=
  ∀ {k : Type*} [Field k] {n r s : ℕ}
    (o : TermOrder n r) (G : Fin s → FreeModule k n r)
    (hG : ∀ i, G i ≠ 0) (_hm : ∀ i, leadingCoefficient o (G i) (hG i) = 1),
    isGroebnerBasis o G (generated G) ↔
      SamePositionPairs o G hG (fun f _ =>
        ∃ es : List (Entry k n r s), Runs o G hG f es ∧ remainder es = 0)

end

end Specs.JointGeometry.GEO02.ModuleBuchberger
