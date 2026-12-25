import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C04_03_Weights

namespace Specs.JointGeometry.GEO02.Schreyer

open ModuleDefs ModuleDivision StandardTerms

noncomputable section

/-- Exactly the increasing pairs with the same target leading position. -/
abbrev SamePositionPair {n r s : ℕ} (H : Fin s → Term n r) :=
  {p : Fin s × Fin s // p.1 < p.2 ∧ (H p.1).2 = (H p.2).2}

def maximalWeightCancellationType : Prop :=
  ∀ {k : Type*} [Field k] {n r s : ℕ} (o : TermOrder n r)
    (G : Fin s → FreeModule k n r) (hG : ∀ i, G i ≠ 0)
    (_hm : ∀ i, leadingCoefficient o (G i) (hG i) = 1)
    (v : FreeModule k n s) (hv : v ≠ 0),
    v ∈ LinearMap.ker (relationMap G) →
    let H := heads o G hG
    let t := leadingTerm (schreyerOrder o H) v hv
    ∃ u ∈ support v, weightedTerm H u = weightedTerm H t ∧ u.2 < t.2

/-- Division exists for each pair. Every family of valid divisions gives the
signed lifts, their heads, and a Gröbner basis of the full relation module. -/
def schreyerBasisType : Prop :=
  ∀ {k : Type*} [Field k] {n r s : ℕ} (_effective : _root_.JointGeometry.EffectiveField k)
    (o : TermOrder n r) (G : Fin s → FreeModule k n r) (hG : ∀ i, G i ≠ 0)
    (_hm : ∀ i, leadingCoefficient o (G i) (hG i) = 1)
    (_hgb : isGroebnerBasis o G (generated G)),
    let H := heads o G hG
    let P := SamePositionPair H
    let T := schreyerOrder o H
    let K := LinearMap.ker (relationMap G)
    let valid := fun (p : P) (es : List (Entry k n r s)) =>
      Runs o G hG (sVector o (G p.val.1) (G p.val.2) (hG p.val.1) (hG p.val.2)
        p.property.2) es
    (∃ runs : P → List (Entry k n r s), ∀ p, valid p (runs p)) ∧
    ∀ (runs : P → List (Entry k n r s)), (∀ p, valid p (runs p)) →
      let L := fun p : P => liftVector H p.val.1 p.val.2 (runs p)
      (∀ p, remainder (runs p) = 0 ∧ L p ∈ K ∧
        ∃ hp : L p ≠ 0, leadingTerm T (L p) hp = pairRight H p.val.1 p.val.2 ∧
          leadingCoefficient T (L p) hp = -1) ∧
      Submodule.span (Polynomial k n) (Set.range L) = K ∧
      Submodule.span (Polynomial k n)
        (Set.range fun p : P => termVector (pairRight H p.val.1 p.val.2)) =
          initialSubmodule T K ∧
      ∀ (shifts : Fin r → ℤ) (degrees : Fin s → ℤ),
        (∀ i, isHomogeneous shifts (degrees i) (G i)) →
        ∀ p : P,
          let d := termDegree shifts (commonHead H p.val.1 p.val.2)
          isHomogeneous shifts d
              (sVector o (G p.val.1) (G p.val.2) (hG p.val.1) (hG p.val.2) p.property.2) ∧
            isHomogeneous degrees d (L p)

end

end Specs.JointGeometry.GEO02.Schreyer
