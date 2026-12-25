import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C04_03

namespace Specs.JointGeometry.GEO02.ResolutionStep

open ModuleDefs ModuleDivision StandardTerms Schreyer

noncomputable section

/-- The retained heads form an antichain, with only one copy of any head. -/
def IncomparableHeads {n r s : ℕ} (H : Fin s → Term n r) : Prop :=
  ∀ ⦃i j⦄, i ≠ j → ¬ divides (H i) (H j)

/-- None of the first `j` variables occurs in the term. -/
def OmitsPrefix {n r : ℕ} (j : ℕ) (t : Term n r) : Prop :=
  ∀ a : Fin n, a.val < j → t.1 a = 0

/-- Retain and order a minimal set of heads. Any natural-valued sorting key is
allowed, in particular the next exponent. -/
def pruneBasisType : Prop :=
  ∀ {k : Type*} [Field k] {n r s : ℕ} (o : TermOrder n r)
    (G : Fin s → FreeModule k n r) (hG : ∀ i, G i ≠ 0)
    (_hm : ∀ i, leadingCoefficient o (G i) (hG i) = 1)
    (_hgb : isGroebnerBasis o G (generated G))
    (key : Term n r → ℕ),
    ∃ (m : ℕ) (e : Fin m ↪ Fin s),
      let B := fun i => G (e i)
      let H := heads o B (fun i => hG (e i))
      isGroebnerBasis o B (generated G) ∧
        (∀ i, isMonic o (B i)) ∧
        (∀ i, ∃ b, divides (H b) (heads o G hG i)) ∧
        IncomparableHeads H ∧
        Monotone (fun i => key (H i)) ∧
        ∀ (shifts : Fin r → ℤ) (degrees : Fin s → ℤ),
          (∀ i, isHomogeneous shifts (degrees i) (G i)) →
          ∀ i, isHomogeneous shifts (degrees (e i)) (B i)

/-- Valid division traces certify a monic, homogeneous kernel basis whose
heads omit one more variable. The equivalence only enumerates the pairs. -/
def schreyerStepType : Prop :=
  ∀ {k : Type*} [Field k] {n r s : ℕ} (_effective : _root_.JointGeometry.EffectiveField k)
    (o : TermOrder n r) (G : Fin s → FreeModule k n r) (hG : ∀ i, G i ≠ 0)
    (_hm : ∀ i, leadingCoefficient o (G i) (hG i) = 1)
    (_hgb : isGroebnerBasis o G (generated G)) (j : Fin n),
    let H := heads o G hG
    let P := SamePositionPair H
    let S := schreyerOrder o H
    let K := LinearMap.ker (relationMap G)
    let valid := fun (p : P) (es : List (Entry k n r s)) =>
      Runs o G hG (sVector o (G p.val.1) (G p.val.2) (hG p.val.1) (hG p.val.2)
        p.property.2) es
    (∀ i, OmitsPrefix j.val (H i)) →
    (∀ p : P, (H p.val.1).1 j ≤ (H p.val.2).1 j) →
    (∃ runs : P → List (Entry k n r s), ∀ p, valid p (runs p)) ∧
    ∀ (runs : P → List (Entry k n r s)), (∀ p, valid p (runs p)) →
      ∃ (m : ℕ) (e : Fin m ≃ P),
        let B := fun i => -liftVector H (e i).val.1 (e i).val.2 (runs (e i))
        isGroebnerBasis S B K ∧
        (∀ i, remainder (runs (e i)) = 0 ∧
          ∃ hb : B i ≠ 0,
            leadingCoefficient S (B i) hb = 1 ∧
            leadingTerm S (B i) hb = pairRight H (e i).val.1 (e i).val.2 ∧
            OmitsPrefix (j.val + 1) (leadingTerm S (B i) hb)) ∧
        ∀ (shifts : Fin r → ℤ) (degrees : Fin s → ℤ),
          (∀ i, isHomogeneous shifts (degrees i) (G i)) →
          ∀ i, isHomogeneous degrees
            (termDegree shifts (commonHead H (e i).val.1 (e i).val.2)) (B i)

/-- With just the last variable still allowed, incomparable heads leave no
same-position pairs and the relation map has zero kernel. -/
def lastVariableType : Prop :=
  ∀ {k : Type*} [Field k] {n r s : ℕ} (o : TermOrder n r)
    (G : Fin s → FreeModule k n r) (hG : ∀ i, G i ≠ 0)
    (_hm : ∀ i, leadingCoefficient o (G i) (hG i) = 1) (j : Fin n),
    let H := heads o G hG
    j.val + 1 = n → (∀ i, OmitsPrefix j.val (H i)) → IncomparableHeads H →
      IsEmpty (SamePositionPair H) ∧ LinearMap.ker (relationMap G) = ⊥

end

end Specs.JointGeometry.GEO02.ResolutionStep
