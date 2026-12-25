import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C04_03_Weights
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C04_03
import Mathlib.Data.Fintype.EquivFin

namespace JointGeometry.GEO02.Schreyer

open Specs.JointGeometry.GEO02.ModuleDefs
open Specs.JointGeometry.GEO02.ModuleDivision
open Specs.JointGeometry.GEO02.StandardTerms
open Specs.JointGeometry.GEO02.Schreyer

open private coefficient_shifted support_shifted from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C04_01_Divide

noncomputable section

variable {k : Type*} [Field k] {n r s : ℕ}

private theorem productWeightBound (o : TermOrder n r) (G : Fin s → FreeModule k n r)
    (hG : ∀ i, G i ≠ 0) (u : Term n s) (c : k) {w : Term n r}
    (hw : w ∈ support (MvPolynomial.monomial u.1 c • G u.2)) :
    o.order.le w (weightedTerm (heads o G hG) u) := by
  obtain ⟨q, hq, rfl⟩ := support_shifted hw
  rcases @lt_or_eq_of_le _ o.order.toPartialOrder _ _
    ((ModuleDefs.leadingTerm_spec o (G u.2) (hG u.2)).2 q hq) with h | rfl
  · exact @le_of_lt _ o.order.toPreorder _ _ (o.multiply_lt u.1 _ _ h)
  · exact @le_rfl _ o.order.toPreorder _

theorem maximalWeightCancellation : maximalWeightCancellationType := by
  intro k _ n r s o G hG hm v hv hk
  classical
  let H := heads o G hG
  let S := schreyerOrder o H
  let t := leadingTerm S v hv
  let T := weightedTerm H t
  change ∃ u ∈ support v, weightedTerm H u = T ∧ u.2 < t.2
  by_contra! absent
  -- Without another maximal-weight term, the image coefficient comes from t alone.
  have unique : ∀ u ∈ support v, o.order.le T (weightedTerm H u) → u = t := by
    intro u hu hw
    rcases @lt_or_eq_of_le _ S.order.toPartialOrder _ _
      ((ModuleDefs.leadingTerm_spec S v hv).2 u hu) with h | h
    · rcases (orderComparison o H u t).mp h with hlt | ⟨he, hi⟩
      · exact False.elim ((@not_lt_of_ge _ o.order.toPreorder _ _ hw) hlt)
      · exact False.elim (not_lt_of_ge (absent u hu he) hi)
    · exact h
  let c := fun (u : Term n s) =>
    coefficient (MvPolynomial.monomial u.1 (coefficient v u) • G u.2) T
  have off : ∀ u ∈ support v, u ≠ t → c u = 0 := by
    intro u hu hne
    by_contra hn
    exact hne (unique u hu (productWeightBound o G hG u _ ((mem_support _ _).mpr hn)))
  have atHead : c t = coefficient v t := by
    change coefficient (MvPolynomial.monomial t.1 (coefficient v t) • G t.2)
      (multiplyTerm t.1 (H t.2)) = coefficient v t
    rw [coefficient_shifted, show coefficient (G t.2) (H t.2) = 1 from hm t.2, mul_one]
  have hsum : coefficient (relationMap G v) T =
      ∑ i : Fin s, ∑ a ∈ (v i).support, c (a, i) := by
    change coefficient (∑ i, v i • G i) T = _
    have products : (∑ i, v i • G i) =
        ∑ i : Fin s, ∑ a ∈ (v i).support, MvPolynomial.monomial a ((v i).coeff a) • G i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_smul, MvPolynomial.support_sum_monomial_coeff]
    rw [products]
    simp only [coefficient, Finset.sum_apply, MvPolynomial.coeff_sum, c]
  have ht := (ModuleDefs.leadingTerm_spec S v hv).1
  have hz : relationMap G v = 0 := LinearMap.mem_ker.mp hk
  rw [hz, Finset.sum_eq_single t.2] at hsum
  · rw [Finset.sum_eq_single t.1, show (t.1, t.2) = t from Prod.eta _, atHead] at hsum
    · exact (mem_support _ _).mp ht (by simpa [coefficient] using hsum.symm)
    · intro a ha hne
      exact off (a, t.2) ((mem_support _ _).mpr (MvPolynomial.mem_support_iff.mp ha))
        (fun h => hne (congrArg Prod.fst h))
    · intro h
      exact (h (MvPolynomial.mem_support_iff.mpr ((mem_support _ _).mp ht))).elim
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro a ha
    exact off (a, i) ((mem_support _ _).mpr (MvPolynomial.mem_support_iff.mp ha))
      (fun h => hi (congrArg Prod.snd h))
  · simp

private theorem pairHead_divides_of_weight_eq (H : Fin s → Term n r) {u t : Term n s}
    (h : weightedTerm H u = weightedTerm H t) :
    divides (pairRight H u.2 t.2) t := by
  refine ⟨rfl, ?_⟩
  change ((H u.2).1 ⊔ (H t.2).1) - (H t.2).1 ≤ t.1
  apply tsub_le_iff_right.mpr
  apply sup_le
  · have he : u.1 + (H u.2).1 = t.1 + (H t.2).1 := congrArg Prod.fst h
    rw [← he]
    exact le_add_self
  · exact le_add_self

/-- Leading-term coverage gives initial equality and generation by division. -/
private theorem basisOfHeadCover {m : ℕ} (S : TermOrder n s)
    (K : Submodule (Polynomial k n) (FreeModule k n s))
    (B : Fin m → FreeModule k n s) (hB : ∀ i, B i ≠ 0)
    (hm : ∀ i, leadingCoefficient S (B i) (hB i) = 1)
    (hin : ∀ i, B i ∈ K)
    (cover : ∀ (v : FreeModule k n s) (_ : v ∈ K) (hv : v ≠ 0),
      ∃ i, divides (heads S B hB i) (leadingTerm S v hv)) :
    generated B = K ∧
      generated (fun i => termVector (heads S B hB i)) = initialSubmodule S K := by
  have hspan : generated B ≤ K := Submodule.span_le.mpr (by
    rintro _ ⟨i, rfl⟩
    exact hin i)
  constructor
  · apply le_antisymm hspan
    intro v hv
    obtain ⟨es, run⟩ := ModuleDivision.divisionTerminates S B hB hm v
    obtain ⟨he, hn, _⟩ := ModuleDivision.divisionCorrect S B hB hm v es run
    have hsum : (∑ i, quotients es i • B i) ∈ generated B :=
      Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    have hrK : remainder es ∈ K := by
      have h := K.sub_mem hv (hspan hsum)
      rwa [he, add_sub_cancel_left] at h
    have hr : remainder es = 0 := by
      by_contra hne
      obtain ⟨i, hi⟩ := cover _ hrK hne
      exact hn _ (ModuleDefs.leadingTerm_spec S _ hne).1 i hi
    rwa [he, hr, add_zero]
  · apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨B i, hin i, hB i, rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨v, hv, hne, rfl⟩
      exact (StandardTerms.memHeadSpan (k := k) (heads S B hB) _).mpr (cover v hv hne)

private theorem leadingTerm_neg_eq (S : TermOrder n s) (v : FreeModule k n s) (hv : v ≠ 0) :
    leadingTerm S (-v) (neg_ne_zero.mpr hv) = leadingTerm S v hv := by
  have sameSupport (t : Term n s) : t ∈ support (-v) ↔ t ∈ support v := by
    simp only [mem_support]
    change (-(v t.2)).coeff t.1 ≠ 0 ↔ (v t.2).coeff t.1 ≠ 0
    rw [MvPolynomial.coeff_neg, neg_ne_zero]
  have negHead := ModuleDefs.leadingTerm_spec S (-v) (neg_ne_zero.mpr hv)
  have posHead := ModuleDefs.leadingTerm_spec S v hv
  exact @le_antisymm _ S.order.toPartialOrder _ _
    (posHead.2 _ ((sameSupport _).mp negHead.1))
    (negHead.2 _ ((sameSupport _).mpr posHead.1))

theorem schreyerBasis : schreyerBasisType := by
  intro k _ n r s _effective o G hG hm hgb
  dsimp only
  let H := heads o G hG
  let P := SamePositionPair H
  let S := schreyerOrder o H
  let K := LinearMap.ker (relationMap G)
  constructor
  · classical
    have hex (p : P) := ModuleDivision.divisionTerminates o G hG hm
      (sVector o (G p.val.1) (G p.val.2) (hG p.val.1) (hG p.val.2) p.property.2)
    exact ⟨fun p => (hex p).choose, fun p => (hex p).choose_spec⟩
  intro runs valid
  classical
  let L := fun p : P => liftVector H p.val.1 p.val.2 (runs p)
  let R := fun p : P => pairRight H p.val.1 p.val.2
  have facts (p : P) : remainder (runs p) = 0 ∧ L p ∈ K ∧
      ∃ hp : L p ≠ 0, leadingTerm S (L p) hp = R p ∧ leadingCoefficient S (L p) hp = -1 :=
    pairLift o G hG hm hgb p.val.1 p.val.2 p.property.1 p.property.2 (runs p) (valid p)
  have cover (v : FreeModule k n s) (hvK : v ∈ K) (hv : v ≠ 0) :
      ∃ p : P, divides (R p) (leadingTerm S v hv) := by
    let t := leadingTerm S v hv
    obtain ⟨u, _, he, hi⟩ := maximalWeightCancellation o G hG hm v hv hvK
    have hpos := congrArg (fun w : Term n r => w.2) he
    exact ⟨⟨(u.2, t.2), hi, hpos⟩, pairHead_divides_of_weight_eq H he⟩
  -- The division theorem takes a Fin-indexed monic family.
  let : Fintype P := Fintype.ofFinite P
  let e := (Fintype.equivFin P).symm
  let B := fun i => -L (e i)
  have hL (p : P) : L p ≠ 0 := (facts p).2.2.choose
  have hB (i) : B i ≠ 0 := neg_ne_zero.mpr (hL (e i))
  have headB (i) : heads S B hB i = R (e i) :=
    (leadingTerm_neg_eq S (L (e i)) (hL (e i))).trans (facts (e i)).2.2.choose_spec.1
  have monicB (i) : leadingCoefficient S (B i) (hB i) = 1 := by
    change coefficient (-L (e i)) (heads S B hB i) = 1
    rw [show heads S B hB i = leadingTerm S (L (e i)) (hL (e i)) from
      leadingTerm_neg_eq S (L (e i)) (hL (e i))]
    let t := leadingTerm S (L (e i)) (hL (e i))
    change (-(L (e i) t.2)).coeff t.1 = 1
    rw [MvPolynomial.coeff_neg, show (L (e i) t.2).coeff t.1 = -1 from
      (facts (e i)).2.2.choose_spec.2, neg_neg]
  have ⟨gen, init⟩ := basisOfHeadCover S K B hB monicB
    (fun i => K.neg_mem (facts (e i)).2.1) (by
      intro v hvK hv
      obtain ⟨p, hp⟩ := cover v hvK hv
      refine ⟨e.symm p, ?_⟩
      simpa only [headB, Equiv.apply_symm_apply] using hp)
  refine ⟨facts, ?_, ?_, ?_⟩
  · change Submodule.span (Polynomial k n) (Set.range L) = K
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨p, rfl⟩
      exact (facts p).2.1
    · rw [← gen]
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_range_self (e i)))
  · change Submodule.span (Polynomial k n) (Set.range fun p : P => termVector (R p)) =
      initialSubmodule S K
    rw [← init]
    simp_rw [headB]
    exact congrArg (Submodule.span (Polynomial k n))
      ((e.surjective.range_comp (fun p => termVector (k := k) (R p))).symm)
  · intro shifts degrees hhom p
    exact pairHomogeneous o G hG hm shifts degrees hhom
      p.val.1 p.val.2 p.property.2 (runs p) (valid p)

end

end JointGeometry.GEO02.Schreyer
