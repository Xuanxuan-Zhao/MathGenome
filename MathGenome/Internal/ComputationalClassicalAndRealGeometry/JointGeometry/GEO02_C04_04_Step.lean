import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C04_04_Step
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C04_03
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Finset.Sort

namespace JointGeometry.GEO02.ResolutionStep

open Specs.JointGeometry.GEO02.ModuleDefs
open Specs.JointGeometry.GEO02.ModuleDivision
open Specs.JointGeometry.GEO02.StandardTerms
open Specs.JointGeometry.GEO02.Schreyer
open Specs.JointGeometry.GEO02.ResolutionStep

open private basisOfHeadCover leadingTerm_neg_eq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C04_03

noncomputable section

private abbrev keyOrder {s : ℕ} (key : Fin s → ℕ) : LinearOrder (Fin s) :=
  LinearOrder.lift' (fun i => toLex (key i, i)) (fun _ _ h => congrArg (fun p => (ofLex p).2) h)

private theorem key_le {s : ℕ} (key : Fin s → ℕ) {i j : Fin s}
    (h : (keyOrder key).le i j) : key i ≤ key j := by
  change Prod.Lex (· < ·) (· ≤ ·) (key i, i) (key j, j) at h
  rw [Prod.lex_def] at h
  rcases h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

private theorem divides_trans {n r : ℕ} {u v w : Term n r}
    (huv : divides u v) (hvw : divides v w) : divides u w :=
  ⟨huv.1.trans hvw.1, fun a => (huv.2 a).trans (hvw.2 a)⟩

private theorem head_eq_of_divides_of_sum_le {n r : ℕ} {u v : Term n r}
    (h : divides u v) (hs : (∑ a : Fin n, v.1 a) ≤ ∑ a : Fin n, u.1 a) : u = v := by
  refine Prod.ext (Finsupp.ext fun a => ?_) h.1
  apply le_antisymm (h.2 a)
  by_contra! hlt
  exact (not_lt_of_ge hs) (Finset.sum_lt_sum
    (fun b _ => h.2 b) ⟨a, Finset.mem_univ a, hlt⟩)

private theorem orderedMinimalHeads {n r s : ℕ} (H : Fin s → Term n r) (key : Term n r → ℕ) :
    ∃ (m : ℕ) (e : Fin m ↪ Fin s),
      (∀ i, ∃ b, divides (H (e b)) (H i)) ∧
      IncomparableHeads (fun b => H (e b)) ∧
      Monotone (fun b => key (H (e b))) := by
  classical
  let d (i : Fin s) : ℕ := ∑ a : Fin n, (H i).1 a
  let D := keyOrder d
  let retained (i : Fin s) : Prop := ∀ j, divides (H j) (H i) → D.le i j
  have cover (i : Fin s) : ∃ b, retained b ∧ divides (H b) (H i) := by
    let := D
    let divisors := Finset.univ.filter fun u => divides (H u) (H i)
    have nonempty : divisors.Nonempty :=
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, fun _ => le_rfl⟩⟩
    let b := divisors.min' nonempty
    have hb : divides (H b) (H i) :=
      (Finset.mem_filter.mp (divisors.min'_mem nonempty)).2
    refine ⟨b, ?_, hb⟩
    intro j hj
    exact divisors.min'_le j (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, divides_trans hj hb⟩)
  have incomparable {i j : Fin s} (hi : retained i) (hj : retained j)
      (hij : divides (H i) (H j)) : i = j := by
    have hji := hj i hij
    have he := head_eq_of_divides_of_sum_le hij (key_le d hji)
    have hback : divides (H j) (H i) := by
      rw [he]
      exact ⟨rfl, fun _ => le_rfl⟩
    exact @le_antisymm _ D.toPartialOrder _ _ (hi j hback) hji
  let : LinearOrder (Fin s) := keyOrder (fun i => key (H i))
  let selected := Finset.univ.filter retained
  let e := selected.orderEmbOfFin (k := selected.card) rfl
  have hmem (i : Fin selected.card) : retained (e i) :=
    (Finset.mem_filter.mp (selected.orderEmbOfFin_mem rfl i)).2
  refine ⟨selected.card, e.toEmbedding, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨b, hb, hd⟩ := cover i
    have h : b ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
    obtain ⟨a, rfl⟩ := h
    exact ⟨a, hd⟩
  · intro i j hij hd
    exact hij (e.injective (incomparable (hmem i) (hmem j) hd))
  · intro i j hij
    exact key_le (fun a => key (H a)) (show (keyOrder (fun a => key (H a))).le
      (e i) (e j) from e.map_rel_iff.mpr hij)

theorem pruneBasis : pruneBasisType := by
  intro k _ n r s o G hG hm hgb key
  let H := heads o G hG
  obtain ⟨m, e, cover, antichain, sorted⟩ := orderedMinimalHeads H key
  let B := fun i => G (e i)
  have hB (i : Fin m) : B i ≠ 0 := hG (e i)
  have hmB (i : Fin m) : leadingCoefficient o (B i) (hB i) = 1 := hm (e i)
  have hin (i : Fin m) : B i ∈ generated G := Submodule.subset_span (Set.mem_range_self (e i))
  have initial : generated (fun i => termVector (k := k) (H i)) =
      initialSubmodule o (generated G) := hgb.choose_spec.2
  have hc (v : FreeModule k n r) (hv : v ∈ generated G) (hne : v ≠ 0) :
      ∃ i, divides (heads o B hB i) (leadingTerm o v hne) := by
    have ht : termVector (leadingTerm o v hne) ∈ initialSubmodule o (generated G) :=
      Submodule.subset_span ⟨v, hv, hne, rfl⟩
    rw [← initial] at ht
    obtain ⟨i, hi⟩ := (JointGeometry.GEO02.StandardTerms.memHeadSpan (k := k) H _).mp ht
    obtain ⟨b, hb⟩ := cover i
    exact ⟨b, divides_trans hb hi⟩
  obtain ⟨hspan, hinit⟩ := basisOfHeadCover o (generated G) B hB hmB hin hc
  exact ⟨m, e, ⟨hB, hspan, hinit⟩, fun i => ⟨hB i, hmB i⟩, cover, antichain, sorted,
    fun _ _ h i => h (e i)⟩

private theorem pairRight_omitsPrefix {n r s : ℕ} (H : Fin s → Term n r)
    (j : Fin n) (p : SamePositionPair H) (hOmit : ∀ i, OmitsPrefix j.val (H i))
    (ordered : (H p.val.1).1 j ≤ (H p.val.2).1 j) :
    OmitsPrefix (j.val + 1) (pairRight H p.val.1 p.val.2) := by
  intro a ha
  change (((H p.val.1).1 ⊔ (H p.val.2).1) - (H p.val.2).1) a = 0
  rw [Finsupp.tsub_apply, Finsupp.sup_apply]
  by_cases hlt : a.val < j.val
  · simp [hOmit _ a hlt]
  · have h : a = j := Fin.ext (by omega)
    subst a
    exact Nat.sub_eq_zero_of_le (sup_le ordered le_rfl)

theorem schreyerStep : schreyerStepType := by
  intro k _ n r s effective o G hG hm hgb j
  dsimp only
  intro hOmit ordered
  let H := heads o G hG
  let P := SamePositionPair H
  let S := schreyerOrder o H
  let K := LinearMap.ker (relationMap G)
  obtain ⟨existsRuns, certify⟩ := JointGeometry.GEO02.Schreyer.schreyerBasis effective o G hG hm hgb
  refine ⟨existsRuns, ?_⟩
  intro runs valid
  obtain ⟨facts, gen, init, hom⟩ := certify runs valid
  classical
  let L (p : P) := liftVector H p.val.1 p.val.2 (runs p)
  let R (p : P) := pairRight H p.val.1 p.val.2
  let : Fintype P := Fintype.ofFinite P
  let e := (Fintype.equivFin P).symm
  let B (i : Fin (Fintype.card P)) := -L (e i)
  have hL (p : P) : L p ≠ 0 := (facts p).2.2.choose
  have hB (i : Fin (Fintype.card P)) : B i ≠ 0 := neg_ne_zero.mpr (hL (e i))
  have headB (i : Fin (Fintype.card P)) : leadingTerm S (B i) (hB i) = R (e i) :=
    (leadingTerm_neg_eq S (L (e i)) (hL (e i))).trans (facts (e i)).2.2.choose_spec.1
  have leadNeg (i : Fin (Fintype.card P)) :
      leadingTerm S (B i) (hB i) = leadingTerm S (L (e i)) (hL (e i)) :=
    leadingTerm_neg_eq S (L (e i)) (hL (e i))
  have monicB (i : Fin (Fintype.card P)) : leadingCoefficient S (B i) (hB i) = 1 := by
    unfold leadingCoefficient
    rw [leadNeg]
    let t := leadingTerm S (L (e i)) (hL (e i))
    change (-(L (e i) t.2)).coeff t.1 = 1
    rw [MvPolynomial.coeff_neg, show (L (e i) t.2).coeff t.1 = -1 from
      (facts (e i)).2.2.choose_spec.2, neg_neg]
  refine ⟨_, e, ⟨hB, ?_, ?_⟩, ?_, ?_⟩
  · change generated B = K
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact K.neg_mem (facts (e i)).2.1
    · change Submodule.span (Polynomial k n) (Set.range L) = K at gen
      rw [← gen]
      apply Submodule.span_le.mpr
      rintro _ ⟨p, rfl⟩
      have hp : B (e.symm p) ∈ generated B := Submodule.subset_span (Set.mem_range_self _)
      have hneg := (generated B).neg_mem hp
      change -(-L (e (e.symm p))) ∈ generated B at hneg
      rw [Equiv.apply_symm_apply, neg_neg] at hneg
      exact hneg
  · change generated (fun i => termVector (k := k) (leadingTerm S (B i) (hB i))) =
      initialSubmodule S K
    simp_rw [headB]
    exact (congrArg (Submodule.span (Polynomial k n))
      (e.surjective.range_comp (fun p => termVector (k := k) (R p)))).trans init
  · intro i
    refine ⟨(facts (e i)).1, hB i, monicB i, headB i, ?_⟩
    rw [headB]
    exact pairRight_omitsPrefix H j (e i) hOmit (ordered (e i))
  · intro shifts degrees hhom i t ht
    apply (hom shifts degrees hhom (e i)).2 t
    rw [mem_support] at ht ⊢
    change (-(L (e i) t.2)).coeff t.1 ≠ 0 at ht
    rwa [MvPolynomial.coeff_neg, neg_ne_zero] at ht

theorem lastVariable : lastVariableType := by
  intro k _ n r s o G hG hm j
  dsimp only
  intro last hOmit incomparable
  let H := heads o G hG
  have noPair (p : SamePositionPair H) : False := by
    obtain ⟨⟨a, b⟩, hab, pos⟩ := p
    change a < b at hab
    change (H a).2 = (H b).2 at pos
    have compare {u v : Fin s} (hp : (H u).2 = (H v).2)
        (hle : (H u).1 j ≤ (H v).1 j) : divides (H u) (H v) := by
      refine ⟨hp, fun x => ?_⟩
      by_cases hx : x.val < j.val
      · rw [hOmit u x hx, hOmit v x hx]
      · have he : x = j := Fin.ext (by have := x.isLt; omega)
        simpa only [he] using hle
    rcases le_total ((H a).1 j) ((H b).1 j) with h | h
    · exact incomparable hab.ne (compare pos h)
    · exact incomparable hab.ne' (compare pos.symm h)
  refine ⟨⟨noPair⟩, le_antisymm ?_ bot_le⟩
  intro v hv
  rw [Submodule.mem_bot]
  by_contra hn
  obtain ⟨u, _, hw, hi⟩ := JointGeometry.GEO02.Schreyer.maximalWeightCancellation o G hG hm v hn hv
  let t := leadingTerm (schreyerOrder o H) v hn
  have hpos := congrArg (fun x : Term n r => x.2) hw
  exact noPair ⟨(u.2, t.2), hi, hpos⟩

end

end JointGeometry.GEO02.ResolutionStep
