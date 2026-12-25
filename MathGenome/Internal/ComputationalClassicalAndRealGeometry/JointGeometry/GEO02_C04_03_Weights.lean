import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C04_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C04_03_Weights
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.GEO02.Schreyer

open Specs.JointGeometry.GEO02.ModuleDefs
open Specs.JointGeometry.GEO02.ModuleDivision
open Specs.JointGeometry.GEO02.StandardTerms
open Specs.JointGeometry.GEO02.Schreyer

open private shift_divisor coefficient_shifted support_shifted support_sub coefficient_single support_single
  runs_zero mem_quotient_record recorded_monomial termDegree_shift
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C04_01_Divide
open private normal_eq_zero sum_quotients_mem from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C04_01

noncomputable section

variable {k : Type*} [Field k] {n r s : ℕ}

abbrev relationMap := @Specs.JointGeometry.GEO02.Schreyer.relationMap
abbrev liftVector := @Specs.JointGeometry.GEO02.Schreyer.liftVector

theorem orderComparison : orderComparisonType := ModuleDefs.schreyerOrder_lt_iff

theorem weighted_pairLeft (H : Fin s → Term n r) (i j : Fin s) :
    weightedTerm H (pairLeft H i j) = commonHead H i j :=
  shift_divisor ⟨rfl, fun a => (le_sup_left : (H i).1 ≤ (H i).1 ⊔ (H j).1) a⟩

theorem weighted_pairRight (H : Fin s → Term n r) (i j : Fin s)
    (hpos : (H i).2 = (H j).2) :
    weightedTerm H (pairRight H i j) = commonHead H i j :=
  shift_divisor ⟨hpos.symm, fun a => (le_sup_right : (H j).1 ≤ (H i).1 ⊔ (H j).1) a⟩

private theorem shiftedHeadBound (o : TermOrder n r) (f : FreeModule k n r)
    (hf : f ≠ 0) (a : Specs.JointGeometry.GEO02.ModuleDefs.Exponent n) {t : Term n r}
    (ht : t ∈ support (MvPolynomial.monomial a (1 : k) • f)) :
    o.order.le t (multiplyTerm a (leadingTerm o f hf)) := by
  obtain ⟨v, hv, rfl⟩ := support_shifted ht
  rcases @lt_or_eq_of_le _ o.order.toPartialOrder _ _ ((ModuleDefs.leadingTerm_spec o f hf).2 v hv) with h | rfl
  · exact @le_of_lt _ o.order.toPreorder _ _ (o.multiply_lt a _ _ h)
  · exact @le_rfl _ o.order.toPreorder _

theorem pairBounds : pairBoundsType := by
  intro k _ n r s o G hG hm i j hpos es run
  let H := heads o G hG
  let T := commonHead H i j
  let L := pairLeft H i j
  let R := pairRight H i j
  let p := MvPolynomial.monomial L.1 (1 : k) • G i
  let q := MvPolynomial.monomial R.1 (1 : k) • G j
  have wL : multiplyTerm L.1 (H i) = T := weighted_pairLeft H i j
  have wR : multiplyTerm R.1 (H j) = T := weighted_pairRight H i j hpos
  change Runs o G hG (p - q) es at run
  have hc₁ : coefficient p T = 1 := by
    change coefficient (MvPolynomial.monomial L.1 (1 : k) • G i) T = 1
    rw [← wL, coefficient_shifted, show coefficient (G i) (H i) = 1 from hm i, one_mul]
  have hc₂ : coefficient q T = 1 := by
    change coefficient (MvPolynomial.monomial R.1 (1 : k) • G j) T = 1
    rw [← wR, coefficient_shifted, show coefficient (G j) (H j) = 1 from hm j, one_mul]
  have hstrict : ∀ t ∈ support (p - q), o.order.lt t T := by
    intro t ht
    apply @lt_of_le_of_ne _ o.order.toPartialOrder
    · rcases support_sub p q ht with hp | hq
      · rw [← wL]
        exact shiftedHeadBound o (G i) (hG i) L.1 hp
      · rw [← wR]
        exact shiftedHeadBound o (G j) (hG j) R.1 hq
    · rintro rfl
      exact (mem_support _ _).mp ht
        (show coefficient p T - coefficient q T = 0 by rw [hc₁, hc₂, sub_self])
  refine ⟨hstrict, ?_⟩
  intro u hu
  by_cases hf : p - q = 0
  · rw [hf] at run
    have hes := runs_zero o G hG run
    exact False.elim ((mem_support _ _).mp hu (by simp [hes, quotients, coefficient]))
  · have hq := (ModuleDivision.divisionQuotientBound o G hG hm (p - q) es run hf u.2).2 u.1
      (MvPolynomial.mem_support_iff.mpr ((mem_support _ _).mp hu))
    exact @lt_of_le_of_lt _ o.order.toPreorder _ _ _ hq (hstrict _ (ModuleDefs.leadingTerm_spec o (p - q) hf).1)

theorem relationMap_termVector (G : Fin s → FreeModule k n r) (t : Term n s) :
    relationMap G (termVector t) = MvPolynomial.monomial t.1 (1 : k) • G t.2 := by
  classical
  change (∑ i, (termVector t : FreeModule k n s) i • G i) = _
  rw [Finset.sum_eq_single t.2]
  · simp [termVector]
  · intro i _ hi
    simp [termVector, hi]
  · simp

private theorem termVector_singleTerm (t : Term n s) :
    (termVector t : FreeModule k n s) = singleTerm t 1 := rfl

private theorem support_termVector {t u : Term n s}
    (h : u ∈ support (termVector t : FreeModule k n s)) : u = t := by
  rw [termVector_singleTerm] at h
  exact support_single h

theorem pairLift : pairLiftType := by
  intro k _ n r s o G hG hm hgb i j hij hpos es run
  let H := heads o G hG
  let L := pairLeft H i j
  let R := pairRight H i j
  let v := liftVector H i j es
  let f := sVector o (G i) (G j) (hG i) (hG j) hpos
  have hdiv := ModuleDivision.divisionCorrect o G hG hm f es run
  have hf : f ∈ generated G := by
    apply Submodule.sub_mem
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  have hrem : remainder es = 0 := by
    apply normal_eq_zero o G hG
    · obtain ⟨_, _, hinit⟩ := hgb
      exact hinit
    · have he : remainder es = f - ∑ l, quotients es l • G l := by
        rw [hdiv.1, add_sub_cancel_left]
      rw [he]
      exact Submodule.sub_mem _ hf (sum_quotients_mem G _)
    · exact hdiv.2.1
  refine ⟨hrem, ?_, ?_⟩
  · apply LinearMap.mem_ker.mpr
    change relationMap G (termVector L - termVector R - quotients es) = 0
    rw [map_sub, map_sub, relationMap_termVector, relationMap_termVector]
    change f - (∑ l, quotients es l • G l) = 0
    exact sub_eq_zero.mpr (by simpa only [hrem, add_zero] using hdiv.1)
  have hbound := (pairBounds o G hG hm i j hpos es run).2
  have hwL : weightedTerm H L = commonHead H i j := weighted_pairLeft H i j
  have hwR : weightedTerm H R = commonHead H i j := weighted_pairRight H i j hpos
  let O := schreyerOrder o H
  have hLR : O.order.lt L R :=
    (orderComparison o H L R).mpr (Or.inr ⟨hwL.trans hwR.symm, hij⟩)
  have hq : ∀ t ∈ support (quotients es : FreeModule k n s), O.order.lt t R := by
    intro t ht
    apply (orderComparison o H t R).mpr
    exact Or.inl (hwR.symm ▸ hbound t ht)
  have hqR : coefficient (quotients es : FreeModule k n s) R = 0 := by
    by_contra h
    exact @lt_irrefl _ O.order.toPreorder R (hq R ((mem_support _ _).mpr h))
  have hcoeff : coefficient v R = -1 := by
    have hne : R ≠ L := fun he => (ne_of_lt hij) (congrArg Prod.snd he).symm
    change coefficient (termVector L : FreeModule k n s) R -
      coefficient (termVector R : FreeModule k n s) R -
      coefficient (quotients es : FreeModule k n s) R = -1
    simp [termVector_singleTerm, coefficient_single, hne, hqR]
  have hv : v ≠ 0 := by
    intro he
    rw [he] at hcoeff
    simp [coefficient] at hcoeff
  have hmem : R ∈ support v := (mem_support _ _).mpr (hcoeff ▸ neg_ne_zero.mpr one_ne_zero)
  have hmax : ∀ t ∈ support v, O.order.le t R := by
    intro t ht
    rcases support_sub (termVector L - termVector R) (quotients es) ht with hp | hp
    · rcases support_sub (termVector L) (termVector R) hp with h | h
      · exact (support_termVector h).symm ▸ @le_of_lt _ O.order.toPreorder _ _ hLR
      · exact (support_termVector h).symm ▸ @le_rfl _ O.order.toPreorder _
    · exact @le_of_lt _ O.order.toPreorder _ _ (hq t hp)
  have hs := ModuleDefs.leadingTerm_spec O v hv
  have hlead : leadingTerm O v hv = R :=
    @le_antisymm _ O.order.toPartialOrder _ _ (hmax _ hs.1) (hs.2 _ hmem)
  refine ⟨hv, hlead, ?_⟩
  change coefficient v (leadingTerm O v hv) = -1
  rwa [hlead]

theorem pairHomogeneous : pairHomogeneousType := by
  intro k _ n r s o G hG hm shifts degrees hgen i j hpos es run
  let H := heads o G hG
  let T := commonHead H i j
  let L := pairLeft H i j
  let R := pairRight H i j
  let d := termDegree shifts T
  let p := MvPolynomial.monomial L.1 (1 : k) • G i
  let q := MvPolynomial.monomial R.1 (1 : k) • G j
  change Runs o G hG (p - q) es at run
  have hhead (l : Fin s) : termDegree shifts (H l) = degrees l :=
    hgen l _ (ModuleDefs.leadingTerm_spec o (G l) (hG l)).1
  have hweight (t : Term n s) : termDegree shifts (weightedTerm H t) = termDegree degrees t := by
    change termDegree shifts (multiplyTerm t.1 (H t.2)) = termDegree degrees t
    rw [termDegree_shift, hhead]
    rfl
  have hL : termDegree degrees L = d :=
    (hweight L).symm.trans (congrArg (termDegree shifts) (weighted_pairLeft H i j))
  have hR : termDegree degrees R = d :=
    (hweight R).symm.trans (congrArg (termDegree shifts) (weighted_pairRight H i j hpos))
  have hproduct (t : Term n s) :
      isHomogeneous shifts (termDegree degrees t) (MvPolynomial.monomial t.1 (1 : k) • G t.2) := by
    intro u hu
    obtain ⟨w, hw, rfl⟩ := support_shifted hu
    rw [termDegree_shift, hgen _ _ hw]
    rfl
  have hp : isHomogeneous shifts d p := hL ▸ hproduct L
  have hq : isHomogeneous shifts d q := hR ▸ hproduct R
  have hs : isHomogeneous shifts d (p - q) :=
    fun t ht => (support_sub p q ht).elim (hp t) (hq t)
  have hentries := (ModuleDivision.divisionHomogeneous o G hG hm shifts d degrees
    (p - q) es hgen hs run).1
  have hquot : isHomogeneous degrees d (quotients es : FreeModule k n s) := by
    rintro ⟨a, l⟩ ht
    have ha : a ∈ (quotients es l).support :=
      MvPolynomial.mem_support_iff.mpr ((mem_support _ _).mp ht)
    obtain ⟨b, hb, ha⟩ := mem_quotient_record es l a ha
    obtain ⟨a', c, rfl⟩ := recorded_monomial o G hG run l b hb
    have hc := MvPolynomial.mem_support_iff.mp ha
    rw [MvPolynomial.coeff_monomial] at hc
    split at hc
    · rename_i he
      subst a'
      have hmem : multiplyTerm a (H l) ∈
          support (contribution G (Sum.inl (l, MvPolynomial.monomial a c))) := by
        apply (mem_support _ _).mpr
        change coefficient (MvPolynomial.monomial a c • G l) (multiplyTerm a (H l)) ≠ 0
        rwa [coefficient_shifted, show coefficient (G l) (H l) = 1 from hm l, mul_one]
      exact (hweight (a, l)).symm.trans (hentries _ hb _ hmem)
    · exact (hc rfl).elim
  refine ⟨hs, ?_⟩
  intro t ht
  rcases support_sub (termVector L - termVector R) (quotients es) ht with h | h
  · rcases support_sub (termVector L) (termVector R) h with h | h
    · exact (support_termVector h).symm ▸ hL
    · exact (support_termVector h).symm ▸ hR
  · exact hquot t h

end

end JointGeometry.GEO02.Schreyer
