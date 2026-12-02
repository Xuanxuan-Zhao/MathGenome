import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subdirect.Monolith
import Mathlib.SetTheory.Cardinal.NatCard
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.CrucialRectangularityAtRank
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.SingleCrucialTable
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.RowCover
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialWeakening
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.MinimumDividingArcConsistency
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.SingleCrucialTable
/-! Rectangularity in the dividing-descent case of V214, conditional on V211. -/

namespace TopicsUA.CSP

open UniversalAlgebra
open CrucialRectangularityAtRankSpec (capRank)
open OperationIdentitiesSpec (signature)
open Strong.StepsSpec
open private arcConsistentCap_iff from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.MinimumDividingArcConsistency
open private solvableWith_caps_iff from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialWeakening

section MinimalCap

universe u

variable {A : Type u} [Finite A] {n : ℕ} {M : Algebra (signature n) A}

private theorem dividing_cap_at {B : Set A} {a : A} (ha : a ∈ B)
    {σ : Congruence M} (hσ : divides () σ B) :
    dividingStep () .D σ (B ∩ σ.quotientMap ⁻¹' {σ.quotientMap a}) B :=
  ⟨hσ, hσ.2.1, ⟨a, ha, rfl⟩, ⟨_, rfl⟩⟩

/-- Intersect the classes containing the selected value for every dividing
congruence of the parent cap. Any nonempty multiple cap inside this intersection
meets the selected class for each of its defining congruences. -/
private theorem exists_minimal_dividing_cap {B : Set A} {a : A}
    (hB : isStrong M () B) (ha : a ∈ B) :
    ∃ V : Set A, a ∈ V ∧ V ⊆ B ∧ isWeakStep (M := M) () (.multiple .D) V B ∧
      (∀ W : Set A, W.Nonempty → isWeakStep (M := M) () (.multiple .D) W B →
        W ⊆ V → W = V) ∧
      ∀ σ : Congruence M, divides () σ B → V ⊆ B ∩ σ.quotientMap ⁻¹' {σ.quotientMap a} := by
  classical
  let := Congruence.finite M
  let K := {σ : Congruence M // divides () σ B}
  let := Fintype.ofFinite K
  let e := (Fintype.equivFin K).symm
  let cut (σ : Congruence M) : Set A := B ∩ σ.quotientMap ⁻¹' {σ.quotientMap a}
  let V := B ∩ ⋂ i, cut (e i).val
  have hsub : V ⊆ B := Set.inter_subset_left
  have hVa : a ∈ V := ⟨ha, Set.mem_iInter.mpr (fun _ => ⟨ha, rfl⟩)⟩
  have hcuts (σ : Congruence M) (hσ : divides () σ B) : V ⊆ cut σ := by
    intro b hb
    have h := Set.mem_iInter.mp hb.2 (e.symm ⟨σ, hσ⟩)
    simpa only [e.apply_symm_apply] using h
  obtain ⟨chain⟩ := hB
  have hBsub : nonemptySubalgebra M B := chain.last ▸ chain.subalgebra (Fin.last chain.length)
  refine ⟨V, hVa, hsub, ?_, ?_, hcuts⟩
  · by_cases he : V = B
    · exact Or.inl ⟨he, chain.ambient, hBsub⟩
    · have hstep (i) : dividingStep () .D (e i).val (cut (e i).val) B :=
        dividing_cap_at ha (e i).property
      have hclosed : IsSubuniverse M V := by
        intro s t ht
        refine ⟨hBsub.1 s t (fun j => (ht j).1), Set.mem_iInter.mpr (fun i => ?_)⟩
        have hactual : Strong.IsDividingStep () .D (e i).val (cut (e i).val) B := hstep i
        have hcut := hactual.properSubalgebra.1.1
        exact hcut s t (fun j => Set.mem_iInter.mp (ht j).2 i)
      have hproper : properSubalgebra M V B := ⟨⟨hclosed, ⟨a, hVa⟩⟩, lt_of_le_of_ne hsub he⟩
      exact Or.inr ⟨chain.ambient, hBsub.1, hproper, Fintype.card K, (fun i => (e i).val),
        (fun i => cut (e i).val), hstep, rfl⟩
  · intro W hW hstep hWV
    apply Set.Subset.antisymm hWV
    rcases hstep with ⟨rfl, _, _⟩ | hstep
    · exact hsub
    obtain ⟨m, τ, C, hC, hWdef⟩ := hstep.2.2.2
    obtain ⟨b, hb⟩ := hW
    have hbV := hWV hb
    rw [hWdef] at hb ⊢
    intro c hc
    refine ⟨hsub hc, Set.mem_iInter.mpr (fun i => ?_)⟩
    obtain ⟨q, hq⟩ := (hC i).2.2.2
    have hbq : (τ i).quotientMap b = q := by
      have hbC := Set.mem_iInter.mp hb.2 i
      rw [hq] at hbC
      exact hbC.2
    have hba : (τ i).quotientMap b = (τ i).quotientMap a := (hcuts (τ i) (hC i).1 hbV).2
    have hca : (τ i).quotientMap c = (τ i).quotientMap a := (hcuts (τ i) (hC i).1 hc).2
    rw [hq]
    exact ⟨hsub hc, hca.trans (hba.symm.trans hbq)⟩

end MinimalCap

section Instances

universe u v

variable {X : Type v} {D : X → Type u} {n : ℕ}
variable {A : ∀ x, Algebra (signature n) (D x)}

private theorem capRank_lt_of_ssubset [Finite X] [∀ x, Finite (D x)]
    {U W : ∀ x, Set (D x)}
    (hsub : ∀ x, W x ⊆ U x) {z : X} (hz : W z ⊂ U z) :
    capRank W < capRank U := by
  classical
  let := Fintype.ofFinite X
  unfold capRank
  apply Finset.sum_lt_sum
  · intro x _
    exact Nat.card_le_card_of_injective (Set.inclusion (hsub x)) (Set.inclusion_injective _)
  · exact ⟨z, Finset.mem_univ _, (Set.toFinite (U z)).card_lt_card hz⟩

private theorem rows_cap_nonempty_of_holds {Q : Table D} {W : ∀ x, Set (D x)}
    {a : ∀ x, D x} (ha : ∀ x, a x ∈ W x) (hQ : Q.holds a) :
    (Q.cap W).rows.Nonempty :=
  ⟨fun i => ⟨a i.val, ha i.val⟩, hQ⟩

variable [∀ x, Finite (D x)]

private theorem crucial_singleton_of_empty_cap {I : TableInstance D} (k : I.Index)
    {W : ∀ x, Set (D x)} {a : ∀ x, D x} (ha : ∀ x, a x ∈ W x)
    (hsol : a ∈ (I.replaceByWeakenings A k).solutions)
    (hempty : ((I.table k).cap W).rows = ∅)
    (hnd : ∀ i : (I.table k).scope, ¬ (I.table k).Dummy i) :
    (⟨[I.table k]⟩ : TableInstance D).Crucial A W := by
  let J : TableInstance D := ⟨[I.table k]⟩
  let j : J.Index := ⟨0, Nat.zero_lt_one⟩
  have hj : ∀ l : J.Index, l = j := fun l => Fin.ext (Nat.lt_one_iff.mp l.isLt)
  have hw := ((I.replaceByWeakenings_solutions_iff A k a).mp hsol).2
  refine ⟨⟨j⟩, fun l => ?_⟩
  rw [hj l]
  refine ⟨?_, ?_, hnd⟩
  · intro hs
    obtain ⟨b, hb, hcap⟩ := (J.cap_solvable_iff W).mp hs
    exact ((rows_cap_nonempty_of_holds hcap (hb j)).ne_empty hempty)
  · apply ((J.replaceByWeakenings A j).cap_solvable_iff W).mpr
    refine ⟨a, (J.replaceByWeakenings_solutions_iff A j a).mpr ⟨?_, hw⟩, ha⟩
    exact fun l hn => (hn (hj l)).elim

private theorem scope_nonempty_of_crucial_rows_nonempty
    {J : TableInstance D} {W : ∀ x, Set (D x)} (hJ : J.Crucial A W)
    (hrows : ∀ j : J.Index, (J.table j).rows.Nonempty) (j : J.Index) :
    (J.table j).scope.Nonempty := by
  by_contra hn
  obtain ⟨a, hsol, ha⟩ :=
    ((J.replaceByWeakenings A j).cap_solvable_iff W).mp (hJ.2 j).2.1
  have hother := ((J.replaceByWeakenings_solutions_iff A j a).mp hsol).1
  obtain ⟨r, hr⟩ := hrows j
  apply (hJ.2 j).1
  refine (J.cap_solvable_iff W).mpr ⟨a, fun l => ?_, ha⟩
  by_cases h : l = j
  · subst l
    have eq : (fun i : (J.table j).scope => a i.val) = r := by
      funext i
      exact (hn ⟨i.val, i.property⟩).elim
    change (fun i : (J.table j).scope => a i.val) ∈ (J.table j).rows
    rw [eq]
    exact hr
  · exact hother l h

end Instances

theorem crucialRectangularityAtRank_conditional.{u, v}
    (singleTable : SingleCrucialTableSpec.singleCrucialTable.{u, v}) :
    CrucialRectangularityAtRankSpec.crucialRectangularityAtRank.{u, v} := by
  classical
  intro X D n I
  let := I.finiteVariables
  let := I.finiteDomain
  let := I.nonemptyDomain
  intro f U hcomp hcycle hirr hscope hstrong harc hcruc hfree hproper hbelow k
  let P := I.toTableInstance
  let A := domainAlgebras f
  obtain ⟨z, σ, B, hB⟩ := hproper
  have hrow : ∀ l : P.Index, (P.table l).rows.Nonempty :=
    P.rows_nonempty_of_arcConsistent I.nonemptyDomain hcycle.1 (fun l h =>
      ((hscope l).ne_empty h).elim)
  have hspecial : SpecialWNUFamily f :=
    ⟨(hstrong z).some.ambient.2.1.1, fun x => (hstrong x).some.ambient.2⟩
  have hsfree (x : X) (hU : IsSubuniverse (A x) (U x)) : sFree () hU := by
    intro G hG hsim
    obtain ⟨hsub, habs⟩ := hsim.1
    have hfull := (hfree x hU).1 _ habs
    apply (ne_of_lt hG)
    refine Set.Subset.antisymm hsub (fun b hb => ?_)
    have hmem : (⟨b, hb⟩ : U x) ∈ subsetIn G (U x) := hfull ▸ Set.mem_univ _
    exact hmem
  have hk := hcruc.2 k
  obtain ⟨a, ha, haU⟩ := ((P.replaceByWeakenings A k).cap_solvable_iff U).mp hk.2.1
  choose W haW hsub hmultiple hminimal hclass using
    fun x => exists_minimal_dividing_cap (hstrong x) (haU x)
  have hWne (x : X) : (W x).Nonempty := ⟨a x, haW x⟩
  have hWstrongIn (x : X) : isStrongIn (A x) () (W x) (U x) := by
    obtain ⟨c, _⟩ := Strong.multiple_step_chain (hstrong x) (hmultiple x)
    exact ⟨c⟩
  have hWstrong (x : X) : isStrong (A x) () (W x) :=
    Strong.IsStrongIn.trans (hWstrongIn x) (hstrong x)
  have hcut : Strong.IsDividingStep () .D σ
      (U z ∩ σ.quotientMap ⁻¹' {σ.quotientMap (a z)}) (U z) :=
    dividing_cap_at (haU z) hB.1
  have hWrank : capRank W < capRank U :=
    capRank_lt_of_ssubset hsub (lt_of_le_of_lt (hclass z σ hB.1) hcut.properSubalgebra.2)
  have hWfail : ¬ (P.cap W).Solvable := by
    intro h
    obtain ⟨b, hb, hbW⟩ := (P.cap_solvable_iff W).mp h
    exact hk.1 ((P.cap_solvable_iff U).mpr ⟨b, hb, fun x => hsub x (hbW x)⟩)
  have hrect : (P.table k).Rectangular := by
    rcases TableInstance.minimumDividingArcConsistency I A U W .D hcomp hcycle.1 hstrong
      harc hsfree (fun x => ⟨hWne x, hmultiple x, hminimal x⟩) with ⟨j, hEmpty⟩ | hWarc
    · have hj : j = k := by
        by_contra hne
        have hjholds := ((P.replaceByWeakenings_solutions_iff A k a).mp ha).1 j hne
        exact (rows_cap_nonempty_of_holds haW hjholds).ne_empty hEmpty
      subst j
      have hsingle := crucial_singleton_of_empty_cap k haW ha hEmpty hk.2.2
      have hQarc := (arcConsistentCap_iff U).mp harc k
      exact (singleTable (P.table k) A U W .D (hcomp k) (hcycle.1 k) hstrong
        hQarc hmultiple hsingle).1
    · obtain ⟨J, _, _, hJc, hdesc, hJcruc⟩ :=
        P.exists_crucial_descendant A W hWne hcomp hWfail
      let K : AmbientTableInstance D := ⟨J, I.finiteVariables, I.finiteDomain, I.nonemptyDomain⟩
      have hancestor (j : J.Index) :
          ∃ l : P.Index, ∃ hs : (J.table j).scope ⊆ (P.table l).scope,
            ∀ r ∈ (P.table l).rows, Table.restrictTuple hs r ∈ (J.table j).rows := by
        obtain ⟨l, hs, hmem⟩ := hdesc.occurrence j
        exact ⟨l, hs, fun r hr => hmem ⟨r, hr, rfl⟩⟩
      obtain ⟨hJcycle, hJirr⟩ :=
        TableInstance.weakening_preserves_supported_incidence_consistency I K
          hancestor hcycle hirr hrow
      have hJrows (j : J.Index) : (J.table j).rows.Nonempty := by
        obtain ⟨l, hs, hmem⟩ := hancestor j
        obtain ⟨r, hr⟩ := hrow l
        exact ⟨_, hmem r hr⟩
      have hJscope := scope_nonempty_of_crucial_rows_nonempty hJcruc hJrows
      have hJarc := P.arcConsistentCap_of_descendant W hdesc hWarc
      have hJfail : ¬ (J.cap W).Solvable := (hJcruc.2 hJcruc.1.some).1
      have hkeep := P.mem_of_replacement_solvable A {b | ∀ x, b x ∈ W x} k hk.2.2 hJc hdesc
        ⟨a, haW, ha⟩ (fun hs => hJfail ((solvableWith_caps_iff W).mp hs))
      obtain ⟨l, hl⟩ := List.mem_iff_get.mp hkeep
      have hJrect := (hbelow K f W hJc hJcycle hJirr hJscope hWstrong hJarc hJcruc hWrank).1 l
      exact hl ▸ hJrect
  refine ⟨hrect, fun i => ?_⟩
  have hcritical := TableInstance.CrucialTable.critical P A U k (hcomp k) hk
  exact Table.rowCongruences_irreducible f (P.table k) hspecial hcritical (hcycle.1 k)
    hrect.rectangularAt hk.2.2 i

end TopicsUA.CSP

universe v8_closure_d98507514f883400_u0 v8_closure_d98507514f883400_u1
theorem _root_.«TopicsUA».«CSP».«crucialRectangularityAtRank» : _root_.«TopicsUA».«CSP».«CrucialRectangularityAtRankSpec».«crucialRectangularityAtRank».{v8_closure_d98507514f883400_u0, v8_closure_d98507514f883400_u1} :=
  @_root_.«TopicsUA».«CSP».«crucialRectangularityAtRank_conditional».{v8_closure_d98507514f883400_u0, v8_closure_d98507514f883400_u1} (@_root_.«TopicsUA».«CSP».«singleCrucialTable».{v8_closure_d98507514f883400_u0, v8_closure_d98507514f883400_u1})
