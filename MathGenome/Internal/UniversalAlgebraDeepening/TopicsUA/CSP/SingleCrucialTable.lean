import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.SingleCrucialTable
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.RectangularCrucialTable
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.SeparatingCongruences
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialInstanceDefinitions
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.RowCover
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.FailingStrongCaps
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.MultipleRestrictions

import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.RectangularCrucialTable
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.SeparatingCongruences
namespace TopicsUA.CSP

open UniversalAlgebra Strong.StepsSpec FailingStrongCapsSpec
open OperationIdentitiesSpec (signature)
open Strong.SurjectivePreimagesSpec (relationProjection relationRestriction)
open private rowCongruence_irreducible expandedRows expandedRows_strictWeakening
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.RowCover
open private chainDomain_mono strongInOfChainIndices from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.ChainSaturation

universe u v

section TableCaps

variable {X : Type v} {D : X → Type u} [∀ x, Finite (D x)] {n : ℕ}
  {Q : Table D} {A : ∀ x, Algebra (signature n) (D x)} {V : ∀ x, Set (D x)}

private theorem crucialSingletonData
    (h : (⟨[Q]⟩ : TableInstance D).Crucial A V) (hV : ∀ x, (V x).Nonempty) :
    (¬ Meets Q.rows (fun i : Q.scope => V i.val)) ∧
    (∃ a : ScopeTuple D Q.scope, (∀ i, a i ∈ V i.val) ∧ a ∈ Q.weakeningRows A) ∧
    ∀ i : Q.scope, ¬ Q.Dummy i := by
  classical
  let I : TableInstance D := ⟨[Q]⟩
  let k : I.Index := ⟨0, Nat.zero_lt_succ 0⟩
  obtain ⟨hfail, hrestore, hdummy⟩ := h.2 k
  refine ⟨?_, ?_, hdummy⟩
  · rintro ⟨r, hr, hcap⟩
    let a (x : X) : D x := if hx : x ∈ Q.scope then r ⟨x, hx⟩ else (hV x).some
    apply hfail
    apply (I.cap_solvable_iff V).2
    refine ⟨a, (I.mem_solutions_iff a).2 ?_, fun x => ?_⟩
    · intro T hT
      have he : T = Q := List.mem_singleton.mp hT
      subst T
      have har : (fun i : Q.scope => a i.val) = r := by
        funext i
        simp [a, i.property]
      change (fun i : Q.scope => a i.val) ∈ Q.rows
      rwa [har]
    · by_cases hx : x ∈ Q.scope
      · simpa [a, hx] using hcap ⟨x, hx⟩
      · simpa [a, hx] using (hV x).some_mem
  · obtain ⟨a, ha, hcap⟩ := ((I.replaceByWeakenings A k).cap_solvable_iff V).1 hrestore
    exact ⟨fun i => a i.val, fun i => hcap i.val,
      ((I.replaceByWeakenings_solutions_iff A k a).1 ha).2⟩

omit [∀ x, Finite (D x)] in
private theorem meetsOnProperScope (hc : Q.Compatible A)
    (hdummy : ∀ i : Q.scope, ¬ Q.Dummy i)
    (a : ScopeTuple D Q.scope) (ha : ∀ i, a i ∈ V i.val)
    (hw : a ∈ Q.weakeningRows A) {J : Finset X} (hJ : J ⊂ Q.scope) :
    ∃ r ∈ Q.rows, ∀ i : Q.scope, i.val ∈ J → r i ∈ V i.val := by
  classical
  let P := Q.project J hJ.le
  let W := (P.cylinder Q.scope hJ.le).rows
  have hsub : Q.rows ⊆ W := fun r hr => ⟨r, hr, rfl⟩
  have hstrict : Q.rows ⊂ W := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
    intro he
    obtain ⟨x, hx, hxJ⟩ := Finset.exists_of_ssubset hJ
    let i : Q.scope := ⟨x, hx⟩
    apply hdummy i
    apply (Q.supports_iff_of_subset (Finset.erase_subset _ _)).2
    intro r
    constructor
    · rintro ⟨w, hw, heq⟩
      rw [he]
      refine ⟨w, hw, ?_⟩
      funext j
      exact congrFun heq ⟨j.val, Finset.mem_erase.mpr ⟨
        fun e => hxJ (show x ∈ J by have e' : j.val = x := e; rw [← e']; exact j.property), hJ.le j.property⟩⟩
    · exact fun hr => ⟨r, hr, rfl⟩
  have hcompat : IsSubuniverse (Algebra.pi (fun i : Q.scope => A i.val)) W :=
    P.cylinder_compatible A (Q.project_compatible A hc hJ.le) hJ.le
  obtain ⟨r, hr, he⟩ := hw W ⟨hstrict, hcompat⟩
  refine ⟨r, hr, fun i hi => ?_⟩
  have he' : r i = a i := congrFun he ⟨i.val, hi⟩
  exact he' ▸ ha i

private theorem rowRestrictionStrong (hc : Q.Compatible A) (hs : Q.Subdirect)
    (hV : ∀ x, isStrong (A x) () (V x)) (i : Q.scope)
    (hn : ∃ r ∈ Q.rows, ∀ j : Q.scope, j ≠ i → r j ∈ V j.val) :
    isStrong (A i.val) ()
      {a | ∃ r ∈ Q.rows, r i = a ∧ ∀ j : Q.scope, j ≠ i → r j ∈ V j.val} := by
  classical
  let C (j : Q.scope) : Set (D j.val) := if j = i then Set.univ else V j.val
  have hC (j : Q.scope) : isStrong (A j.val) () (C j) := by
    by_cases h : j = i
    · have c := (hV j.val).some
      have he : isStrong (A j.val) () Set.univ :=
        Strong.IsStrongIn.refl c.ambient (c.first ▸ c.subalgebra 0)
      simpa only [C, ite_eq_left h] using he
    · simpa only [C, ite_eq_right h] using hV j.val
  have hsur (j : Q.scope) : Function.Surjective (relationProjection hc j) := by
    intro a
    obtain ⟨r, hr, he⟩ := Q.subdirect_iff.mp hs j a
    exact ⟨⟨r, hr⟩, he⟩
  obtain ⟨r, hr, hrc⟩ := hn
  have hne : (relationRestriction (R := Q.rows) C).Nonempty := by
    refine ⟨⟨r, hr⟩, fun j => ?_⟩
    by_cases h : j = i
    · simp [C, h]
    · simpa [C, h] using hrc j h
  have hP : isStrong hc.algebra () (relationRestriction C) :=
    Strong.isStrong_relationRestriction hc C (hV i.val).some.ambient.2.1.1 hsur hC hne
  have hE := Strong.strong_chain_image (relationProjection hc i) (hsur i)
    (Strong.IsStrongIn.refl hP.some.ambient (hP.some.first ▸ hP.some.subalgebra 0)) hP
  rw [Set.image_univ, (hsur i).range_eq] at hE
  have he : {a | ∃ r ∈ Q.rows, r i = a ∧ ∀ j : Q.scope, j ≠ i → r j ∈ V j.val} =
      relationProjection hc i '' relationRestriction C := by
    ext a
    constructor
    · rintro ⟨w, hw, ha, hother⟩
      refine ⟨⟨w, hw⟩, fun j => ?_, ha⟩
      by_cases h : j = i
      · simp [C, h]
      · simpa [C, h] using hother j h
    · rintro ⟨⟨w, hw⟩, hother, ha⟩
      refine ⟨w, hw, ha, fun j hj => ?_⟩
      have h : w j ∈ C j := hother j
      simpa [C, hj] using h
  rw [he]
  exact hE

end TableCaps


section ChainStages

variable {n : ℕ} {Y : Type u} [Finite Y] {M : Algebra (signature n) Y}
  {B C H : Set Y}

private def joinChains (b : Chain M () B H) (c : Chain M () C B) : Chain M () C H := by
  let dom (j : Fin (b.length + c.length + 1)) :=
    if h : j.val < b.length then b.domain ⟨j.val, by omega⟩
    else c.domain ⟨j.val - b.length, by omega⟩
  let lab (j : Fin (b.length + c.length)) :=
    if h : j.val < b.length then b.label ⟨j.val, h⟩
    else c.label ⟨j.val - b.length, by omega⟩
  have before (j : Fin (b.length + c.length + 1)) (hj : j.val ≤ b.length) :
      dom j = b.domain ⟨j.val, by omega⟩ := by
    by_cases h : j.val < b.length
    · simp [dom, h]
    · have he : j.val = b.length := by omega
      simp only [dom, dite_eq_right h, he, Nat.sub_self]
      exact c.first.trans b.last.symm
  refine {
    ambient := b.ambient
    length := b.length + c.length
    domain := dom
    label := lab
    first := (before 0 (Nat.zero_le _)).trans b.first
    last := ?_
    subalgebra := ?_
    chainType := ?_
    step := ?_ }
  · simpa [dom, Fin.last] using c.last
  · intro j
    dsimp [dom]
    split
    · exact b.subalgebra _
    · exact c.subalgebra _
  · intro j
    dsimp [lab]
    split
    · exact b.chainType _
    · exact c.chainType _
  · intro j
    by_cases h : j.val < b.length
    · have hp : j.castSucc.val ≤ b.length := h.le
      have hs : j.succ.val ≤ b.length := Nat.succ_le_of_lt h
      rw [before _ hp, before _ hs]
      rw [show (⟨j.succ.val, Nat.lt_succ_of_le hs⟩ : Fin (b.length + 1)) =
        (⟨j.val, h⟩ : Fin b.length).succ from Fin.ext rfl]
      exact (show isStep () (lab j) (b.domain (⟨j.val, h⟩ : Fin b.length).succ)
        (b.domain (⟨j.val, h⟩ : Fin b.length).castSucc) by
        rw [show lab j = b.label ⟨j.val, h⟩ from dite_eq_left h]
        exact b.step ⟨j.val, h⟩)
    · have hs : ¬ j.succ.val < b.length := by
        change ¬ j.val + 1 < b.length
        omega
      simp only [lab, dom, Fin.val_castSucc, dite_eq_right h, dite_eq_right hs]
      have hdiff : j.succ.val - b.length = j.val - b.length + 1 := by
        change j.val + 1 - b.length = _
        omega
      have he : (⟨j.succ.val - b.length, by omega⟩ : Fin (c.length + 1)) =
          (⟨j.val - b.length, by omega⟩ : Fin c.length).succ := Fin.ext hdiff
      rw [he]
      let k : Fin c.length := ⟨j.val - b.length, by omega⟩
      change isStep () (c.label k) (c.domain k.succ) (c.domain k.castSucc)
      exact c.step k

private theorem joinChains_domain_prefix (b : Chain M () B H) (c : Chain M () C B)
    (j : Fin (b.length + 1)) :
    (joinChains b c).domain ⟨j.val, by change j.val < b.length + c.length + 1; omega⟩ = b.domain j := by
  change (if h : j.val < b.length then b.domain ⟨j.val, by omega⟩
    else c.domain ⟨j.val - b.length, by omega⟩) = _
  split
  · rfl
  · rename_i h
    have he : j = Fin.last b.length := Fin.ext (by simp; omega)
    subst j
    rw [show (⟨(Fin.last b.length).val - b.length, by simp⟩ : Fin (c.length + 1)) = 0
      from Fin.ext (by simp)]
    exact c.first.trans b.last.symm

private theorem joinChains_label_suffix (b : Chain M () B H) (c : Chain M () C B)
    (j : Fin (joinChains b c).length) (h : b.length ≤ j.val) :
    (joinChains b c).label j = c.label ⟨j.val - b.length, by
      have hj : j.val < b.length + c.length := j.isLt
      omega⟩ := by
  change (if h : j.val < b.length then b.label ⟨j.val, h⟩
    else c.label ⟨j.val - b.length, by
      have hj : j.val < b.length + c.length := j.isLt
      omega⟩) = _
  rw [dite_eq_right (Nat.not_lt.mpr h)]

private theorem dividingStep_multiple {t : DividingType} {σ : Congruence M}
    (h : dividingStep () t σ C B) : multipleStep (M := M) () t C B := by
  obtain ⟨_, _, _, hB, _⟩ := h.1
  have hp := Strong.IsDividingStep.properSubalgebra h
  refine ⟨h.1.1, hB, hp, 1, fun _ => σ, fun _ => C, fun _ => h, ?_⟩
  exact Set.Subset.antisymm (fun x hx => ⟨hp.2.le hx, Set.mem_iInter.mpr fun _ => hx⟩)
    (fun _ hx => Set.mem_iInter.mp hx.2 0)

private theorem firstFailingStep (b : Chain M () B Set.univ) (E : Set Y)
    (hne : E.Nonempty) (hfail : Disjoint B E) :
    ∃ j : Fin b.length, Disjoint (b.domain j.succ) E ∧
      (b.domain j.castSucc ∩ E).Nonempty := by
  let P : Set (Fin (b.length + 1)) := {j | Disjoint (b.domain j) E}
  have hn : P.Nonempty := ⟨Fin.last b.length, by
    change Disjoint (b.domain (Fin.last b.length)) E
    rw [b.last]
    exact hfail⟩
  obtain ⟨j, hj, hmin⟩ := (Set.toFinite P).exists_minimal hn
  have hj0 : j ≠ 0 := by
    rintro rfl
    change Disjoint (b.domain 0) E at hj
    rw [b.first] at hj
    exact (Set.disjoint_left.mp hj) (Set.mem_univ hne.some) hne.some_mem
  have hp : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
  let k : Fin b.length := ⟨j.val - 1, by have := j.isLt; omega⟩
  have hks : k.succ = j := Fin.ext (by change j.val - 1 + 1 = j.val; omega)
  have hlt : k.castSucc < j := by change j.val - 1 < j.val; omega
  refine ⟨k, show Disjoint (b.domain k.succ) E by rw [hks]; exact hj, ?_⟩
  by_contra h
  have hp : k.castSucc ∈ P := Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h)
  exact hlt.not_ge (hmin hp hlt.le)

end ChainStages

section Obstruction

variable {ι : Type v} [Finite ι] {D : ι → Type u} [∀ i, Finite (D i)] {n : ℕ}
  {A : ∀ i, Algebra (signature n) (D i)} {V : ∀ i, Set (D i)}
  {R : Set (∀ i, D i)} {t : DividingType}

private theorem uniformDividingObstruction (chain : ∀ i, Chain (A i) () (V i) Set.univ)
    (k : Stages chain) (hc : IsSubuniverse (Algebra.pi A) R) (hs : Subdirect R)
    (hf : ¬ Meets R (caps chain k))
    (hr : ∀ i : Active chain k, Restores R (caps chain k) i.val (upperCap chain k i.val))
    (j : Active chain k) (σ : Congruence (A j.val))
    (hj : activeLabel chain k j = .D σ) (hσ : dividingType t σ) :
    (∀ i : Active chain k, ∃ τ : Congruence (A i.val),
      dividingStep () t τ (caps chain k i.val) (upperCap chain k i.val)) ∧
      (t = .PC → Nat.card (Active chain k) = 2) := by
  obtain ⟨_, _, _, _, T, hres, hstep, hcases⟩ :=
    FailingStrongCaps.activeStrongObstruction R chain k hc hs hf hr
  have hj' := hres j
  rw [hj] at hj'
  change T j = .L σ ∨ T j = .PC σ at hj'
  rcases hcases with hBA | ⟨τ, hL, _⟩ | ⟨_, hC⟩ | ⟨hcard, τ, hPC, _⟩
  · rw [hBA] at hj'
    exact hj'.elim (fun h => nomatch h) (fun h => nomatch h)
  · have he : τ j = σ := by
      rw [hL] at hj'
      exact hj'.elim StepType.L.inj (fun h => nomatch h)
    have hLstep (i : Active chain k) :
        dividingStep () .L (τ i) (caps chain k i.val) (upperCap chain k i.val) := by
      have hi := (hstep i).2
      rw [hL i] at hi
      exact hi
    have hnot : t ≠ .PC := by
      rintro rfl
      exact hσ.2 (he ▸ (hLstep j).2.1.2)
    refine ⟨fun i => ⟨τ i, ?_⟩, fun h => (hnot h).elim⟩
    have hi := hLstep i
    cases t with
    | D => exact ⟨hi.1, hi.1.2.1, hi.2.2⟩
    | L => exact hi
    | PC => exact (hnot rfl).elim
  · rw [hC] at hj'
    exact hj'.elim (fun h => nomatch h) (fun h => nomatch h)
  · have he : τ j = σ := by
      rw [hPC] at hj'
      exact hj'.elim (fun h => nomatch h) StepType.PC.inj
    have hPCstep (i : Active chain k) :
        dividingStep () .PC (τ i) (caps chain k i.val) (upperCap chain k i.val) := by
      have hi := (hstep i).2
      rw [hPC i] at hi
      exact hi
    have hnot : t ≠ .L := by
      rintro rfl
      exact (hPCstep j).2.1.2 (he.symm ▸ hσ.2)
    refine ⟨fun i => ⟨τ i, ?_⟩, fun _ => hcard⟩
    have hi := hPCstep i
    cases t with
    | D => exact ⟨hi.1, hi.1.2.1, hi.2.2⟩
    | L => exact (hnot rfl).elim
    | PC => exact hi

end Obstruction


section DividingCaps

variable {ι : Type v} [Finite ι] {D : ι → Type u} [∀ i, Finite (D i)] {n : ℕ}
  {A : ∀ i, Algebra (signature n) (D i)} {U V : ∀ i, Set (D i)}
  {R : Set (∀ i, D i)} {t : DividingType}

omit [Finite ι] in
private theorem findDividingStage
    (b : ∀ i, Chain (A i) () (U i) Set.univ) (c : ∀ i, Chain (A i) () (V i) (U i))
    (hc : ∀ i (j : Fin (c i).length), ∃ σ : Congruence (A i),
      (c i).label j = .D σ ∧ dividingType t σ)
    (k : Stages (fun i => joinChains (b i) (c i))) (hU : Meets R U)
    (hf : ¬ Meets R (caps (fun i => joinChains (b i) (c i)) k)) :
    ∃ j : Active (fun i => joinChains (b i) (c i)) k, ∃ σ : Congruence (A j.val),
      activeLabel (fun i => joinChains (b i) (c i)) k j = .D σ ∧ dividingType t σ := by
  have hp : ∃ i, (b i).length < (k i).val := by
    by_contra! h
    obtain ⟨r, hr, hru⟩ := hU
    refine hf ⟨r, hr, fun i => ?_⟩
    let j : Fin ((b i).length + 1) := ⟨(k i).val, Nat.lt_succ_of_le (h i)⟩
    have he : caps (fun i => joinChains (b i) (c i)) k i = (b i).domain j :=
      joinChains_domain_prefix (b i) (c i) j
    rw [he]
    exact chainDomain_mono (b i) (Fin.le_last j) ((b i).last.symm ▸ hru i)
  obtain ⟨i, hi⟩ := hp
  let j : Active (fun i => joinChains (b i) (c i)) k :=
    ⟨i, fun h => by rw [h, Fin.val_zero] at hi; omega⟩
  let l := activeStepIndex (fun i => joinChains (b i) (c i)) k j
  have hl : (b i).length ≤ l.val := by
    change (b i).length ≤ (k i).val - 1
    omega
  have hlc : l.val - (b i).length < (c i).length := by
    have hlt : l.val < (b i).length + (c i).length := l.isLt
    omega
  obtain ⟨σ, hlabel, hσ⟩ := hc i ⟨_, hlc⟩
  refine ⟨j, σ, ?_, hσ⟩
  exact (joinChains_label_suffix (b i) (c i) l hl).trans hlabel

private theorem separatingCap
    (hc : IsSubuniverse (Algebra.pi A) R) (hs : Subdirect R)
    (hU : ∀ i, isStrong (A i) () (U i)) (hM : ∀ i, isWeakStep (M := A i) () (.multiple t) (V i) (U i))
    (hmeet : Meets R U) (i : ι) (E : Set (D i))
    (hE : ∀ a, a ∈ E ↔ ∃ r ∈ R, r i = a ∧ ∀ j, j ≠ i → r j ∈ V j)
    (hne : E.Nonempty) (hEV : Disjoint (V i) E) :
    ∃ F G : Set (D i), isStrong (A i) () G ∧ multipleStep (M := A i) () t F G ∧
      V i ⊆ F ∧ U i ⊆ G ∧ Disjoint F E ∧ (G ∩ E).Nonempty := by
  classical
  by_cases hEU : (U i ∩ E).Nonempty
  · refine ⟨V i, U i, hU i, ?_, le_rfl, le_rfl, hEV, hEU⟩
    rcases hM i with ⟨he, _, _⟩ | h
    · obtain ⟨a, ha, hEa⟩ := hEU
      exact ((Set.disjoint_left.mp hEV) (he.symm ▸ ha) hEa).elim
    · exact h
  let b (j : ι) := (hU j).some
  choose c hdiv using fun j => Strong.multiple_step_chain (hU j) (hM j)
  have hlabels (j : ι) (l : Fin (c j).length) :
      ∃ σ : Congruence (A j), (c j).label l = .D σ ∧ dividingType t σ := by
    obtain ⟨σ, he, hσ⟩ := hdiv j l
    exact ⟨σ, he, hσ.2.1⟩
  let chain (j : ι) := joinChains (b j) (c j)
  obtain ⟨l, hlF, hlG⟩ := firstFailingStep (b i) E hne
    (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hEU))
  let F := (b i).domain l.succ
  let G := (b i).domain l.castSucc
  let ix : Fin ((chain i).length + 1) := ⟨l.succ.val, by
    change l.val + 1 < (b i).length + (c i).length + 1
    have := l.isLt
    omega⟩
  let p : Stages chain := Function.update (fun _ => 0) i ix
  have hp : p i = ix := Function.update_self _ _ _
  have hix : ix ≠ 0 := by
    intro he
    have hz := congrArg Fin.val he
    change l.val + 1 = 0 at hz
    omega
  have hF : (chain i).domain ix = F := joinChains_domain_prefix (b i) (c i) l.succ
  have hG (k : Stages chain) (hk : k i = ix) : upperCap chain k i = G := by
    let prev : Fin ((chain i).length + 1) := ⟨l.castSucc.val, by
      change l.val < (b i).length + (c i).length + 1
      have := l.isLt
      omega⟩
    have hi : upperStage chain k i = prev := by
      apply Fin.ext
      change (k i).val - 1 = l.val
      rw [hk]
      change l.val + 1 - 1 = l.val
      exact Nat.add_sub_cancel _ _
    exact (congrArg (chain i).domain hi).trans
      (joinChains_domain_prefix (b i) (c i) l.castSucc)
  have hinitF : caps chain (initialStages chain {i} p) i = F := by
    have hh : initialStages chain {i} p i = ix := by simp [initialStages, hp]
    exact (congrArg (chain i).domain hh).trans hF
  have hinitV (j : ι) (hj : j ≠ i) : caps chain (initialStages chain {i} p) j = V j := by
    have hh : initialStages chain {i} p j = Fin.last (chain j).length := by
      simp [initialStages, hj]
    exact (congrArg (chain j).domain hh).trans (chain j).last
  have hfail : ¬ Meets R (caps chain (initialStages chain {i} p)) := by
    rintro ⟨r, hr, hrs⟩
    apply Set.disjoint_left.mp hlF (show r i ∈ F from hinitF ▸ hrs i)
    exact (hE _).2 ⟨r, hr, rfl, fun j hj => hinitV j hj ▸ hrs j⟩
  have hrestore : Restores R (caps chain (initialStages chain {i} p)) i (upperCap chain p i) := by
    obtain ⟨a, haG, haE⟩ := hlG
    obtain ⟨r, hr, he, hrc⟩ := (hE a).1 haE
    refine ⟨r, hr, ?_, fun j hj => ?_⟩
    · rw [hG p hp, he]
      exact haG
    · rw [hinitV j hj]
      exact hrc j hj
  obtain ⟨k, hk, hfk, _, hrk⟩ := FailingStrongCaps.maximalFailingStages R chain {i} p
    (by simpa using hp.symm ▸ hix) hfail (by simpa using hrestore)
  have hki : k i = ix := (hk i (Set.mem_singleton i)).trans hp
  have hia : k i ≠ 0 := hki.symm ▸ hix
  obtain ⟨j, σ, hj, hσ⟩ := findDividingStage b c hlabels k hmeet hfk
  obtain ⟨τ, hτ⟩ := (uniformDividingObstruction chain k hc hs hfk hrk j σ hj hσ).1 ⟨i, hia⟩
  change dividingStep () t τ (caps chain k i) (upperCap chain k i) at hτ
  have hcapF : caps chain k i = F := (congrArg (chain i).domain hki).trans hF
  rw [hcapF, hG k hki] at hτ
  have hGi := strongInOfChainIndices (b i) (i := 0) (j := l.castSucc) (Fin.zero_le _)
  rw [(b i).first] at hGi
  have hUF : U i ⊆ F := by
    change U i ⊆ (b i).domain l.succ
    have := chainDomain_mono (b i) (Fin.le_last l.succ)
    simpa only [(b i).last] using this
  have hVU : V i ⊆ U i := Strong.IsStrongIn.subset (show isStrongIn (A i) () (V i) (U i) from ⟨c i⟩)
  exact ⟨F, G, hGi, dividingStep_multiple hτ, hVU.trans hUF,
    hUF.trans (Strong.IsDividingStep.properSubalgebra hτ).2.le, hlF, hlG⟩

private theorem pcActiveStages
    (hc : IsSubuniverse (Algebra.pi A) R) (hs : Subdirect R)
    (hU : ∀ i, isStrong (A i) () (U i))
    (hM : ∀ i, isWeakStep (M := A i) () (.multiple .PC) (V i) (U i))
    (hmeet : Meets R U) (hfail : ¬ Meets R V) :
    ∃ J : Set ι, Nat.card J = 2 ∧
      ¬ ∃ r ∈ R, ∀ i ∈ J, r i ∈ V i := by
  classical
  let b (i : ι) := (hU i).some
  choose c hdiv using fun i => Strong.multiple_step_chain (hU i) (hM i)
  let chain (i : ι) := joinChains (b i) (c i)
  let p : Stages chain := fun _ => 0
  have hlast (i : ι) : caps chain (initialStages chain ∅ p) i = V i := by
    have he : initialStages chain ∅ p i = Fin.last (chain i).length := by simp [initialStages]
    exact (congrArg (chain i).domain he).trans (chain i).last
  have hinit : ¬ Meets R (caps chain (initialStages chain ∅ p)) := by
    rintro ⟨r, hr, hv⟩
    exact hfail ⟨r, hr, fun i => hlast i ▸ hv i⟩
  obtain ⟨k, _, hfk, _, hrk⟩ := FailingStrongCaps.maximalFailingStages R chain ∅ p
    (by simp) hinit (by simp)
  have hlabels (i : ι) (l : Fin (c i).length) :
      ∃ σ : Congruence (A i), (c i).label l = .D σ ∧ dividingType .PC σ := by
    obtain ⟨σ, he, hσ⟩ := hdiv i l
    exact ⟨σ, he, hσ.2.1⟩
  obtain ⟨j, σ, hj, hσ⟩ := findDividingStage b c hlabels k hmeet hfk
  refine ⟨{i | k i ≠ 0}, (uniformDividingObstruction chain k hc hs hfk hrk j σ hj hσ).2 rfl, ?_⟩
  rintro ⟨r, hr, hv⟩
  refine hfk ⟨r, hr, fun i => ?_⟩
  by_cases hi : k i = 0
  · rw [caps, hi, (chain i).first]
    exact Set.mem_univ _
  · exact chainDomain_mono (chain i) (Fin.le_last _) ((chain i).last.symm ▸ hv i hi)

end DividingCaps


section Separators

variable {n : ℕ} {Y : Type u} {M : Algebra (signature n) Y}

private theorem congruenceGraph_strictExtension {θ η : Congruence M}
    (hle : θ ≤ η) (hne : θ ≠ η) :
    Bridges.Spec.congruenceGraph η ∈ Bridges.Spec.strictExtensions θ := by
  refine ⟨Bridges.congruenceGraph_compatible η, ?_, Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩⟩
  · intro a a' b b' ha hb hp
    exact Bridges.congruenceGraph_saturated η (hle ha) (hle hb) hp
  · intro p hp
    exact hle hp
  · intro he
    apply hne
    apply Congruence.ext
    intro a b
    exact Set.ext_iff.mp he (a, b)

private theorem irreducible_mem_of_sInf {θ : Congruence M} {Γ : Set (Congruence M)}
    (hθ : Bridges.Spec.IsIrreducible θ) (he : θ = sInf Γ) : θ ∈ Γ := by
  classical
  obtain ⟨⟨a, b⟩, hab, hn⟩ := Set.exists_of_ssubset (Strong.leastExtension_isLeast hθ).1.2.2
  by_contra hnot
  apply hn
  change θ a b
  rw [he, Congruence.sInf_rel_iff]
  intro η hη
  have hle : θ ≤ η := he.symm ▸ sInf_le hη
  have hne : θ ≠ η := fun e => hnot (e.symm ▸ hη)
  exact Set.mem_sInter.mp hab _ (congruenceGraph_strictExtension hle hne)

end Separators

section RowSeparator

variable {X : Type v} {D : X → Type u} {n : ℕ}
  {Q : Table D} {A : ∀ x, Algebra (signature n) (D x)} {V : ∀ x, Set (D x)}

private theorem row_maximal_separator
    (hc : Q.Compatible A) (hs : Q.Subdirect) (i : Q.scope) (hi : Q.RectangularAt i)
    (a : ScopeTuple D Q.scope) (ha : ∀ j, a j ∈ V j.val) (hw : a ∈ Q.weakeningRows A)
    (E F : Set (D i.val))
    (hE : ∀ z, z ∈ E ↔ ∃ r ∈ Q.rows, r i = z ∧ ∀ j : Q.scope, j ≠ i → r j ∈ V j.val)
    (hVF : V i.val ⊆ F) (hFE : Disjoint F E) :
    let θ := Q.rowCongruence A i hc hs hi
    Disjoint (saturation θ F) E ∧
      ∀ η : Congruence (A i.val), θ ≤ η → Disjoint (saturation η F) E → η ≤ θ := by
  let θ := Q.rowCongruence A i hc hs hi
  refine ⟨?_, fun η hle hdis => ?_⟩
  · apply Set.disjoint_left.mpr
    intro z hz hzE
    obtain ⟨b, hb, hbz⟩ := (Strong.mem_saturation_iff θ F z).1 hz
    obtain ⟨r, hr, hri, hrc⟩ := (hE z).1 hzE
    have hrow : Q.row i b = Q.row i z :=
      hi ((Q.rowCongruence_rel A i hc hs hi b z).1 hbz)
    have hcol : (fun j : {j : Q.scope // j ≠ i} => r j.val) ∈ Q.row i b := by
      rw [hrow]
      exact ⟨r, hr, hri, fun _ => rfl⟩
    obtain ⟨s, hsr, hsi, hsc⟩ := hcol
    exact Set.disjoint_left.mp hFE hb ((hE b).2 ⟨s, hsr, hsi, fun j hj =>
      (hsc ⟨j, hj⟩).symm ▸ hrc j hj⟩)
  · by_contra hn
    have hne : θ ≠ η := fun he => hn (he ▸ le_rfl)
    obtain ⟨r, hr, hcol, hp⟩ := hw _ (expandedRows_strictWeakening A hc hs hi
      (congruenceGraph_strictExtension hle hne))
    have hrE : r i ∈ E := (hE _).2 ⟨r, hr, rfl, fun j hj => by
      have he : a j = r j := congrFun hcol ⟨j, hj⟩
      exact he ▸ ha j⟩
    have hrSat : r i ∈ saturation η F :=
      (Strong.mem_saturation_iff η F _).2 ⟨a i, hVF (ha i), hp⟩
    exact Set.disjoint_left.mp hdis hrSat hrE

end RowSeparator

theorem singleCrucialTable_conditional.{a, b}
    (separates : Strong.SeparatingCongruencesSpec.separatingCongruences.{a})
    (rectangular : RectangularCrucialTableSpec.rectangularOfCrucialSingleton.{a, b}) :
    SingleCrucialTableSpec.singleCrucialTable.{a, b} := by
  classical
  intro X D _ n Q A U V t hc hs hU hArc hM hCr
  have hrect := rectangular Q A U V t hc hs hU hArc hM hCr
  have hV (x : X) : isStrong (A x) () (V x) := by
    obtain ⟨c, _⟩ := Strong.multiple_step_chain (hU x) (hM x)
    exact Strong.IsStrongIn.trans ⟨c⟩ (hU x)
  have hVne (x : X) : (V x).Nonempty :=
    (hV x).some.last ▸ ((hV x).some.subalgebra (Fin.last (hV x).some.length)).2
  obtain ⟨hfail, ⟨r, hrV, hrw⟩, hdummy⟩ := crucialSingletonData hCr hVne
  have hcrit : Q.Critical A := by
    have hr := fun h => hfail ⟨r, h, hrV⟩
    exact ⟨hc, fun he => hr (he.symm ▸ Set.mem_univ r), fun he => hr (he.symm ▸ hrw)⟩
  have hmeet (i : Q.scope) : Meets Q.rows (fun j : Q.scope => U j.val) := by
    let c := (hU i.val).some
    have hne : (U i.val).Nonempty := c.last ▸ (c.subalgebra (Fin.last c.length)).2
    obtain ⟨w, hw, _⟩ := (Q.cap U).subdirect_iff.mp hArc i ⟨hne.some, hne.some_mem⟩
    exact ⟨fun j => (w j).val, hw, fun j => (w j).property⟩
  have hsub : Subdirect Q.rows := Q.subdirect_iff.mp hs
  refine ⟨hrect, ?_, ?_, ?_⟩
  · intro i
    have hi := Table.Rectangular.rectangularAt hrect i
    let θ := Q.rowCongruence A i hc hs hi
    have hθ : Bridges.Spec.IsIrreducible θ := rowCongruence_irreducible A hcrit hs hi (hdummy i)
    let E : Set (D i.val) :=
      {z | ∃ w ∈ Q.rows, w i = z ∧ ∀ j : Q.scope, j ≠ i → w j ∈ V j.val}
    have hproper : Q.scope.erase i.val ⊂ Q.scope := Finset.erase_ssubset i.property
    obtain ⟨w, hw, hwV⟩ := meetsOnProperScope hc hdummy r hrV hrw hproper
    have hw' (j : Q.scope) (hj : j ≠ i) : w j ∈ V j.val :=
      hwV j (Finset.mem_erase.mpr ⟨fun e => hj (Subtype.ext e), j.property⟩)
    have hEn : E.Nonempty := ⟨w i, w, hw, rfl, hw'⟩
    have hEs : isStrong (A i.val) () E := rowRestrictionStrong hc hs hV i ⟨w, hw, hw'⟩
    have hEV : Disjoint (V i.val) E := by
      apply Set.disjoint_left.mpr
      intro z hz hzE
      obtain ⟨w, hw, hwi, hrc⟩ := hzE
      refine hfail ⟨w, hw, fun j => ?_⟩
      by_cases hj : j = i
      · subst j
        rwa [hwi]
      · exact hrc j hj
    obtain ⟨F, G, hG, hFG, hVF, hUG, hFE, hGE⟩ :=
      separatingCap hc hsub (fun j => hU j.val) (fun j => hM j.val) (hmeet i) i E
        (fun _ => Iff.rfl) hEn hEV
    have hmax := row_maximal_separator hc hs i hi r hrV hrw E F (fun _ => Iff.rfl) hVF hFE
    obtain ⟨Γ, hΓ, he⟩ := separates hG hEs hFG hFE hGE hmax.1 hmax.2
    obtain ⟨ht, hcover⟩ := hΓ θ (irreducible_mem_of_sInf hθ he)
    exact ⟨θ, Q.rowCongruence_rel A i hc hs hi, ht, fun p hp => hcover ⟨hUG hp.1, hUG hp.2⟩⟩
  · rintro rfl ⟨x, hx⟩
    let i : Q.scope := ⟨x, hx⟩
    obtain ⟨J, hcard, hJ⟩ := pcActiveStages hc hsub (fun j => hU j.val)
      (fun j => hM j.val) (hmeet i) hfail
    have hfull (j : Q.scope) : j ∈ J := by
      by_contra hn
      let P := Q.scope.filter (fun x => ∃ j : Q.scope, j.val = x ∧ j ∈ J)
      have hP : P ⊂ Q.scope := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
        intro he
        have hp : j.val ∈ P := he.symm ▸ j.property
        obtain ⟨k, hk, hkj⟩ := (Finset.mem_filter.mp hp).2
        exact hn ((Subtype.ext hk : k = j) ▸ hkj)
      obtain ⟨w, hw, hcap⟩ := meetsOnProperScope hc hdummy r hrV hrw hP
      exact hJ ⟨w, hw, fun k hk => hcap k (Finset.mem_filter.mpr ⟨k.property, k, rfl, hk⟩)⟩
    let e : J ≃ Q.scope := Equiv.ofBijective Subtype.val
      ⟨Subtype.val_injective, fun j => ⟨⟨j, hfull j⟩, rfl⟩⟩
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using (Nat.card_congr e).symm.trans hcard
  · intro hnil
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro w hw
    refine hfail ⟨w, hw, fun j => ?_⟩
    exact (Finset.notMem_empty j.val (hnil ▸ j.property)).elim

end TopicsUA.CSP

universe v8_closure_a1623f77f434dff5_u0 v8_closure_a1623f77f434dff5_u1
theorem _root_.«TopicsUA».«CSP».«singleCrucialTable» : _root_.«TopicsUA».«CSP».«SingleCrucialTableSpec».«singleCrucialTable».{v8_closure_a1623f77f434dff5_u0, v8_closure_a1623f77f434dff5_u1} :=
  @_root_.«TopicsUA».«CSP».«singleCrucialTable_conditional».{v8_closure_a1623f77f434dff5_u0, v8_closure_a1623f77f434dff5_u1} (@_root_.«TopicsUA».«CSP».«Strong».«separating_congruences».{v8_closure_a1623f77f434dff5_u0}) (@_root_.«TopicsUA».«CSP».«rectangularOfCrucialSingleton».{v8_closure_a1623f77f434dff5_u0, v8_closure_a1623f77f434dff5_u1})
