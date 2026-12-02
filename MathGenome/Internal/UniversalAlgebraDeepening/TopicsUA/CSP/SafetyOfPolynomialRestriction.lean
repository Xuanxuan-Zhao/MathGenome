import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.SafetyOfPolynomialRestriction
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.CrucialStructureAndPreservation
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.MaximalMissingPolynomialClass
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TransportFromPin
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.AttachRestrictedTrees
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.BridgePaths
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.PrimeWeakening
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.DomainChoiceCompatibility
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.MinimalObstructions
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CoverObstructionUnderAbsorption
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialStructureAndPreservation
/-! ZF03, conditional on the structural and preservation theorem V214. -/

namespace TopicsUA.CSP

open UniversalAlgebra WalksSpec Strong.StepsSpec
open MaximalMissingPolynomialClassSpec (pinClass attainableClasses)
open CrucialInstanceSpec (isRowCongruence rectangular tableLinearType crucial crucialTable)
open AttachRestrictedTreesSpec
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

section

universe u v w z

open private TableInstance.compatible_iff_mem from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialWeakening
open private noDummy_of_properRow from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.BridgePaths
open private firstFailure from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TransportFromPin
open private lower_self lower_of_ne from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.PinAndCrucialTableWitness

/-- Every capped solution can be read as an assignment in the original carrier. -/
private theorem solvable_iff_within {V : Type v} {D : V → Type u} (I : TableInstance D)
    (U : ∀ x, Set (D x)) :
    (I.capSpec U).SolvableSpec ↔ (solutionsWithin I U).Nonempty :=
  I.cap_solvable_iff U

private theorem ambient_of_special {A : Type u} {n : ℕ} {f : (Fin n → A) → A}
    (hf : OperationIdentitiesSpec.specialWNU f) :
    ambient (OperationIdentitiesSpec.algebra f) () :=
  ⟨fun _ => hf.1.2.1, hf⟩

private theorem full_isStrong {A : Type u} [Finite A] [Nonempty A] {n : ℕ}
    {M : Algebra (OperationIdentitiesSpec.signature n) A} (hM : ambient M ()) :
    isStrong M () Set.univ :=
  Strong.IsStrongIn.refl hM ⟨fun _ _ _ => Set.mem_univ _, Set.univ_nonempty⟩

section Reindex

variable {X : Type v} {D : X → Type u} {V : Type w} {W : Type z}
  {p : V → X} {q : W → X} {S : UniversalAlgebra.Signature}
  {T : Table (fun x => D (p x))} {Q : Table (fun x => D (q x))}
  (e : Q.scope ≃ T.scope) (h : ∀ i, p (e i).val = q i.val)

private noncomputable def reindexRow :
    ScopeTuple (fun x => D (p x)) T.scope ≃ ScopeTuple (fun x => D (q x)) Q.scope :=
  (Equiv.piCongrLeft (fun i : T.scope => D (p i.val)) e).symm.trans
    (Equiv.piCongrRight fun i => Equiv.cast (congrArg D (h i)))

private theorem reindexRow_apply (r : ScopeTuple (fun x => D (p x)) T.scope) (i : Q.scope) :
    reindexRow e h r i = cast (congrArg D (h i)) (r (e i)) := by
  simp [reindexRow]

private theorem cast_op (A : ∀ x, Algebra S (D x)) {x y : X} (hxy : x = y) (op : S.Symbol)
    (a : Fin (S.arity op) → D x) :
    cast (congrArg D hxy) ((A x).op op a) =
      (A y).op op (fun j => cast (congrArg D hxy) (a j)) := by
  subst y
  rfl

private theorem reindexRow_op (A : ∀ x, Algebra S (D x)) (op : S.Symbol)
    (a : Fin (S.arity op) → ScopeTuple (fun x => D (p x)) T.scope) :
    reindexRow e h (fun i => (A (p i.val)).op op (fun j => a j i)) =
      fun i => (A (q i.val)).op op (fun j => reindexRow e h (a j) i) := by
  funext i
  simp only [reindexRow_apply]
  exact cast_op A (h i) op _

variable (hr : ∀ r, r ∈ T.rows ↔ reindexRow e h r ∈ Q.rows)

include hr in
private theorem reindexCompatible (A : ∀ x, Algebra S (D x))
    (hT : T.CompatibleSpec (fun x => A (p x))) : Q.CompatibleSpec (fun x => A (q x)) := by
  intro op a ha
  choose b hb using fun j => (reindexRow e h).surjective (a j)
  have hm j := (hr (b j)).2 (hb j ▸ ha j)
  have hout := (hr _).1 (hT op b hm)
  change reindexRow e h (fun i => (A (p i.val)).op op (fun j => b j i)) ∈ Q.rows at hout
  rw [reindexRow_op e h A op b] at hout
  exact (funext hb : (fun j => reindexRow e h (b j)) = a) ▸ hout

include hr in
private theorem reindexWeakeningRows (A : ∀ x, Algebra S (D x))
    {r : ScopeTuple (fun x => D (p x)) T.scope} (hw : r ∈ T.weakeningRowsSpec (fun x => A (p x))) :
    reindexRow e h r ∈ Q.weakeningRowsSpec (fun x => A (q x)) := by
  intro P hP
  apply hw (reindexRow e h ⁻¹' P)
  constructor
  · refine Set.ssubset_iff_exists.mpr ⟨fun s hs => hP.1.le ((hr s).1 hs), ?_⟩
    obtain ⟨t, ht, hnot⟩ := Set.exists_of_ssubset hP.1
    obtain ⟨s, rfl⟩ := (reindexRow e h).surjective t
    exact ⟨s, ht, fun hs => hnot ((hr s).1 hs)⟩
  · intro op a ha
    change reindexRow e h (fun i => (A (p i.val)).op op (fun j => a j i)) ∈ P
    rw [reindexRow_op]
    exact hP.2 op (fun j => reindexRow e h (a j)) ha

include hr in
private theorem reindexCritical (A : ∀ x, Algebra S (D x)) (hT : T.CriticalSpec (fun x => A (p x))) :
    Q.CriticalSpec (fun x => A (q x)) := by
  refine ⟨reindexCompatible e h hr A hT.1, ?_, ?_⟩
  · intro hfull
    apply hT.2.1
    exact Set.eq_univ_of_forall fun r => (hr r).2 (hfull.symm ▸ Set.mem_univ _)
  · intro heq
    apply hT.2.2
    apply Set.Subset.antisymm
    · exact fun _ hmem _ hs => hs.1.le hmem
    · intro r hmem
      exact (hr r).2 (heq.symm ▸ reindexWeakeningRows e h hr A hmem)

include hr in
private theorem reindexRectangular (hT : rectangular T) : rectangular Q := by
  classical
  intro cut _ a b c d ha hb hc h₁ h₂
  obtain ⟨a, rfl⟩ := (reindexRow e h).surjective a
  obtain ⟨b, rfl⟩ := (reindexRow e h).surjective b
  obtain ⟨c, rfl⟩ := (reindexRow e h).surjective c
  obtain ⟨d, rfl⟩ := (reindexRow e h).surjective d
  let cut' := T.scope.filter fun j => ∃ hj : j ∈ T.scope, (e.symm ⟨j, hj⟩).val ∈ cut
  have he (i : Q.scope) : (e i).val ∈ cut' ↔ i.val ∈ cut := by
    simp [cut']
  apply (hr d).1
  refine hT cut' (Finset.filter_subset _ _) a b c d
    ((hr a).2 ha) ((hr b).2 hb) ((hr c).2 hc) ?_ ?_
  · intro j
    obtain ⟨i, rfl⟩ := e.surjective j
    intro hj
    simpa only [reindexRow_apply, cast_inj] using h₁ i ((he i).1 hj)
  · intro j
    obtain ⟨i, rfl⟩ := e.surjective j
    intro hj
    simpa only [reindexRow_apply, cast_inj] using h₂ i (fun hi => hj ((he i).2 hi))

end Reindex

section FirstPin

variable {V : Type v} {D : V → Type u} [Finite V] [∀ x, Finite (D x)]
  [∀ x, Nonempty (D x)] {n : ℕ}
  {A : ∀ x, Algebra (OperationIdentitiesSpec.signature n) (D x)}
  {M : TableInstance D}

/-- The first failed pin has PC type, which V212 transfers to the selected linear table. -/
private theorem linearPinContradiction (k : M.Index) (U : ∀ x, Set (D x))
    (hA : ∀ x, ambient (A x) ())
    (hU : ∀ x, isStrong (A x) () (U x))
    (hClass : ∀ x, U x = Set.univ ∨ ∃ σ : Congruence (A x), dividingStep () .PC σ (U x) Set.univ)
    (hcompat : M.CompatibleSpec A) (hsub : M.SubdirectSolutionsSpec)
    (hfail : ¬ (M.capSpec U).SolvableSpec)
    (hrestore : ((M.replaceByWeakeningsSpec A k).capSpec U).SolvableSpec)
    (i : (M.table k).scope) (hlinear : tableLinearType (M.table k) A) : False := by
  classical
  let := Fintype.ofFinite V
  let e := Fintype.equivFin V
  let stage (j : Fin (Fintype.card V + 1)) (x : V) : Set (D x) :=
    if (e x).val < j.val then U x else Set.univ
  let P (j : Fin (Fintype.card V + 1)) := (M.capSpec (stage j)).SolvableSpec
  have hzero : P 0 := by
    obtain ⟨a, ha, _⟩ := hsub i.val (inferInstance : Nonempty (D i.val)).some
    exact (M.cap_solvable_iff _).2 ⟨a, ha, fun x => by simp [stage]⟩
  have hlast : ¬ P (Fin.last _) := by
    have he : stage (Fin.last (Fintype.card V)) = U := by
      funext x
      change (if (e x).val < Fintype.card V then U x else Set.univ) = U x
      simp [(e x).isLt]
    change ¬ (M.capSpec (stage (Fin.last (Fintype.card V)))).SolvableSpec
    rw [he]
    exact hfail
  obtain ⟨j, hprev, hnext⟩ := firstFailure P hzero hlast
  let x := e.symm j
  have hx : e x = j := e.apply_symm_apply j
  have hprevFull : stage j.castSucc x = Set.univ := by simp [stage, hx]
  have hnextPin : stage j.succ x = U x := by simp [stage, hx]
  have hsame (z : V) (hz : z ≠ x) : stage j.castSucc z = stage j.succ z := by
    have hne : (e z).val ≠ j.val := fun hj => hz (e.injective ((Fin.ext hj).trans hx.symm))
    have he : (e z).val < j.castSucc.val ↔ (e z).val < j.succ.val := by
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega
    simp only [stage, he]
  have hup : PinAndCrucialTableWitnessSpec.lower (stage j.castSucc) x (U x) = stage j.succ := by
    funext z
    by_cases hz : z = x
    · subst z
      rw [lower_self, hnextPin]
    · rw [lower_of_ne _ _ hz, hsame z hz]
  obtain hfull | ⟨σ, hσ⟩ := hClass x
  · apply hnext
    have he : stage j.castSucc = stage j.succ := by
      funext z
      by_cases hz : z = x
      · subst z
        rw [hprevFull, hnextPin, hfull]
      · exact hsame z hz
    change (M.capSpec (stage j.succ)).SolvableSpec
    rw [← he]
    exact hprev
  · have hstrong (z : V) : isStrong (A z) () (stage j.castSucc z) := by
      change isStrong (A z) () (if (e z).val < j.castSucc.val then U z else Set.univ)
      split
      · exact hU z
      · exact full_isStrong (hA z)
    have hf : ¬ (M.capSpec (PinAndCrucialTableWitnessSpec.lower (stage j.castSucc) x (U x))).SolvableSpec :=
      hup.symm ▸ hnext
    have hrest : ((M.replaceByWeakeningsSpec A k).capSpec
        (PinAndCrucialTableWitnessSpec.lower (stage j.castSucc) x (U x))).SolvableSpec := by
      rw [hup]
      obtain ⟨a, ha, hcap⟩ := ((M.replaceByWeakenings A k).cap_solvable_iff U).mp hrestore
      refine ((M.replaceByWeakenings A k).cap_solvable_iff _).mpr ⟨a, ha, fun z => ?_⟩
      change a z ∈ (if (e z).val < j.succ.val then U z else Set.univ)
      split
      · exact hcap z
      · exact Set.mem_univ _
    have hrow (z : (M.table k).scope) :=
      ((hlinear z).2.imp fun ω hω => ⟨hω.1, hω.2.1⟩ :
        ∃ ω, isRowCongruence (M.table k) A z ω ∧ Bridges.Spec.IsIrreducible ω)
    have hcr : crucialTable M A (PinAndCrucialTableWitnessSpec.lower (stage j.castSucc) x (U x)) k :=
      ⟨hf, hrest, fun z => by
        obtain ⟨ω, hω, hi⟩ := hrow z
        exact noDummy_of_properRow hω hi.1 (by
          intro t
          apply Set.eq_univ_of_forall
          intro a
          obtain ⟨r, hr, he⟩ := hsub t.val a
          exact ⟨_, hr k, he⟩)⟩
    have hcritical := TableInstance.CrucialTable.critical M A _ k (hcompat k) hcr
    obtain ⟨ω, hω, hpc, _⟩ := TransportFromPin.transportDividingPin M A k
      (stage j.castSucc) x (U x) .PC σ hcompat hsub hstrong
      ((M.cap_solvable_iff _).mp hprev) (Or.inl rfl) (hprevFull.symm ▸ hσ)
      hcr hcritical.2.1 (fun z => (hlinear z).1) hrow i
    obtain ⟨τ, hτ, hl⟩ := (hlinear i).2
    have he : ω = τ := Congruence.toSetoid_injective
      (Setoid.ext fun a b => (hω a b).trans (hτ a b).symm)
    exact hpc.2 (he.symm ▸ hl.2)

end FirstPin
section Relabel

variable {X : Type v} {D : X → Type u} {V : Type w} {W : Type z}
  {p : V → X} {q : W → X}

private noncomputable def relabelCoordinates (e : V ↪ W) (hp : ∀ x, q (e x) = p x)
    (T : Table (fun x => D (p x))) :
    (relabelTable e hp T).scope ≃ T.scope :=
  (Finset.equivMap e T.scope).symm

private theorem relabelCoordinates_parent (e : V ↪ W) (hp : ∀ x, q (e x) = p x)
    (T : Table (fun x => D (p x))) (i : (relabelTable e hp T).scope) :
    p (relabelCoordinates e hp T i).val = q i.val := by
  obtain ⟨j, rfl⟩ := (Finset.equivMap e T.scope).surjective i
  change p ((Finset.equivMap e T.scope).symm ((Finset.equivMap e T.scope) j)).val = q (e j.val)
  rw [(Finset.equivMap e T.scope).symm_apply_apply j]
  exact (hp j.val).symm

private theorem dependentApply_heq {Z : Type*} {E : Z → Type*} (a : ∀ z, E z)
    {i j : Z} (h : i = j) : HEq (a i) (a j) := by
  subst j
  rfl

private theorem relabelRows (e : V ↪ W) (hp : ∀ x, q (e x) = p x)
    (T : Table (fun x => D (p x))) (r : ScopeTuple (fun x => D (p x)) T.scope) :
    r ∈ T.rows ↔
      reindexRow (relabelCoordinates e hp T) (relabelCoordinates_parent e hp T) r ∈
        (relabelTable e hp T).rows := by
  have he : readRow e hp T.scope
        (reindexRow (relabelCoordinates e hp T) (relabelCoordinates_parent e hp T) r) = r := by
    funext i
    change cast (congrArg D (hp i.val))
      (reindexRow (relabelCoordinates e hp T) (relabelCoordinates_parent e hp T) r
        (Finset.equivMap e T.scope i)) = r i
    rw [reindexRow_apply]
    have hj : relabelCoordinates e hp T (Finset.equivMap e T.scope i) = i :=
      (Finset.equivMap e T.scope).symm_apply_apply i
    exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (dependentApply_heq r hj)))
  change r ∈ T.rows ↔ readRow e hp T.scope _ ∈ T.rows
  rw [he]

private theorem relabelCompatible {S : UniversalAlgebra.Signature} (A : ∀ x, Algebra S (D x))
    (e : V ↪ W) (hp : ∀ x, q (e x) = p x) (T : Table (fun x => D (p x)))
    (hT : T.CompatibleSpec (fun x => A (p x))) : (relabelTable e hp T).CompatibleSpec (fun x => A (q x)) :=
  reindexCompatible (relabelCoordinates e hp T) (relabelCoordinates_parent e hp T)
    (relabelRows e hp T) A hT

end Relabel

section Attachment

variable {X : Type v} {D : X → Type u} {W : Type w}
  {J : TableInstance D} {p : W → X}
  (trees : ∀ x : W, RootedTree J (p x)) [Finite W]

open private mem_augment_constraints_iff augment_solutions_iff augment_capped_projection baseAssignment treeAssignment
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.AttachRestrictedTrees
open private sameColumn_iff_rows from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CoverObstructionUnderAbsorption

set_option quotPrecheck false in
local notation "inlEmb" => (Function.Embedding.inl : W ↪ Variables trees)
local notation "baseTable" => relabelTable inlEmb (fun _ => rfl)

private theorem augmentCompatible {S : UniversalAlgebra.Signature} (A : ∀ x, Algebra S (D x))
    (N : TableInstance (fun x => D (p x)))
    (hJ : J.CompatibleSpec A) (hN : N.CompatibleSpec (fun x => A (p x))) :
    (augment N trees).CompatibleSpec (fun x => A (parent trees x)) := by
  apply (TableInstance.compatible_iff_mem _).2
  intro Q hQ
  rcases (mem_augment_constraints_iff N trees Q).mp hQ with hbase | ⟨x, ht⟩
  · obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hbase
    exact relabelCompatible A inlEmb (fun _ => rfl) T
      ((TableInstance.compatible_iff_mem _).1 hN T hT)
  · obtain ⟨T, hT, rfl⟩ := List.mem_map.mp ht
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hT
    obtain ⟨l, hi, hb, hr⟩ := (trees x).isTreeCover.1 k
    let e := Equiv.ofBijective _ hb
    have hrow r : r ∈ (J.table l).rows ↔ reindexRow e (fun _ => rfl) r ∈
        ((trees x).tables.table k).rows := by
      have he : reindexRow e (fun _ => rfl) r = ExpandedCoverSpec.copyRow (trees x).parent hi r := by
        funext i
        rw [reindexRow_apply]
        rfl
      rw [he]
      exact hr r
    have hc := reindexCompatible e (fun _ => rfl) hrow A (hJ l)
    exact relabelCompatible A (treeEmbedding trees x) (treeEmbedding_parent trees x) _ hc

private theorem augment_base_table (N : TableInstance (fun x => D (p x))) (k : N.Index) :
    ∃ (l : (augment N trees).Index), l.val = k.val ∧
      (augment N trees).table l = baseTable (N.table k) := by
  classical
  let := Fintype.ofFinite W
  have hk : k.val < N.constraints.length := k.isLt
  let l : (augment N trees).Index := ⟨k.val, by
    simp only [augment, List.length_append, List.length_map]
    exact Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)⟩
  refine ⟨l, rfl, ?_⟩
  simp only [TableInstance.table, augment, l, List.get_eq_getElem]
  rw [List.getElem_append_left (by rw [List.length_map]; exact hk), List.getElem_map]
  rfl

private theorem augment_replace_solvable [∀ x, Finite (D x)]
    {S : UniversalAlgebra.Signature} (A : ∀ x, Algebra S (D x))
    (N : TableInstance (fun x => D (p x))) (k : N.Index)
    (l : (augment N trees).Index) (hl : l.val = k.val)
    (hQ : (augment N trees).table l = baseTable (N.table k))
    (U : ∀ x, Set (D x))
    (hs : ((augment (N.replaceByWeakeningsSpec (fun x => A (p x)) k) trees).capSpec
      (fun x => U (parent trees x))).SolvableSpec) :
    (((augment N trees).replaceByWeakeningsSpec (fun x => A (parent trees x)) l).capSpec
      (fun x => U (parent trees x))).SolvableSpec := by
  classical
  let := Fintype.ofFinite W
  let N' := N.replaceByWeakeningsSpec (fun x => A (p x)) k
  obtain ⟨a, ha, hcap⟩ := ((augment N' trees).cap_solvable_iff _).1 hs
  obtain ⟨hb, ht⟩ := (augment_solutions_iff N' trees a).1 ha
  obtain ⟨hother, hweak⟩ := (N.replaceByWeakenings_solutions_iff (fun x => A (p x)) k _).1 hb
  apply (((augment N trees).replaceByWeakenings (fun x => A (parent trees x)) l).cap_solvable_iff _).2
  refine ⟨a, ((augment N trees).replaceByWeakenings_solutions_iff _ l a).2 ⟨?_, ?_⟩, hcap⟩
  · intro j hj
    by_cases hbase : j.val < N.constraints.length
    · let i : N.Index := ⟨j.val, hbase⟩
      obtain ⟨j', hj', he⟩ := augment_base_table trees N i
      have hjj : j' = j := Fin.ext hj'
      rw [← hjj, he]
      exact hother i (fun h => hj (Fin.ext (by simpa only [hl] using congrArg Fin.val h)))
    · have hmem : (augment N trees).table j ∈
          (Finset.univ.toList : List W).flatMap (fun x =>
            (trees x).tables.constraints.map
              (relabelTable (treeEmbedding trees x) (treeEmbedding_parent trees x))) := by
        change (augment N trees).constraints[j.val] ∈ _
        simp only [augment] at *
        rw [List.getElem_append_right (by rw [List.length_map]; exact Nat.le_of_not_gt hbase)]
        exact List.getElem_mem _
      obtain ⟨x, _, hm⟩ := List.mem_flatMap.mp hmem
      obtain ⟨T, hT, he⟩ := List.mem_map.mp hm
      rw [← he]
      exact (TableInstance.mem_solutions_iff _ _).1 (ht x) T hT
  · rw [hQ]
    let T := N.table k
    let e := relabelCoordinates (D := D) (p := p) (q := parent trees) inlEmb (fun _ => rfl) T
    let hp := relabelCoordinates_parent (D := D) (p := p) (q := parent trees) inlEmb (fun _ => rfl) T
    have hw := reindexWeakeningRows e hp (relabelRows (D := D) (p := p) (q := parent trees) inlEmb (fun _ => rfl) T) A hweak
    convert hw using 1
    funext i
    obtain ⟨t, rfl⟩ := (Finset.equivMap inlEmb T.scope).surjective i
    rw [reindexRow_apply]
    have hj : e (Finset.equivMap inlEmb T.scope t) = t :=
      (Finset.equivMap inlEmb T.scope).symm_apply_apply t
    exact (eq_of_heq ((cast_heq _ _).trans (dependentApply_heq
      (fun i : T.scope => baseAssignment trees a i.val) hj))).symm

private theorem linearAttachmentContradiction [∀ x, Finite (D x)] [∀ x, Nonempty (D x)]
    {n : ℕ} {A : ∀ x, Algebra (OperationIdentitiesSpec.signature n) (D x)}
    (N : TableInstance (fun x => D (p x))) (U T : ∀ x, Set (D x))
    (hcover : ExpandedCoverSpec.expandedCover J p N)
    (hagrees : RootValuesAgree trees U T)
    (hJc : J.CompatibleSpec A) (hJa : J.ArcConsistentSpec)
    (hNc : N.CompatibleSpec (fun x => A (p x))) (hNsub : N.SubdirectSolutionsSpec)
    (hA : ∀ x, ambient (A x) ()) (hU : ∀ x, isStrong (A x) () (U x))
    (hClass : ∀ x, U x = Set.univ ∨ ∃ σ : Congruence (A x), dividingStep () .PC σ (U x) Set.univ)
    (hcr : crucial N (fun x => A (p x)) (fun x => T (p x)))
    (hne : ∀ k : N.Index, (N.table k).scope.Nonempty)
    (hNrect : ∀ k, rectangular (N.table k))
    (hlinear : CrucialInstanceSpec.linearType N (fun x => A (p x))) : False := by
  obtain ⟨k⟩ := hcr.1
  obtain ⟨hf, hrest, _⟩ := hcr.2 k
  obtain ⟨hfin, _, hproj, _, hsub⟩ := attachRestrictedTrees N U T trees hcover hagrees
  let := hfin
  let M := augment N trees
  let r := parent trees
  obtain ⟨l, hl, htab⟩ := augment_base_table trees N k
  have hMfail : ¬ (M.capSpec (fun x => U (r x))).SolvableSpec := by
    intro hs
    obtain ⟨a, ha⟩ := (solvable_iff_within M _).1 hs
    apply hf
    exact (solvable_iff_within N _).2 ⟨_, hproj ▸ Set.mem_image_of_mem _ ha⟩
  have hMrest : (((M.replaceByWeakeningsSpec (fun x => A (r x)) l).capSpec (fun x => U (r x)))).SolvableSpec := by
    apply augment_replace_solvable trees A N k l hl htab U
    let N' := N.replaceByWeakeningsSpec (fun x => A (p x)) k
    have hp := augment_capped_projection N' trees U T hagrees
    obtain ⟨a, ha⟩ := (solvable_iff_within N' _).1 hrest
    obtain ⟨b, hb, _⟩ := hp.symm ▸ ha
    exact (solvable_iff_within (augment N' trees) _).2 ⟨b, hb⟩
  have hlin : tableLinearType (M.table l) (fun x => A (r x)) := by
    rw [htab]
    let Q := N.table k
    let e := relabelCoordinates (D := D) (p := p) (q := parent trees) inlEmb (fun _ => rfl) Q
    let hp := relabelCoordinates_parent (D := D) (p := p) (q := parent trees) inlEmb (fun _ => rfl) Q
    have hre := relabelRows (D := D) (p := p) (q := parent trees) inlEmb (fun _ => rfl) Q
    have hrect := reindexRectangular e hp hre (hNrect k)
    intro i
    refine ⟨Table.Rectangular.rectangularAt hrect i, ?_⟩
    obtain ⟨j, rfl⟩ := (Finset.equivMap inlEmb Q.scope).surjective i
    obtain ⟨θ, hθ, hL⟩ := (hlinear k j).2
    refine ⟨θ, ?_, hL⟩
    intro a b
    apply (hθ a b).trans
    let em := Finset.equivMap inlEmb Q.scope
    have hv (s : ScopeTuple (fun x => D (p x)) Q.scope) (t : Q.scope) :
        reindexRow e hp s (em t) = s t := by
      rw [reindexRow_apply]
      exact eq_of_heq ((cast_heq _ _).trans (dependentApply_heq s (em.symm_apply_apply t)))
    rw [sameColumn_iff_rows, sameColumn_iff_rows]
    constructor
    · rintro ⟨s, hs, t, ht, hsa, htb, hst⟩
      refine ⟨_, (hre s).mp hs, _, (hre t).mp ht, ?_, ?_, ?_⟩
      · exact (hv s j).trans hsa
      · exact (hv t j).trans htb
      · intro i hi
        obtain ⟨i, rfl⟩ := em.surjective i
        rw [hv, hv]
        exact hst i (fun hh => hi (congrArg em hh))
    · rintro ⟨s, hs, t, ht, hsa, htb, hst⟩
      obtain ⟨s, rfl⟩ := (reindexRow e hp).surjective s
      obtain ⟨t, rfl⟩ := (reindexRow e hp).surjective t
      refine ⟨s, (hre s).mpr hs, t, (hre t).mpr ht, (hv s j).symm.trans hsa,
        (hv t j).symm.trans htb, ?_⟩
      intro i hi
      exact (hv s i).symm.trans ((hst (em i) (fun e => hi (em.injective e))).trans (hv t i))
  have hi : (M.table l).scope.Nonempty := by
    rw [htab]
    exact Finset.Nonempty.map (f := inlEmb) (hne k)
  obtain ⟨i, hi⟩ := hi
  exact linearPinContradiction l (fun x => U (r x)) (fun x => hA (r x)) (fun x => hU (r x))
    (fun x => hClass (r x)) (augmentCompatible trees A N hJc hNc) (hsub hJa hNsub)
    hMfail hMrest ⟨i, hi⟩ hlin

end Attachment

section Linked

open private no_binary_fullDiagonal from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CoverObstructionUnderAbsorption

variable {X : Type v} {D : X → Type u} {n : ℕ}
  {N : TableInstance D} {f : DomainOperations D n}

private def projectedOccurrence (P : N.ProjectionInstance) (k : P.toInstanceSpec.Index) :
    N.ProjectedOccurrence P.retained :=
  P.occurrences.get ⟨k.val, by simpa [TableInstance.ProjectionInstance.toInstanceSpec] using k.isLt⟩

private theorem projectedOccurrence_mem (P : N.ProjectionInstance) (k : P.toInstanceSpec.Index) :
    projectedOccurrence P k ∈ P.occurrences := List.get_mem _ _

private theorem projectedOccurrence_table (P : N.ProjectionInstance) (k : P.toInstanceSpec.Index) :
    (projectedOccurrence P k).table = P.toInstanceSpec.table k := by
  simp [projectedOccurrence, TableInstance.table, TableInstance.ProjectionInstance.toInstanceSpec]

private noncomputable def projectionCoordinates {r : Finset X} (c : N.ProjectedOccurrence r)
    (h : ∀ x ∈ (N.table c.parent).scope, ∃ i : c.scope, i.val.val = x) :
    c.table.scope ≃ (N.table c.parent).scope :=
  Equiv.ofBijective (fun i => ⟨i.val.val, c.included i⟩) ⟨
    fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun i : (N.table c.parent).scope => i.val) he)),
    fun i => (h i.val i.property).imp fun _ he => Subtype.ext he⟩

private theorem projectionRows {r : Finset X} (c : N.ProjectedOccurrence r)
    (h : ∀ x ∈ (N.table c.parent).scope, ∃ i : c.scope, i.val.val = x)
    (a : ScopeTuple D (N.table c.parent).scope) :
    a ∈ (N.table c.parent).rows ↔
      reindexRow (p := id) (q := Subtype.val) (projectionCoordinates c h) (fun _ => rfl) a ∈ c.table.rows := by
  constructor
  · intro ha
    exact ⟨a, ha, fun i => by rw [reindexRow_apply]; rfl⟩
  · rintro ⟨b, hb, he⟩
    convert hb using 1
    funext j
    obtain ⟨i, rfl⟩ := (projectionCoordinates c h).surjective j
    have hi := he i
    rw [reindexRow_apply] at hi
    exact hi.symm

/-- Transfer the prime enlargement from the linked subinstance back to its cover occurrence. -/
private theorem linkedPrimeWeakening [Finite X] [∀ x, Finite (D x)]
    [∀ x, Nonempty (D x)] (U : ∀ x, Set (D x))
    (hf : specialWNUFamily f) (hcompat : N.CompatibleSpec (domainAlgebras f))
    (hcycle : N.CycleConsistentSpec) (hsol : N.SolvableSpec)
    (hcr : crucial N (domainAlgebras f) U)
    (hlinked : CrucialRectangularityAtRankSpec.linkedBridgeSubinstance N f) :
    ∃ (k : N.Index) (p : ℕ), p.Prime ∧ p ∣ (n - 1) ∧
      ∃ E : Set (ScopeTuple D (N.table k).scope × ZMod p),
        AbsorptionSpec.compatible (Algebra.pi (fun i : (N.table k).scope => domainAlgebras f i.val))
          (OperationIdentitiesSpec.algebra (fun a : Fin n → ZMod p => ∑ j, a j)) E ∧
        (N.table k).StrictWeakeningSpec (domainAlgebras f) (Bridges.Spec.leftProjection E) ∧
        ∀ r, (r, 0) ∈ E ↔ r ∈ (N.table k).rows := by
  classical
  obtain ⟨P, _, hscope, hlink, hbridge, _⟩ := hlinked
  let g : DomainOperations (fun x : P.retained => D x.val) n := fun x => f x.val
  have hfull (k : P.toInstanceSpec.Index) :
      ∀ x ∈ (N.table (projectedOccurrence P k).parent).scope,
        ∃ i : (projectedOccurrence P k).scope, i.val.val = x :=
    hscope _ (projectedOccurrence_mem P k)
  have hcov : ExpandedCoverSpec.expandedCover N Subtype.val P.toInstanceSpec := by
    intro k
    let c := projectedOccurrence P k
    have he := projectedOccurrence_table P k
    refine Or.inl ⟨?_, c.parent, ?_⟩
    · exact fun _ _ he => Subtype.ext (Subtype.ext he)
    · rw [← he]
      exact ⟨c.included, fun r hr => ⟨r, hr, fun _ => rfl⟩⟩
  have hcyc := expandedCover_cycleConsistent (fun x => inferInstance) hcov hcycle
  have hNcrit (k : N.Index) : (N.table k).CriticalSpec (domainAlgebras f) :=
    TableInstance.CrucialTable.critical N (domainAlgebras f) U k (hcompat k) (hcr.2 k)
  have hPcrit (k : P.toInstanceSpec.Index) : (P.toInstanceSpec.table k).CriticalSpec (domainAlgebras g) := by
    rw [← projectedOccurrence_table P k]
    let c := projectedOccurrence P k
    exact reindexCritical (projectionCoordinates c (hfull k)) (fun _ => rfl)
      (projectionRows c (hfull k)) (domainAlgebras f) (hNcrit c.parent)
  obtain ⟨k⟩ := hbridge.2.nonempty
  obtain ⟨a, ha⟩ := hsol
  have hnonempty : Nonempty (P.toInstanceSpec.table k).scope := by
    by_contra hn
    apply (hPcrit k).2.1
    apply Set.eq_univ_of_forall
    intro r
    have hs : (fun i : (P.toInstanceSpec.table k).scope => a i.val.val) ∈
        (P.toInstanceSpec.table k).rows := (P.restrict_solution ha) k
    have he : r = (fun i : (P.toInstanceSpec.table k).scope => a i.val.val) :=
      funext fun i => (hn ⟨i⟩).elim
    exact he.symm ▸ hs
  obtain ⟨i⟩ := hnonempty
  obtain ⟨σ, R, hσ, hR, hdiag⟩ :=
    TableInstance.exists_fullDiagonal_rowSelfBridge_of_bridgeConnected g P.toInstanceSpec
      ⟨hf.1, fun x => hf.2 x.val⟩ hcyc hbridge hPcrit hlink k i
  have hm : 3 ≤ n := by
    by_contra! hlo
    have he : n = 2 := by have := hf.1; omega
    subst n
    exact no_binary_fullDiagonal (g i.val) (hf.2 i.val.val) σ R hR hdiag
  obtain ⟨τ, hτ, hirr⟩ := (hbridge.1 k).2 i
  have hστ : σ = τ := Congruence.toSetoid_injective
    (Setoid.ext fun a b => (hσ a b).trans (hτ a b).symm)
  have hex := Bridges.primeWeakening
    (P.toInstanceSpec.table k) i g σ R hm (fun j : (P.toInstanceSpec.table k).scope => hf.2 j.val.val)
    (hPcrit k).1 (hcyc.1 k i) (Table.Rectangular.rectangularAt (hbridge.1 k).1 i)
    hσ (hστ.symm ▸ hirr) hR hdiag
  rw [← projectedOccurrence_table P k] at hex
  obtain ⟨p, hp, hd, E, hE, hweak, hzero⟩ := hex
  let c := projectedOccurrence P k
  let e := projectionCoordinates c (hfull k)
  let l := c.parent
  let F := reindexRow (p := id) (q := Subtype.val) e (fun _ => rfl)
  let E' : Set (ScopeTuple D (N.table l).scope × ZMod p) :=
    {t | (F t.1, t.2) ∈ E}
  have hleft (r : ScopeTuple D (N.table l).scope) :
      r ∈ Bridges.Spec.leftProjection E' ↔ F r ∈ Bridges.Spec.leftProjection E := by
    constructor
    · rintro ⟨⟨s, b⟩, hs, rfl⟩
      exact ⟨(F s, b), hs, rfl⟩
    · rintro ⟨⟨s, b⟩, hs, heq⟩
      refine ⟨(r, b), ?_, rfl⟩
      change (F r, b) ∈ E
      change s = F r at heq
      rw [← heq]
      exact hs
  refine ⟨l, p, hp, hd, E', ?_, ⟨?_, ?_⟩, ?_⟩
  · intro op a ha
    change (F (fun i => (domainAlgebras f i.val).op op (fun j => (a j).1 i)),
      ∑ j, (a j).2) ∈ E
    rw [show F (fun i => (domainAlgebras f i.val).op op (fun j => (a j).1 i)) =
        (fun i => (domainAlgebras g i.val).op op (fun j => F (a j).1 i)) from
      reindexRow_op e (fun _ => rfl) (domainAlgebras f) op (fun j => (a j).1)]
    exact hE op (fun j => (F (a j).1, (a j).2)) ha
  · apply Set.ssubset_iff_exists.mpr
    refine ⟨fun r hr => (hleft r).mpr (hweak.1.le ((projectionRows c (hfull k) r).mp hr)), ?_⟩
    obtain ⟨s, hs, hn⟩ := Set.exists_of_ssubset hweak.1
    obtain ⟨r, rfl⟩ := F.surjective s
    exact ⟨r, (hleft r).mpr hs, fun hr => hn ((projectionRows c (hfull k) r).mp hr)⟩
  · intro op a ha
    apply (hleft _).mpr
    change F (fun i => (domainAlgebras f i.val).op op (fun j => a j i)) ∈ _
    rw [show F (fun i => (domainAlgebras f i.val).op op (fun j => a j i)) =
        (fun i => (domainAlgebras g i.val).op op (fun j => F (a j) i)) from
      reindexRow_op e (fun _ => rfl) (domainAlgebras f) op a]
    exact hweak.2 op (fun j => F (a j)) (fun j => (hleft _).mp (ha j))
  · intro r
    exact (hzero (F r)).trans (projectionRows c (hfull k) r).symm

end Linked

section MixedSteps

private theorem mixedStepsImpossible {E F : Type u} [Finite E] [Finite F]
    [Nonempty E] [Nonempty F] {n : ℕ}
    {A : Algebra (OperationIdentitiesSpec.signature n) E}
    {B : Algebra (OperationIdentitiesSpec.signature n) F}
    {σ : Congruence A} {τ : Congruence B} {G : Set E} {H : Set F}
    {R : Set (E × F)} (hR : AbsorptionSpec.compatible A B R)
    (hpc : dividingStep () .PC σ G Set.univ) (hl : dividingStep () .L τ H Set.univ)
    (hleft : ∀ a, ∃ b, (a, b) ∈ R) (hright : ∀ b, ∃ a, (a, b) ∈ R)
    (hmiss : ∀ a ∈ G, ∀ b ∈ H, (a, b) ∉ R) : False := by
  let D : Fin 2 → Type u := Fin.cases E (fun _ => F)
  let M : ∀ i, Algebra (OperationIdentitiesSpec.signature n) (D i) :=
    Fin.cases A (fun _ => B)
  let : ∀ i, Finite (D i) := Fin.cases (inferInstance : Finite E) (fun _ => inferInstanceAs (Finite F))
  let pack (a : E) (b : F) : ∀ i, D i := Fin.cases a (fun _ => b)
  let R' : Set (∀ i, D i) := {r | (r 0, r 1) ∈ R}
  have hR' : IsSubuniverse (Algebra.pi M) R' := by
    intro op a ha
    exact hR op (fun j => (a j 0, a j 1)) ha
  let caps : ∀ i, Set (D i) := Fin.cases G (fun _ => H)
  let labels : ∀ i, StepType (M i) := Fin.cases (.PC σ) (fun _ => .L τ)
  have hsurj (i : Fin 2) : Function.Surjective (Strong.SurjectivePreimagesSpec.relationProjection hR' i) := by
    fin_cases i
    · intro a
      obtain ⟨b, hb⟩ := hleft a
      exact ⟨⟨pack a b, hb⟩, rfl⟩
    · intro b
      obtain ⟨a, ha⟩ := hright b
      exact ⟨⟨pack a b, ha⟩, rfl⟩
  have hind (i : Fin 2) : Strong.MinimalObstructionsSpec.individual (labels i) := by
    fin_cases i <;> exact trivial
  have hstrong (i : Fin 2) : isStrong (M i) () Set.univ := by
    fin_cases i
    · exact full_isStrong (M := A) hpc.1.1
    · exact full_isStrong (M := B) hl.1.1
  have hsteps (i : Fin 2) : isStep () (labels i) (caps i) Set.univ := by
    fin_cases i
    · exact hpc
    · exact hl
  have hempty : ¬ ∃ r ∈ R', ∀ i, r i ∈ caps i := by
    rintro ⟨r, hr, hc⟩
    exact hmiss (r 0) (hc 0) (r 1) (hc 1) hr
  have homit (i : Fin 2) : ∃ r ∈ R', r i ∈ Set.univ ∧ ∀ j, j ≠ i → r j ∈ caps j := by
    fin_cases i
    · obtain ⟨b, hb⟩ := hl.2.2.1
      obtain ⟨a, ha⟩ := hright b
      refine ⟨pack a b, ha, Set.mem_univ _, ?_⟩
      intro j hj
      fin_cases j
      · exact (hj rfl).elim
      · exact hb
    · obtain ⟨a, ha⟩ := hpc.2.2.1
      obtain ⟨b, hb⟩ := hleft a
      refine ⟨pack a b, hb, Set.mem_univ _, ?_⟩
      intro j hj
      fin_cases j
      · exact ha
      · exact (hj rfl).elim
  rcases Strong.minimalSubdirectObstruction hR' hsurj hind hstrong hsteps hempty homit with
    hba | ⟨ξ, hξ, _⟩ | ⟨_, hc⟩ | ⟨_, ξ, hξ, _⟩
  · have he : StepType.PC σ = .BA := hba 0
    cases he
  · have he : StepType.PC σ = .L (ξ 0) := hξ 0
    cases he
  · have he : StepType.PC σ = .C := hc 0
    cases he
  · have he : StepType.L τ = .PC (ξ 1) := hξ 1
    cases he

end MixedSteps

section PrimeField

open private subgroup_of_sum_closed from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Affine.PreservedTables

private theorem primeSumClosed_full {n p : ℕ} [Fact p.Prime] (hn : 2 ≤ n) {R : Set (ZMod p)}
    (hR : ∀ a : Fin n → ZMod p, (∀ i, a i ∈ R) → (∑ i, a i) ∈ R)
    (hzero : 0 ∈ R) (hne : ∃ b ∈ R, b ≠ 0) : R = Set.univ := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let S := AddSubgroup.closure R
  have he : (S : Set (ZMod p)) = R := subgroup_of_sum_closed hn R hzero hR
  obtain ⟨b, hb, hb0⟩ := hne
  apply Set.eq_univ_of_forall
  intro t
  let k := (t / b).val
  have hb' : b ∈ S := by
    change b ∈ (S : Set (ZMod p))
    rw [he]
    exact hb
  have h := S.nsmul_mem hb' k
  have hkt : k • b = t := by
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val, div_mul_cancel₀ _ hb0]
  rw [← he]
  exact hkt ▸ h

private def liftedPrimeSum {n p : ℕ} (a : Fin n → ULift.{u} (ZMod p)) :
    ULift.{u} (ZMod p) :=
  ULift.up (∑ i, (a i).down)

private theorem liftedPrimeSum_special {n p : ℕ} (hn : 2 ≤ n) (hd : p ∣ n - 1) :
    OperationIdentitiesSpec.specialWNU (liftedPrimeSum.{u} (n := n) (p := p)) := by
  classical
  have hn0 : ((n - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (n - 1) p).mpr hd
  have hex (i : Fin n) (a b : ULift.{u} (ZMod p)) :
      liftedPrimeSum (OperationIdentitiesSpec.oneException i a b) = b := by
    apply ULift.ext
    change (∑ j, (OperationIdentitiesSpec.oneException i a b j).down) = b.down
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have he : ∀ j ∈ (Finset.univ : Finset (Fin n)).erase i,
        (OperationIdentitiesSpec.oneException i a b j).down = a.down := by
      intro j hj
      simp [OperationIdentitiesSpec.oneException, Finset.ne_of_mem_erase hj]
    rw [Finset.sum_congr rfl he]
    simp only [OperationIdentitiesSpec.oneException, ite_true, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hn0, zero_mul, add_zero]
  refine ⟨⟨hn, ⟨by omega, fun a => ?_⟩, fun a b i j => (hex i a b).trans (hex j a b).symm⟩,
    fun i a b => hex i a _⟩
  let i : Fin n := ⟨0, by omega⟩
  have he : OperationIdentitiesSpec.oneException i a a = (fun _ => a) := by
    funext j
    change (if j = i then a else a) = a
    split <;> rfl
  exact he ▸ hex i a a

private theorem zero_linearStep {n p : ℕ} [Fact p.Prime] (hn : 2 ≤ n) (hd : p ∣ n - 1) :
    let F := OperationIdentitiesSpec.algebra (liftedPrimeSum.{u} (n := n) (p := p))
    dividingStep () .L (⊥ : Congruence F) {ULift.up 0} Set.univ := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let F := OperationIdentitiesSpec.algebra (liftedPrimeSum.{u} (n := n) (p := p))
  let θ : Congruence F := ⊥
  have hw := liftedPrimeSum_special.{u} hn hd
  let e : Hom F (OperationIdentitiesSpec.algebra (fun a : Fin n → ZMod p => ∑ i, a i)) :=
    ⟨ULift.down, fun _ _ => rfl⟩
  let e' := e.toAlgIso ⟨ULift.down_injective, fun z => ⟨ULift.up z, rfl⟩⟩
  let q := θ.quotientMap.toAlgIso
    ⟨fun a b h => (Congruence.bot_rel_iff a b).1 ((θ.quotientMap_eq_iff a b).1 h),
      θ.quotientMap_surjective⟩
  let g := e'.toHom.comp q.symm.toHom
  let e'' := g.toAlgIso (e'.toEquiv.bijective.comp q.symm.toEquiv.bijective)
  obtain ⟨hcover, hlin⟩ := Strong.fullCoverOfPrimeSumQuotient
    (w := liftedPrimeSum.{u}) θ hw ⟨p, Fact.out, hd, ⟨e''⟩⟩
  have hstep := (fullCoverLinearClass (w := liftedPrimeSum.{u}) θ (ULift.up 0) hw).2
    ⟨hlin, hcover⟩
  have he : {b | θ (ULift.up 0) b} = ({ULift.up 0} : Set (ULift.{u} (ZMod p))) := by
    ext b
    exact (Congruence.bot_rel_iff (ULift.up 0) b).trans eq_comm
  rwa [he] at hstep

end PrimeField

section RelaxTable

variable {X : Type v} {D : X → Type u} {N : TableInstance D} (k : N.Index)
  (R : Set (ScopeTuple D (N.table k).scope))

private def relaxTable : TableInstance D :=
  ⟨N.constraints.eraseIdx k.val ++ [⟨(N.table k).scope, R⟩]⟩

private theorem relaxTable_solutions (a : ∀ x, D x) :
    a ∈ (relaxTable k R).solutionsSpec ↔
      (∀ j : N.Index, j ≠ k → (N.table j).holdsSpec a) ∧
      (fun i : (N.table k).scope => a i.val) ∈ R := by
  rw [TableInstance.mem_solutions_iff]
  change (∀ T ∈ N.constraints.eraseIdx k.val ++ [⟨(N.table k).scope, R⟩], T.holdsSpec a) ↔ _
  simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq]
  refine and_congr_left fun _ => ?_
  constructor
  · intro h j hj
    apply h
    exact List.mem_eraseIdx_iff_getElem.mpr ⟨j.val, j.isLt, fun he => hj (Fin.ext he), rfl⟩
  · intro h T ht
    obtain ⟨j, hj, hne, rfl⟩ := List.mem_eraseIdx_iff_getElem.mp ht
    exact h ⟨j, hj⟩ (fun he => hne (congrArg Fin.val he))

private theorem relaxTable_cover (hR : (N.table k).rows ⊆ R) :
    ExpandedCoverSpec.expandedCover N id (relaxTable k R) := by
  apply TableInstance.Descendant.isExpandedCover
  intro T hT
  change T ∈ N.constraints.eraseIdx k.val ++ [⟨(N.table k).scope, R⟩] at hT
  rcases List.mem_append.mp hT with ht | ht
  · obtain ⟨j, hj, _, rfl⟩ := List.mem_eraseIdx_iff_getElem.mp ht
    exact ⟨N.table ⟨j, hj⟩, List.get_mem _ _, fun _ h => h, fun r hr => hr⟩
  · obtain rfl := List.mem_singleton.mp ht
    exact ⟨N.table k, List.get_mem _ _, fun _ h => h, fun r hr => hR hr⟩

private theorem relaxTable_compatible {S : UniversalAlgebra.Signature} (A : ∀ x, Algebra S (D x))
    (hN : N.CompatibleSpec A) (hR : (Table.mk (N.table k).scope R).CompatibleSpec A) :
    (relaxTable k R).CompatibleSpec A := by
  apply (TableInstance.compatible_iff_mem A).2
  intro T hT
  change T ∈ N.constraints.eraseIdx k.val ++ [⟨(N.table k).scope, R⟩] at hT
  rcases List.mem_append.mp hT with ht | ht
  · obtain ⟨j, hj, _, rfl⟩ := List.mem_eraseIdx_iff_getElem.mp ht
    exact hN ⟨j, hj⟩
  · obtain rfl := List.mem_singleton.mp ht
    exact hR

end RelaxTable

section MaximalCover

open private augment_solutions_iff from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.AttachRestrictedTrees

variable {X : Type v} {D : X → Type u} {n : ℕ} {f : DomainOperations D n} {y : X}
  {σ : Congruence (domainAlgebras f y)}

private theorem pinClass_op {x : X} (op : Fin n → D x) (r : Fin n → D y)
    (hr : ∀ j, op j ∈ pinClass y σ (σ.quotientMap (r j)) x) :
    f x op ∈ pinClass y σ (σ.quotientMap (f y r)) x := by
  intro e
  subst x
  change σ.quotientMap (f y op) = σ.quotientMap (f y r)
  change σ.quotientMap ((domainAlgebras f y).op () op) =
    σ.quotientMap ((domainAlgebras f y).op () r)
  rw [σ.quotientMap.map_op, σ.quotientMap.map_op]
  exact congrArg _ (funext fun j => hr j rfl)

private theorem maximalCoverContradiction [∀ x, Finite (D x)] [∀ x, Nonempty (D x)]
    {I : TableInstance D}
    {W Y : Type v} [Finite W] [Finite Y] {p : W → X} {r : Y → W}
    {J : TableInstance (fun w => D (p w))} {N : TableInstance (fun z => D (p (r z)))}
    (q : Quotient σ.toSetoid) (T : ∀ w, Set (D (p w)))
    (hI : I.SolvableSpec) (hJ : ExpandedCoverSpec.expandedCover I p J)
    (hN : ExpandedCoverSpec.expandedCover J r N)
    (hJcompat : J.CompatibleSpec (fun w => domainAlgebras f (p w)))
    (hNcompat : N.CompatibleSpec (fun z => domainAlgebras f (p (r z))))
    (hq : q ∉ attainableClasses p J y σ)
    (hmax : ∀ (V : Type v) (_ : Finite V) (s : V → X)
        (P : TableInstance (fun v => D (s v))),
        ExpandedCoverSpec.expandedCover I s P →
        P.CompatibleSpec (fun v => domainAlgebras f (s v)) →
        attainableClasses s P y σ ≠ Set.univ →
        attainableClasses p J y σ ⊆ attainableClasses s P y σ →
        attainableClasses s P y σ = attainableClasses p J y σ)
    (hstep : dividingStep () .PC σ (pinClass y σ q y) Set.univ)
    (hcr : crucial N (fun z => domainAlgebras f (p (r z))) (fun z => T (r z)))
    (trees : ∀ z : Y, RootedTree J (r z))
    (hroot : RootValuesAgree trees (fun w => pinClass y σ q (p w)) T)
    (k : N.Index) (l : ℕ) (hl : l.Prime) (hd : l ∣ n - 1)
    (E : Set (ScopeTuple (fun z => D (p (r z))) (N.table k).scope × ZMod l))
    (hE : AbsorptionSpec.compatible (Algebra.pi
        (fun i : (N.table k).scope => domainAlgebras f (p (r i.val))))
      (OperationIdentitiesSpec.algebra (fun a : Fin n → ZMod l => ∑ j, a j)) E)
    (hweak : (N.table k).StrictWeakeningSpec (fun z => domainAlgebras f (p (r z)))
      (Bridges.Spec.leftProjection E))
    (hzero : ∀ a, (a, 0) ∈ E ↔ a ∈ (N.table k).rows) : False := by
  classical
  let : Fact l.Prime := ⟨hl⟩
  let : NeZero l := ⟨hl.ne_zero⟩
  let A := domainAlgebras f
  let U := fun w => pinClass y σ q (p w)
  let L := relaxTable k (Bridges.Spec.leftProjection E)
  let B := fun j => A (p (r j))
  let s := p ∘ parent trees
  let P := augment (D := fun w => D (p w)) (p := r) L trees
  have hLcover : ExpandedCoverSpec.expandedCover J r L :=
    expandedCover_trans hN (relaxTable_cover k _ hweak.1.le)
  obtain ⟨hfin, hPcover, hproj, _, _⟩ := attachRestrictedTrees (J := J) (p := r) L U T trees hLcover hroot
  let := hfin
  have hcov : ExpandedCoverSpec.expandedCover I s P := expandedCover_trans hJ hPcover
  have hLc : L.CompatibleSpec B := relaxTable_compatible k _ B hNcompat hweak.2
  have hPc : P.CompatibleSpec (fun j => A (s j)) :=
    augmentCompatible trees (fun w => A (p w)) L hJcompat hLc
  have hql : q ∈ attainableClasses s P y σ := by
    obtain ⟨a, ha, hcap⟩ := ((N.replaceByWeakenings B k).cap_solvable_iff _).mp (hcr.2 k).2.1
    obtain ⟨hother, hall⟩ := (N.replaceByWeakenings_solutions_iff B k a).mp ha
    have hs : a ∈ solutionsWithin L (fun z => T (r z)) :=
      ⟨(relaxTable_solutions k _ a).2 ⟨hother, hall _ hweak⟩, hcap⟩
    obtain ⟨b, hb, _⟩ := hproj.symm ▸ hs
    exact (solvable_iff_within P _).2 ⟨b, hb⟩
  have hfull : attainableClasses s P y σ = Set.univ := by
    by_contra hproper
    have hsub : attainableClasses p J y σ ⊆ attainableClasses s P y σ := by
      intro e he
      exact expandedCover_lift_cap_solution (fun w => pinClass y σ e (p w)) hPcover he
    exact hq ((hmax _ hfin _ _ hcov hPc hproper hsub) ▸ hql)
  let M := OperationIdentitiesSpec.algebra (liftedPrimeSum.{u} (n := n) (p := l))
  -- Pull the common-class relation back along the quotient map at the first coordinate.
  -- This uses the PC step in the original ambient domain.
  let R : Set (D y × ULift.{u} (ZMod l)) :=
    {d | ∃ a ∈ P.solutionsSpec, (∀ x, a x ∈ pinClass y σ (σ.quotientMap d.1) (s x)) ∧
      ((fun i : (N.table k).scope => a (.inl i.val)), d.2.down) ∈ E}
  have hR : AbsorptionSpec.compatible (A y) M R := by
    intro op d h
    choose a ha hcap hE' using h
    let b (x : Variables trees) : D (s x) := (A (s x)).op op (fun j => a j x)
    refine ⟨b, ?_, ?_, ?_⟩
    · intro k'
      exact hPc k' op (fun j i => a j i.val) (fun j => ha j k')
    · intro x
      cases op
      exact pinClass_op (fun j => a j x) (fun j => (d j).1) (fun j => hcap j x)
    · exact hE op (fun j => ((fun i => a j (.inl i.val)), (d j).2.down)) hE'
  have hleft (a : D y) : ∃ b, (a, b) ∈ R := by
    have hmem : σ.quotientMap a ∈ attainableClasses s P y σ := by rw [hfull]; trivial
    obtain ⟨b, hb, hcap⟩ := (P.cap_solvable_iff _).1 hmem
    have hbase := (augment_solutions_iff (J := J) (p := r) L trees b).1 hb
    have hproj := ((relaxTable_solutions k _ _).1 hbase.1).2
    obtain ⟨⟨row, z⟩, hz, hrow⟩ := hproj
    change row = (fun i : (N.table k).scope => b (.inl i.val)) at hrow
    exact ⟨ULift.up z, b, hb, hcap, by rw [← hrow]; exact hz⟩
  have hmiss (a : D y) (ha : a ∈ pinClass y σ q y) :
      (a, ULift.up 0) ∉ R := by
    rintro ⟨b, hb, hcap, hz⟩
    have he : σ.quotientMap a = q := ha rfl
    have hb' : b ∈ solutionsWithin P (fun z => U (parent trees z)) := by
      refine ⟨hb, fun z => ?_⟩
      change b z ∈ pinClass y σ q (s z)
      rw [← he]
      exact hcap z
    have hc : (fun z => b (Sum.inl z)) ∈ solutionsWithin L (fun z => T (r z)) :=
      hproj ▸ Set.mem_image_of_mem _ hb'
    have hbHas := ((relaxTable_solutions k _ _).1 hc.1).1
    apply (hcr.2 k).1
    refine (N.cap_solvable_iff _).2 ⟨_, ?_, hc.2⟩
    intro j
    by_cases hj : j = k
    · subst j
      exact (hzero _).1 hz
    · exact hbHas j hj
  let V : Set (ZMod l) := {b | ∃ a, (a, ULift.up b) ∈ R}
  have hv0 : 0 ∈ V := by
    obtain ⟨a, ha⟩ := hI
    have hval : (fun z => a (p (r z))) ∈ N.solutionsSpec :=
      expandedCover_lift_solution (expandedCover_trans hJ hN) a ha
    refine ⟨a y, (fun z => a (s z)), expandedCover_lift_solution hcov a ha, ?_, ?_⟩
    · intro z hj
      have he : ∀ (x : X) (h : x = y), (h ▸ a x) = a y := by
        intro x h
        subst x
        rfl
      exact congrArg σ.quotientMap (he (s z) hj)
    · exact (hzero _).2 (hval k)
  obtain ⟨a, ha⟩ := hstep.2.2.1
  obtain ⟨b, hb⟩ := hleft a
  have hvne : ∃ z ∈ V, z ≠ 0 :=
    ⟨b.down, ⟨a, hb⟩, fun he => hmiss a ha (by cases b; cases he; exact hb)⟩
  have hvclosed (c : Fin n → ZMod l) (hc : ∀ i, c i ∈ V) : (∑ i, c i) ∈ V := by
    choose a ha using hc
    exact ⟨f y a, hR () (fun j => (a j, ULift.up (c j))) ha⟩
  have hn := hstep.1.1.2.1.1
  have hvfull := primeSumClosed_full hn hvclosed hv0 hvne
  have hright (z : ULift.{u} (ZMod l)) : ∃ a, (a, z) ∈ R := by
    obtain ⟨z⟩ := z
    have hz : z ∈ V := hvfull.symm ▸ Set.mem_univ z
    exact hz
  exact mixedStepsImpossible hR hstep (zero_linearStep.{u} hn hd) hleft hright
    (fun a ha z hz => (Set.mem_singleton_iff.mp hz).symm ▸ hmiss a ha)

end MaximalCover

end

open private pinClass_at_other pinClass_strong from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.MaximalMissingPolynomialClass

/-- ZF03 for supported incidence irreducibility, conditional on the two V214 statements. -/
theorem safetyOfPolynomialRestrictionSupported_conditional.{u, v}
    (_structure : CrucialStructureAndPreservationSpec.crucialStructureAndPreservation.{u, v})
    (structureSupported :
      CrucialStructureAndPreservationSpec.crucialStructureAndPreservationSupported.{u, v}) :
    SafetyOfPolynomialRestrictionSpec.safetyOfPolynomialRestrictionSupported.{u, v} := by
  classical
  intro X D n I f y σ G hf hcompat hcycle hirr hsol hstep
  let := I.finiteVariables
  let := I.finiteDomain
  let := I.nonemptyDomain
  let A := domainAlgebras f
  have hamb (x : X) : ambient (A x) () := ambient_of_special (hf.2 x)
  by_contra hmissing
  obtain ⟨_, _, W, hW, p, J, K, q, _, hJI, hJcomp, _, hJcycle, _, _, hq, hmax, hqstep,
    _, _, hTne, hTstrong, _, _, hKJ, _, hKcomp, hKn, hKcycle, hKirr, hKarc, hKcr⟩ :=
    maximalMissingPolynomialClass A I.toTableInstance y σ G hamb hcompat hcycle hirr hsol hstep hmissing
  let := hW
  let U := fun w => pinClass y σ q (p w)
  let T := ArcPruningTreesSpec.arcClosure J U
  let fK : DomainOperations (fun w => D (p w)) n := fun w => f (p w)
  let K' : AmbientTableInstance (fun w => D (p w)) :=
    ⟨K, hW, fun w => I.finiteDomain (p w), fun w => I.nonemptyDomain (p w)⟩
  have hKwnu : specialWNUFamily fK := ⟨hf.1, fun w => hf.2 (p w)⟩
  have hgreatest := arcClosure_greatest J U
  have hne (w : W) : Nonempty (D (p w)) := I.nonemptyDomain (p w)
  have hpinStrong := pinClass_strong q hamb I.nonemptyDomain hqstep
  have hcases (x : X) : pinClass y σ q x = Set.univ ∨
      ∃ ξ : Congruence (A x), dividingStep () .PC ξ (pinClass y σ q x) Set.univ := by
    by_cases h : x = y
    · subst x
      exact Or.inr ⟨σ, hqstep⟩
    · exact Or.inl (pinClass_at_other q h)
  obtain ⟨hrect, hlinear | hcover⟩ :=
    (structureSupported K' fK T hKwnu hKcomp hKcycle hKirr hKn hTstrong hKarc).1 hKcr
  · obtain ⟨_, hlin, hsub⟩ := hlinear
    obtain ⟨trees, hroot, _⟩ :=
      exists_attachedTreeWitnesses J id K U T hne hgreatest hTne hKJ
    exact linearAttachmentContradiction trees K U T hKJ hroot hJcomp hJcycle.1 hKcomp hsub
      (fun w => hamb (p w)) (fun w => hpinStrong (p w)) (fun w => hcases (p w))
      hKcr hKn hrect hlin
  · obtain ⟨Y, r, N, oldLabels, hNlab, hNcomp, hNcr, hNlinked⟩ := hcover
    let := N.finiteVariables
    have hNK : ExpandedCoverSpec.expandedCover K r N.toTableInstance :=
      (IsLabelledExpandedCover.isAlgebraExpandedCover hNlab).2
    have hNJ : ExpandedCoverSpec.expandedCover J r N.toTableInstance := expandedCover_trans (p := id) (q := r) hKJ hNK
    have hNcyc := expandedCover_cycleConsistent hne hNJ hJcycle
    have hNsol : N.toTableInstance.SolvableSpec := by
      obtain ⟨a, ha⟩ := hsol
      exact ⟨_, expandedCover_lift_solution (expandedCover_trans hJI hNJ) a ha⟩
    obtain ⟨k, l, hl, hd, E, hE, hweak, hzero⟩ :=
      linkedPrimeWeakening (f := fun z => f (p (r z))) (fun z => T (r z))
        ⟨hf.1, fun z => hf.2 (p (r z))⟩ hNcomp hNcyc hNsol hNcr hNlinked
    obtain ⟨trees, hroot, _⟩ :=
      exists_attachedTreeWitnesses J r N.toTableInstance U T hne hgreatest hTne hNJ
    exact maximalCoverContradiction (f := f) q T hsol hJI hNJ hJcomp hNcomp hq hmax hqstep
      hNcr trees hroot k l hl hd E hE hweak hzero

/-- ZF03 with the original incidence test. -/
theorem safetyOfPolynomialRestriction_conditional.{u, v}
    (structureClaim : CrucialStructureAndPreservationSpec.crucialStructureAndPreservation.{u, v})
    (structureSupported :
      CrucialStructureAndPreservationSpec.crucialStructureAndPreservationSupported.{u, v}) :
    SafetyOfPolynomialRestrictionSpec.safetyOfPolynomialRestriction.{u, v} := by
  intro X D n I f y σ G hW hcompat hcycle hirr hsol hstep
  exact safetyOfPolynomialRestrictionSupported_conditional structureClaim structureSupported
    I f y σ G hW hcompat hcycle (TableInstance.IncidenceIrreducible.supported hirr) hsol hstep

end TopicsUA.CSP

universe v8_closure_62266a7b33a66244_u0 v8_closure_62266a7b33a66244_u1
theorem _root_.«TopicsUA».«CSP».«safetyOfPolynomialRestriction» : _root_.«TopicsUA».«CSP».«SafetyOfPolynomialRestrictionSpec».«safetyOfPolynomialRestriction».{v8_closure_62266a7b33a66244_u0, v8_closure_62266a7b33a66244_u1} :=
  @_root_.«TopicsUA».«CSP».«safetyOfPolynomialRestriction_conditional».{v8_closure_62266a7b33a66244_u0, v8_closure_62266a7b33a66244_u1} (@_root_.«TopicsUA».«CSP».«crucialStructureAndPreservation».{v8_closure_62266a7b33a66244_u0, v8_closure_62266a7b33a66244_u1}) (@_root_.«TopicsUA».«CSP».«crucialStructureAndPreservationSupported».{v8_closure_62266a7b33a66244_u0, v8_closure_62266a7b33a66244_u1})
theorem _root_.«TopicsUA».«CSP».«safetyOfPolynomialRestrictionSupported» : _root_.«TopicsUA».«CSP».«SafetyOfPolynomialRestrictionSpec».«safetyOfPolynomialRestrictionSupported».{v8_closure_62266a7b33a66244_u0, v8_closure_62266a7b33a66244_u1} :=
  @_root_.«TopicsUA».«CSP».«safetyOfPolynomialRestrictionSupported_conditional».{v8_closure_62266a7b33a66244_u0, v8_closure_62266a7b33a66244_u1} (@_root_.«TopicsUA».«CSP».«crucialStructureAndPreservation».{v8_closure_62266a7b33a66244_u0, v8_closure_62266a7b33a66244_u1}) (@_root_.«TopicsUA».«CSP».«crucialStructureAndPreservationSupported».{v8_closure_62266a7b33a66244_u0, v8_closure_62266a7b33a66244_u1})
