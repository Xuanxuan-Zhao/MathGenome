import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.FiniteCSPDecisionCorrectness
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.FiniteCSPDecisionProcedure
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.SafetyOfNonlinearRestrictions
import Batteries.Tactic.OpenPrivate

namespace TopicsUA.CSP.FiniteDecisionCorrectness

open UniversalAlgebra WalksSpec FiniteDecisionSpec FiniteDecision
open Affine Affine.BasicSpec Affine.LiftingQueriesSpec
open ExplicitCSPTablesSpec (explicitTableDecidableEq)

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u v s

variable {A : Type u} [Fintype A] [LinearOrder A] {m : ℕ} {w : (Fin m → A) → A}

open private cap_case normalize_case capEquiv maximumSize_cap maximumSize_keep_le
  arity_normalize_le from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.FiniteCSPDecisionProcedure

private theorem explicitSolutions {V : Type v} {D : V → Type u}
    (ts : List (ExplicitTable D)) (a : ∀ x, D x) :
    a ∈ (explicitTableInstance ts).solutionsSpec ↔ ∀ T ∈ ts, T.toTable.holdsSpec a := by
  rw [TableInstance.mem_solutions_iff]
  change (∀ R ∈ ts.map ExplicitTable.toTable, R.holdsSpec a) ↔ _
  constructor
  · intro h T hT
    exact h T.toTable (List.mem_map_of_mem hT)
  · intro h R hR
    obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hR
    exact h T hT

private theorem explicitCompatible {V : Type v} {D : V → Type u}
    (ts : List (ExplicitTable D)) (f : DomainOperations D m) :
    (explicitTableInstance ts).CompatibleSpec (domainAlgebras f) ↔
      ∀ T ∈ ts, T.toTable.CompatibleSpec (domainAlgebras f) := by
  constructor
  · intro h T hT
    have hmem : T.toTable ∈ (explicitTableInstance ts).constraints := List.mem_map_of_mem hT
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp hmem
    change (explicitTableInstance ts).table k = T.toTable at hk
    rw [← hk]
    exact h k
  · intro h k
    obtain ⟨T, hT, he⟩ := List.mem_map.mp (List.get_mem (l := (explicitTableInstance ts).constraints) k)
    change T.toTable = (explicitTableInstance ts).table k at he
    rw [← he]
    exact h T hT

private theorem normalize_none {S : Frame.{u,v} w} (hn : S.normalize = none) :
    ¬ S.meaning.SolvableSpec := by
  rintro ⟨a, ha⟩
  obtain ⟨ts, h, _⟩ := (ExplicitCSPTables.normalize_input_correct S.tables a).mpr ha
  simp [Frame.normalize, h] at hn

private theorem normalize_solvable {S T : Frame.{u,v} w} (hn : S.normalize = some T) :
    T.meaning.SolvableSpec ↔ S.meaning.SolvableSpec := by
  obtain ⟨ts, hts, rfl⟩ := normalize_case hn
  have h (a : ∀ x, S.D x) :
      a ∈ (explicitTableInstance ts).solutionsSpec ↔ a ∈ S.meaning.solutionsSpec := by
    change _ ↔ a ∈ (explicitTableInstance S.tables).solutionsSpec
    simpa only [hts, Option.some.injEq, exists_eq_left'] using
      ExplicitCSPTables.normalize_input_correct S.tables a
  exact exists_congr h

private theorem normalize_compatible {S T : Frame.{u,v} w}
    (hc : S.meaning.CompatibleSpec (domainAlgebras S.operations))
    (hn : S.normalize = some T) :
    T.meaning.CompatibleSpec (domainAlgebras T.operations) := by
  obtain ⟨ts, hts, rfl⟩ := normalize_case hn
  apply (explicitCompatible _ _).mpr
  intro Q hQ
  obtain ⟨R, hR, rfl⟩ := ((ExplicitCSPTables.normalize_input_form _ _ hts).2.2 Q hQ).2.2.2
  rw [ExplicitCSPTables.normalize_correct]
  exact R.toTable.normalize_compatible _ ((explicitCompatible _ _).mp hc R hR)

private theorem normalize_arity {S T : Frame.{u,v} w} {k : ℕ}
    (ha : arityBounded k S) (hn : S.normalize = some T) : arityBounded k T := by
  obtain ⟨ts, hts, rfl⟩ := normalize_case hn
  intro Q hQ
  obtain ⟨R, hR, rfl⟩ := ((ExplicitCSPTables.normalize_input_form _ _ hts).2.2 Q hQ).2.2.2
  exact (arity_normalize_le R).trans (ha R hR)

private theorem baseCase_correct {S T : Frame.{u,v} w} (hn : S.normalize = some T)
    {b : Bool} (hb : T.baseCase = some b) : b = true ↔ T.meaning.SolvableSpec := by
  obtain ⟨ts, hts, rfl⟩ := normalize_case hn
  obtain ⟨_, hd, ht⟩ := ExplicitCSPTables.normalize_input_form _ _ hts
  unfold Frame.baseCase at hb
  split at hb
  · next hempty =>
    cases hb
    have he : ts = [] := List.isEmpty_iff.mp hempty
    subst ts
    exact ⟨fun _ => ExplicitCSPTables.base_cases.1 hd, fun _ => rfl⟩
  · split at hb
    · cases hb
      have htrue : ts.all (fun T => decide T.rows.Nonempty) = true :=
        List.all_eq_true.mpr fun T hT => decide_eq_true ((ht T hT).1)
      simp only [htrue, true_iff]
      let a : ∀ x, S.D x := fun x => (hd x).some
      refine ⟨a, (explicitSolutions ts a).mpr ?_⟩
      intro R hR
      obtain ⟨r, hr⟩ := (ht R hR).1
      have he : (fun i : R.scope => a i.val) = r := by
        funext i
        have hc : Fintype.card (S.D i.val) ≤ 1 :=
          calc
            Fintype.card (S.D i.val) = (S.domains i.val).card := Fintype.card_coe _
            _ ≤ S.maximumSize := Finset.le_sup (f := fun x => (S.domains x).card) (Finset.mem_univ i.val)
            _ ≤ 1 := by assumption
        exact (Fintype.card_le_one_iff.mp hc) _ _
      change (fun i : R.scope => a i.val) ∈ R.rows
      rwa [he]
    · contradiction

private theorem cappedTable_holds (S : Frame.{u,v} w) (C : ∀ x, Finset (S.D x))
    (T : ExplicitTable S.D) (a : ∀ x, ↥(C x)) :
    (S.cappedTable C T).toTable.holdsSpec (fun x => capEquiv (C x) (a x)) ↔
    T.toTable.holdsSpec (fun x => (a x).val) := by
  change (fun i : T.scope => Frame.retypeValue (a i.val)) ∈
      (ExplicitCSPTablesSpec.cap T C).rows.image (fun r i => Frame.retypeValue (r i)) ↔
      (fun i : T.scope => (a i.val).val) ∈ T.rows
  constructor
  · intro h
    obtain ⟨r, hr, he⟩ := Finset.mem_image.mp h
    have er : r = fun i : (ExplicitCSPTablesSpec.cap T C).scope => a i.val := by
      funext i
      exact (capEquiv (C i.val)).injective (congrFun he i)
    subst r
    exact (Finset.mem_filter.mp hr).2
  · intro ha
    exact Finset.mem_image.mpr ⟨fun i => a i.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩

private theorem cap_solvable {S R : Frame.{u,v} w} {C : ∀ x, Finset (S.D x)}
    (h : S.cap C = some R) :
    R.meaning.SolvableSpec ↔ ∃ a ∈ S.meaning.solutionsSpec, ∀ x, a x ∈ C x := by
  obtain ⟨hc, rfl⟩ := cap_case h
  constructor
  · rintro ⟨b, hb⟩
    let a (x : S.Variable) : ↥(C x) := (capEquiv (C x)).symm (b x)
    refine ⟨fun x => (a x).val, (explicitSolutions _ _).mpr ?_, fun x => (a x).property⟩
    intro T hT
    apply (cappedTable_holds S C T a).mp
    simpa only [a, Equiv.apply_symm_apply] using
      (explicitSolutions _ b).mp hb _ (List.mem_map_of_mem hT)
  · rintro ⟨a, ha, hC⟩
    let b (x : S.Variable) : ↥(C x) := ⟨a x, hC x⟩
    refine ⟨fun x => capEquiv (C x) (b x), (explicitSolutions _ _).mpr ?_⟩
    intro T hT
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hT
    exact (cappedTable_holds S C Q b).mpr ((explicitSolutions _ a).mp ha Q hQ)

private theorem cap_arity {S R : Frame.{u,v} w} {C : ∀ x, Finset (S.D x)} {k : ℕ}
    (ha : arityBounded k S) (h : S.cap C = some R) : arityBounded k R := by
  obtain ⟨_, rfl⟩ := cap_case h
  intro T hT
  obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hT
  exact ha Q hQ

private theorem cap_compatible {S R : Frame.{u,v} w} {C : ∀ x, Finset (S.D x)}
    (hcompat : S.meaning.CompatibleSpec (domainAlgebras S.operations))
    (h : S.cap C = some R) :
    R.meaning.CompatibleSpec (domainAlgebras R.operations) := by
  obtain ⟨hc, rfl⟩ := cap_case h
  apply (explicitCompatible _ _).mpr
  intro T hT
  obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hT
  let Q' := ExplicitCSPTablesSpec.cap Q C
  intro op a ha
  change (fun i : Q.scope => _) ∈ (Q'.rows.image fun r i => Frame.retypeValue (r i))
  have hw (j : Fin m) : ∃ r ∈ Q'.rows, (fun i => Frame.retypeValue (r i)) = a j :=
    Finset.mem_image.mp (ha j)
  choose r hr he using hw
  let t (i : Q.scope) : S.D i.val := S.operations i.val (fun j => (r j i).val)
  have ht (i : Q.scope) : t i ∈ C i.val := by
    obtain ⟨b, hb, hval⟩ := Finset.mem_image.mp ((hc i.val) (fun j => a j i))
    refine (show b = t i from Subtype.ext ?_) ▸ hb
    exact hval.trans (congrArg w (funext fun j => (congrArg Subtype.val (congrFun (he j) i)).symm))
  apply Finset.mem_image.mpr
  refine ⟨fun i => ⟨t i, ht i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · exact (explicitCompatible _ _).mp hcompat Q hQ op (fun j i => (r j i).val)
      (fun j => (Finset.mem_filter.mp (hr j)).2)
  · funext i
    apply Subtype.ext
    exact congrArg w (funext fun j => congrArg Subtype.val (congrFun (he j) i))

private theorem operationOnSolutions {V : Type v} {D : V → Type u}
    (I : TableInstance D) (f : DomainOperations D m)
    (hc : I.CompatibleSpec (domainAlgebras f)) (a : Fin m → I.Assignment)
    (ha : ∀ j, a j ∈ I.solutionsSpec) :
    (fun x => f x (fun j => a j x)) ∈ I.solutionsSpec := by
  intro k
  exact hc k () (fun j i => a j i.val) (fun j => ha j k)

private theorem unaryCompatible {V : Type v} {D : V → Type u}
    (I : TableInstance D) (f : DomainOperations D m)
    (hc : I.CompatibleSpec (domainAlgebras f)) (x : V) :
    IsSubuniverse (domainAlgebras f x) (I.solutionUnarySpec x) := by
  intro sym a ha
  have hw (i : Fin m) : ∃ t ∈ I.solutionsSpec, t x = a i := ha i
  choose t ht he using hw
  exact ⟨_, operationOnSolutions I f hc t ht, congrArg (f x) (funext he)⟩

private def singleCap (S : Frame.{u,v} w) (x : S.Variable) (C : Finset (S.D x)) :
    ∀ y, Finset (S.D y) :=
  fun y => if h : x = y then h ▸ C else Finset.univ

private theorem singleCap_mem (S : Frame.{u,v} w) (x : S.Variable) (C : Finset (S.D x))
    (a : ∀ y, S.D y) : (∀ y, a y ∈ singleCap S x C y) ↔ a x ∈ C := by
  refine ⟨fun h => by simpa [singleCap] using h x, fun h y => ?_⟩
  by_cases e : x = y
  · subst y
    simpa [singleCap] using h
  · simp [singleCap, e]

private theorem singleCap_compatible (S : Frame.{u,v} w) (x : S.Variable)
    (C : Finset (S.D x))
    (hc : IsSubuniverse (domainAlgebras S.operations x) (C : Set (S.D x))) :
    ∀ y, IsSubuniverse (domainAlgebras S.operations y) (singleCap S x C y : Set (S.D y)) := by
  intro y
  by_cases e : x = y
  · subst y
    simpa [singleCap] using hc
  · rw [singleCap, dif_neg e, Finset.coe_univ]
    intro _ _ _
    exact Set.mem_univ _

private def actionCorrect (S : Frame.{u,v} w) : Action.{u,v} w → Prop
  | .answer b => b = true ↔ S.meaning.SolvableSpec
  | .restart R => R.meaning.SolvableSpec ↔ S.meaning.SolvableSpec

private def actionCompatible (S : Frame.{u,v} w) (k : ℕ) : Action.{u,v} w → Prop
  | .answer _ => True
  | .restart R => arityBounded k R ∧ R.meaning.CompatibleSpec (domainAlgebras R.operations)

private theorem action_cap {S : Frame.{u,v} w} {C : ∀ x, Finset (S.D x)} {k : ℕ}
    (ha : arityBounded k S) (hs : S.meaning.CompatibleSpec (domainAlgebras S.operations))
    (hc : ∀ x, IsSubuniverse (domainAlgebras S.operations x) (C x : Set (S.D x)))
    (he : (∃ a ∈ S.meaning.solutionsSpec, ∀ x, a x ∈ C x) ↔ S.meaning.SolvableSpec) :
    actionCorrect S (restart (S.cap C)) ∧ actionCompatible S k (restart (S.cap C)) := by
  obtain ⟨R, hR⟩ := cap_of_compatible S C hc
  rw [hR]
  exact ⟨(cap_solvable hR).trans he, cap_arity ha hR, cap_compatible hs hR⟩

private theorem action_capAt {S : Frame.{u,v} w} {x : S.Variable} {C : Finset (S.D x)} {k : ℕ}
    (ha : arityBounded k S) (hs : S.meaning.CompatibleSpec (domainAlgebras S.operations))
    (hc : IsSubuniverse (domainAlgebras S.operations x) (C : Set (S.D x)))
    (hp : C ⊂ Finset.univ)
    (he : (∃ a ∈ S.meaning.solutionsSpec, a x ∈ C) ↔ S.meaning.SolvableSpec) :
    actionCorrect S (restart (capAt S x C)) ∧ actionCompatible S k (restart (capAt S x C)) := by
  by_cases hn : C.Nonempty
  · unfold capAt
    rw [if_pos ⟨hn, hp⟩]
    exact action_cap ha hs (singleCap_compatible S x C hc)
      ((exists_congr fun a => and_congr_right fun _ => singleCap_mem S x C a).trans he)
  · unfold capAt
    rw [if_neg (fun h => hn h.1)]
    exact ⟨⟨Bool.noConfusion, fun h => by
      obtain ⟨a, _, hC⟩ := he.mpr h
      exact (hn ⟨a x, hC⟩).elim⟩, trivial⟩

private theorem callBelow_correct (data : FixedData w) {entry current Q : Frame.{u,v} w}
    (recur : (T : Frame.{u,v} w) → Edge data T entry → Bool)
    (hIH : ∀ T h, (∃ P : Frame.{u,v} w, P.normalize = some T) → arityBounded data.arityBound T →
      T.meaning.CompatibleSpec (domainAlgebras T.operations) →
      (recur T h = true ↔ T.meaning.SolvableSpec))
    (hq : RankLE (current.rank data.arityBound) (entry.rank data.arityBound))
    (ha : arityBounded data.arityBound Q)
    (hc : Q.meaning.CompatibleSpec (domainAlgebras Q.operations))
    (hs : ∀ T, Q.normalize = some T → T.baseCase = none → Edge data T current) :
    callBelow data entry recur Q = true ↔ Q.meaning.SolvableSpec := by
  cases hn : Q.normalize with
  | none =>
    rw [callBelow, hn]
    exact ⟨Bool.noConfusion, fun h => (normalize_none hn h).elim⟩
  | some T =>
    cases hb : T.baseCase with
    | some b =>
      simp only [callBelow, hn, hb]
      exact (baseCase_correct hn hb).trans (normalize_solvable hn)
    | none =>
      have hloc := hs T hn hb
      rw [callBelow_of_schedule data entry current Q T recur hq hn hb hloc]
      exact (hIH T _ ⟨Q, hn⟩ (normalize_arity ha hn) (normalize_compatible hc hn)).trans (normalize_solvable hn)

open private allWeakened_mem from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.FiniteCSPDecisionProcedure

private theorem allWeakened_superset (S : Frame.{u,v} w) :
    S.meaning.solutionsSpec ⊆ (allWeakened S).meaning.solutionsSpec := by
  intro a ha
  apply (explicitSolutions _ a).mpr
  intro Q hQ
  obtain ⟨T, hT, hw⟩ := (allWeakened_mem S Q).mp hQ
  apply (ExplicitCSPTables.weakening_correct S.operations T a).mpr ?_ Q hw
  intro R hR
  exact hR.1.1 ((explicitSolutions _ a).mp ha T hT)

private theorem allWeakened_compatible (S : Frame.{u,v} w) :
    (allWeakened S).meaning.CompatibleSpec (domainAlgebras (allWeakened S).operations) := by
  apply (explicitCompatible _ _).mpr
  intro Q hQ
  obtain ⟨T, _, h⟩ := (allWeakened_mem S Q).mp hQ
  obtain ⟨_, _, hsc, hc, _⟩ := (ExplicitCSPTables.weakening_cylinder S.operations T Q).mp h
  exact hc

private theorem allWeakened_arity (S : Frame.{u,v} w) {k : ℕ} (ha : arityBounded k S) :
    arityBounded k (allWeakened S) := by
  intro Q hQ
  obtain ⟨T, hT, h⟩ := (allWeakened_mem S Q).mp hQ
  obtain ⟨_, _, hsc, _, _⟩ := (ExplicitCSPTables.weakening_cylinder S.operations T Q).mp h
  exact (Finset.card_le_card hsc).trans (ha T hT)

private theorem pin_correct (S : Frame.{u,v} w) (x : S.Variable) (a : S.D x)
    (hid : ∀ y b, S.operations y (fun _ => b) = b) (call : Frame.{u,v} w → Bool)
    (hcall : ∀ R, pinAt S x a = some R → (call R = true ↔ R.meaning.SolvableSpec)) :
    ((pinAt S x a).map call).getD false = true ↔ a ∈ S.meaning.solutionUnarySpec x := by
  let C : Finset (S.D x) := {a}
  have hc : IsSubuniverse (domainAlgebras S.operations x) (C : Set (S.D x)) := by
    intro sym b hb
    have he : b = fun _ => a := funext fun i => Finset.mem_singleton.mp (hb i)
    subst b
    exact Finset.mem_singleton.mpr (hid x a)
  obtain ⟨R, hR⟩ := cap_of_compatible S (singleCap S x C) (singleCap_compatible S x C hc)
  have hp : pinAt S x a = some R := by
    change S.cap _ = some R
    convert hR using 2
    funext y
    by_cases he : x = y
    · subst y
      simp [singleCap, C]
    · simp [singleCap, he]
  rw [hp]
  change call R = true ↔ _
  rw [hcall R hp, cap_solvable hR]
  exact exists_congr fun b => and_congr_right fun _ =>
    (singleCap_mem S x C b).trans Finset.mem_singleton

private theorem weakened_pin_correct (data : FixedData w) {entry S : Frame.{u,v} w}
    (recur : (T : Frame.{u,v} w) → Edge data T entry → Bool)
    (hIH : ∀ T h, (∃ P : Frame.{u,v} w, P.normalize = some T) → arityBounded data.arityBound T →
      T.meaning.CompatibleSpec (domainAlgebras T.operations) →
      (recur T h = true ↔ T.meaning.SolvableSpec))
    (hq : RankLE (S.rank data.arityBound) (entry.rank data.arityBound))
    (ha : arityBounded data.arityBound S) (hs : subdirectTables S)
    (hid : ∀ y b, S.operations y (fun _ => b) = b) (x : S.Variable) (a : S.D x) :
    ((pinAt (allWeakened S) x a).map (callBelow data entry recur)).getD false = true ↔
      a ∈ (allWeakened S).meaning.solutionUnarySpec x := by
  refine pin_correct (allWeakened S) x a hid _ ?_
  intro R hR
  have hcap : (allWeakened S).cap _ = some R := hR
  exact callBelow_correct data recur hIH hq (cap_arity (allWeakened_arity S ha) hcap)
    (cap_compatible (allWeakened_compatible S) hcap)
    (fun T => simultaneousWeakeningSchedule data S ha hs x a R T hR)

private theorem subdirectTest_correct {S : Frame.{u,v} w} {k : ℕ} (call : Frame.{u,v} w → Bool)
    (ha : arityBounded k S) (hc : S.meaning.CompatibleSpec (domainAlgebras S.operations))
    (hp : ∀ x (a : S.D x),
      ((pinAt (allWeakened S) x a).map call).getD false = true ↔
        a ∈ (allWeakened S).meaning.solutionUnarySpec x) :
    match subdirectTest S call with
    | none => (allWeakened S).meaning.SubdirectSolutionsSpec
    | some out => actionCorrect S (restart out) ∧ actionCompatible S k (restart out) := by
  cases h : subdirectTest S call with
  | none => exact fun x a => (hp x a).mp (subdirectTest_acceptsPins S call h x a)
  | some out =>
    unfold subdirectTest at h
    obtain ⟨x, _, hx⟩ := List.exists_of_findSome?_eq_some h
    let C : Finset (S.D x) := Finset.univ.filter fun a => ((pinAt (allWeakened S) x a).map call).getD false
    change (if C = Finset.univ then none else some (capAt S x C)) = some out at hx
    split at hx
    · contradiction
    · next hproper =>
      cases hx
      have hm (a : S.D x) : a ∈ C ↔ a ∈ (allWeakened S).meaning.solutionUnarySpec x := by
        exact (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ a))).trans (hp x a)
      have hC : (C : Set (S.D x)) = (allWeakened S).meaning.solutionUnarySpec x :=
        Set.ext hm
      apply action_capAt ha hc (hC.symm ▸ unaryCompatible _ _ (allWeakened_compatible S) x)
        (Finset.ssubset_univ_iff.mpr hproper)
      exact ⟨fun ⟨a, hs, _⟩ => ⟨a, hs⟩, fun ⟨a, hs⟩ =>
        ⟨a, hs, (hm _).mpr ⟨a, allWeakened_superset S hs, rfl⟩⟩⟩

section ProjectionPins

open IrreducibilityQueriesSpec
open private projectTable_eq relabeledTable from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Consistency.IrreducibilityQueries
open private maximumSize_eq_za03 orderedPin_start from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.FiniteCSPDecisionProcedure

private theorem projected_compatible (S : Frame.{u,v} w) (U : Finset S.Variable)
    (hc : S.meaning.CompatibleSpec (domainAlgebras S.operations)) :
    let T := S.retained (fun x : U => x.val) (S.tables.map (projectTable U))
    T.meaning.CompatibleSpec (domainAlgebras T.operations) := by
  intro T
  apply (explicitCompatible _ _).mpr
  intro R hR
  obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hR
  rw [projectTable_eq]
  intro sym a ha
  have hr (j : Fin m) : ∃ r ∈ Q.toTable.rows, ∀ i : (relabeledTable U Q.toTable).scope,
      r ⟨i.val.val, Finset.mem_subtype.mp i.property⟩ = a j i := ha j
  choose r hr he using hr
  refine ⟨fun i => S.operations i.val (fun j => r j i),
    (explicitCompatible _ _).mp hc Q hQ sym r hr, ?_⟩
  intro i
  exact congrArg (S.operations i.val.val) (funext fun j => he j i)

private theorem projected_arity (S : Frame.{u,v} w) (U : Finset S.Variable) {k : ℕ}
    (ha : arityBounded k S) :
    arityBounded k (S.retained (fun x : U => x.val) (S.tables.map (projectTable U))) := by
  intro R hR
  obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hR
  change (Q.scope.subtype (· ∈ U)).card ≤ k
  rw [Finset.card_subtype]
  exact (Finset.card_filter_le _ _).trans (ha Q hQ)

private theorem projection_oracle_correct (data : FixedData w) {entry S : Frame.{u,v} w}
    (recur : (T : Frame.{u,v} w) → Edge data T entry → Bool)
    (hIH : ∀ T h, (∃ P : Frame.{u,v} w, P.normalize = some T) → arityBounded data.arityBound T →
      T.meaning.CompatibleSpec (domainAlgebras T.operations) →
      (recur T h = true ↔ T.meaning.SolvableSpec))
    (hq : RankLE (S.rank data.arityBound) (entry.rank data.arityBound))
    (root : S.Variable) :
    let C := testComponent S root
    ∀ (hC : ParentConditions C.vars C.tables C.operations (Fintype.card A) data.arityBound)
      (seed : Run C.D (Fintype.card A)), seed ∈ starts C.operations →
      ∀ (x : reached (run C.vars C.tables seed)) (a : C.D x.val),
        let q := pinQuery (run C.vars C.tables seed) C.tables x a
        ((queryFrame C q).map (callBelow data entry recur)).getD false = true ↔ q.Solvable := by
  intro C hC seed hs x a q
  let P := C.retained (fun y : q.retained => y.val) q.tables
  have hc := IrreducibilityQueries.queryCapsCompatible C.vars C.tables C.operations data.arityBound hC seed hs x a
  obtain ⟨R, hR⟩ := cap_of_compatible P q.caps hc
  have hf : queryFrame C q = some R := hR
  rw [hf]
  change callBelow data entry recur R = true ↔ q.Solvable
  have hcP := projected_compatible C q.retained hC.2.2.2.2.2.2.2.2.1
  have haP := projected_arity C q.retained (fun T hT => (hC.2.2.2.2.1 T hT).2)
  rw [callBelow_correct data recur hIH hq (cap_arity haP hR) (cap_compatible hcP hR)]
  · exact (cap_solvable hR).trans (TableInstance.cap_solvable_iff _ _).symm
  · intro T hn _
    apply Or.inl
    change T.maximumSize < S.maximumSize
    rw [maximumSize_cap hR hn]
    have hdec := IrreducibilityQueries.recursiveDomainDecrease
      C.vars C.tables C.operations data.arityBound hC seed hs x a
    rw [← maximumSize_eq_za03 C] at hdec
    exact hdec.trans_le (maximumSize_keep_le S _ _)

private theorem firstFailed_cache (S : Frame.{u,v} w) (d : ℕ) (oracle : Query S.D → Bool)
    (ps : List (Pin S.D d)) (seen : PinCache S)
    (hseen : CacheAccurate S oracle seen) {rec : FailedPin S.D d} {out : PinCache S}
    (h : firstFailed S d oracle ps seen = some (rec, out)) : CacheAccurate S oracle out := by
  induction ps generalizing seen with
  | nil => simp [firstFailed] at h
  | cons p ps ih =>
    cases he : preparePin S.vars S.tables p with
    | none => exact ih seen hseen (by simpa [firstFailed, he] using h)
    | some r =>
      have hb := cachedReply_exact S oracle (r.repin r.value) seen hseen
      simp only [firstFailed, he] at h
      split at h
      · exact ih _ hb.2 h
      · cases h
        exact hb.2

private theorem irreducibilityTest_correct (data : FixedData w) {S : Frame.{u,v} w}
    (call : Frame.{u,v} w → Bool)
    (hd : ∀ x, Nonempty (S.D x)) (hr : ∀ T ∈ S.tables, T.rows.Nonempty)
    (ha : arityBounded data.arityBound S)
    (hw : specialWNUFamily S.operations) (hcy : S.meaning.CycleConsistentSpec)
    (hc : S.meaning.CompatibleSpec (domainAlgebras S.operations))
    (hq : ∀ root ∈ componentRoots S,
      let C := testComponent S root
      ∀ (seed : Run C.D (Fintype.card A)), seed ∈ starts C.operations →
      ∀ (x : reached (run C.vars C.tables seed)) (a : C.D x.val),
        let q := pinQuery (run C.vars C.tables seed) C.tables x a
        ¬ q.singletonOnly → (((queryFrame C q).map call).getD false = true ↔ q.Solvable)) :
    match irreducibilityTest S call with
    | none => CrucialInstanceSpec.supportedIncidenceIrreducible S.meaning
    | some out => actionCorrect S (restart out) ∧
        actionCompatible S data.arityBound (restart out) := by
  cases h : irreducibilityTest S call with
  | none => exact irreducibilityTest_supported data S call hd hr ha hw hcy hc hq h
  | some out =>
    unfold irreducibilityTest at h
    obtain ⟨root, hroot, hmatch⟩ := List.exists_of_findSome?_eq_some h
    let C := testComponent S root
    let d := Fintype.card A
    let oracle (q : Query C.D) := ((queryFrame C q).map call).getD false
    let ps := orderedPins C d
    have hbase : CacheAccurate C oracle [] := by simp [CacheAccurate]
    have hcond := componentParentConditions data S root hroot hd hr ha hw hcy hc
    dsimp only at hmatch
    have hrewrite : firstFailed (testComponent S root) (Fintype.card A)
        (fun q => ((queryFrame (testComponent S root) q).map call).getD false)
        (orderedPins (testComponent S root) (Fintype.card A)) [] =
        firstFailed C d oracle ps [] := rfl
    rw [hrewrite] at hmatch
    cases hrec : firstFailed C d oracle ps [] with
    | none => simp [hrec] at hmatch
    | some result =>
      obtain ⟨rec, seen⟩ := result
      rw [hrec] at hmatch
      obtain rfl := (Option.some.inj hmatch).symm
      have hex := firstFailed_exact C d oracle ps [] hbase
      rw [hrec] at hex
      have hfound := hex.symm
      have hbad : (rec.repin rec.value).reply oracle = false := by
        simpa using List.find?_some hfound
      have hseen := firstFailed_cache C d oracle ps [] hbase hrec
      obtain ⟨p, hp, hpin⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some hfound)
      have hs := orderedPin_start C d p hp
      simp only [preparePin, Prod.fst] at hpin
      split at hpin
      · next hx =>
        obtain rfl := (Option.some.inj hpin).symm
        let y : reached (run C.vars C.tables p.1) := ⟨p.2.1, hx⟩
        let J := projection (reached (run C.vars C.tables p.1)) C.tables
        let record : FailedPin C.D d :=
          ⟨p.1, run C.vars C.tables p.1, C.tables.map (projectTable _), y, p.2.2⟩
        let allowed := completePin C record oracle seen
        have hm (a : C.D y.val) : a ∈ allowed ↔ a ∈ J.solutionUnarySpec y :=
          (completePin_exact C record oracle seen hseen a).trans
            (IrreducibilityQueries.pinReplyCorrect C.vars C.tables C.operations data.arityBound
              hcond p.1 hs y a oracle (hq root hroot p.1 hs y a))
        have hcomp := projected_compatible C (reached (run C.vars C.tables p.1))
          hcond.2.2.2.2.2.2.2.2.1
        have hproper : allowed ⊂ Finset.univ := by
          apply Finset.ssubset_univ_iff.mpr
          intro e
          have ha' : p.2.2 ∈ allowed := e.symm ▸ Finset.mem_univ _
          have ht := (completePin_exact C record oracle seen hseen p.2.2).mp ha'
          rw [hbad] at ht
          contradiction
        have hClosed : IsSubuniverse (domainAlgebras S.operations y.val.val) (allowed : Set (C.D y.val)) := by
          exact (Set.ext hm).symm ▸ unaryCompatible J _ hcomp y
        apply action_capAt ha hc hClosed hproper
        refine ⟨fun ⟨a, hs, _⟩ => ⟨a, hs⟩, fun ⟨a, hs⟩ => ?_⟩
        let b : ∀ i : C.Variable, C.D i := fun i => a i.val
        have hb := IrreducibilityQueries.projectSound S.tables
          (LearningSpec.reachedScope S.tables root) a hs
        have hj := IrreducibilityQueries.projectSound C.tables (reached (run C.vars C.tables p.1)) b hb
        exact ⟨a, hs, (hm _).mpr ⟨_, hj, rfl⟩⟩
      · contradiction

end ProjectionPins

section EncodedInputs

open ExplicitCSPTablesSpec (RelationData represents preserves occurrence)
open private occurrence_correct occurrence_scope_bound from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.ExplicitCSPTables

private theorem templateFrame_solvable {L : Signature.{s}} (B : Template.{s,u} L)
    [LinearOrder B.Carrier] {m : ℕ} {w : (Fin m → B.Carrier) → B.Carrier}
    (rel : RelationData B) (hr : represents B rel) (I : Instance L) :
    (templateFrame (w := w) B rel I).meaning.SolvableSpec ↔ Specs.satisfiable I B := by
  let T := templateFrame (w := w) B rel I
  have htable (a : ∀ x, T.D x) :
      a ∈ T.meaning.solutionsSpec ↔ Specs.satisfies I B (fun x => (a x).val) := by
    change a ∈ (explicitTableInstance T.tables).solutionsSpec ↔ _
    rw [explicitSolutions]
    constructor
    · intro h c hc
      let R := ExplicitCSPTablesSpec.cap (occurrence B rel c) (fun _ => Finset.univ)
      have h' := h R (List.mem_map_of_mem hc)
      rw [ExplicitCSPTables.cap_correct, occurrence_correct B rel hr] at h'
      exact h'
    · intro h R hR
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hR
      rw [ExplicitCSPTables.cap_correct, occurrence_correct B rel hr]
      exact h c hc
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨fun x => (a x).val, (htable a).mp ha⟩
  · rintro ⟨a, ha⟩
    let b : ∀ x, T.D x := fun x => ⟨a x, Finset.mem_univ _⟩
    exact ⟨b, (htable b).mpr ha⟩

private theorem templateFrame_arity {L : Signature.{s}} (B : Template.{s,u} L)
    [LinearOrder B.Carrier] {m : ℕ} {w : (Fin m → B.Carrier) → B.Carrier}
    (rel : RelationData B) (I : Instance L) :
    arityBounded (TimeModelSpec.maxArity L) (templateFrame (w := w) B rel I) := by
  intro T hT
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hT
  exact occurrence_scope_bound B rel c

private theorem templateFrame_compatible {L : Signature.{s}} (B : Template.{s,u} L)
    [LinearOrder B.Carrier] {m : ℕ} {w : (Fin m → B.Carrier) → B.Carrier}
    (rel : RelationData B) (hr : represents B rel) (hw : preserves B w) (I : Instance L) :
    let T := templateFrame (w := w) B rel I
    T.meaning.CompatibleSpec (domainAlgebras T.operations) := by
  intro T
  apply (explicitCompatible _ _).mpr
  intro Q hQ
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hQ
  rw [ExplicitCSPTables.cap_correct, occurrence_correct B rel hr]
  intro sym a ha
  let i (j : Fin (L.arity c.1)) : (WalksSpec.fixedTemplateTable B c).scope :=
    ⟨c.2 j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
  exact hw c.1 (fun k j => (a k (i j)).val) ha

private theorem encoded_of_frameCorrect (hframe : FiniteDecisionCorrectnessSpec.FrameCorrect.{u,0}) :
    FiniteDecisionCorrectnessSpec.EncodedCorrect.{u,s} := by
  intro L B _ rel e m w terminate data hr hs hp hk word
  unfold TimeModelSpec.cspLanguage
  cases hd : TimeModelSpec.decodeInstance e word with
  | none => simp
  | some I =>
    have h := hframe (fun {V D} _ _ _ _ {m} => @terminate V D _ _ _ _ m) data (templateFrame (w := w) B rel I) hs
      (fun T hT => (templateFrame_arity B rel I T hT).trans hk)
      (templateFrame_compatible B rel hr hp I)
    simp only [Option.some.injEq, exists_eq_left']
    exact h.trans (templateFrame_solvable B rel hr I)

private theorem wnuEncoded_of_encodedCorrect (hencoded : FiniteDecisionCorrectnessSpec.EncodedCorrect.{u,s}) :
    FiniteDecisionCorrectnessSpec.WNUEncodedCorrect.{u,s} := by
  intro L B n f hn hf hp
  classical
  obtain ⟨m, t, hnm, _, hw, hPres⟩ := ExplicitCSPTables.special_polymorphism B f hn hf hp
  obtain ⟨rel, hr⟩ := ExplicitCSPTables.relation_data_exists B
  let order := LinearOrder.lift' (Fintype.equivFin B.Carrier) (Fintype.equivFin B.Carrier).injective
  letI := order
  let w := t.eval (OperationIdentitiesSpec.algebra f)
  obtain ⟨data, hd⟩ := fixedDataExists (w := w) (TimeModelSpec.maxArity L) (hn.trans hnm)
  exact ⟨order, rel, m, t, hr, hw, hPres, data, hd,
    fun terminate e word => hencoded B rel e terminate data hr hw hPres hd.ge word⟩

end EncodedInputs

section AffineLoop

open LearningSpec (ExplicitTermination runRound resultCorrect RoundResult)
open private affinePoints_full_iff from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.AffineLiftingQueries

private theorem affine_ne_univ {P : PrimeSpace} {E : AffineSubset P}
    (h : 0 < codimension E) : affinePoints E ≠ Set.univ := by
  intro he
  have hd := (affinePoints_full_iff E).mp he
  have hz : codimension E = 0 := by
    unfold codimension
    apply Finset.sum_eq_zero
    intro p _
    rw [hd p, finrank_top]
    change P.dimension p - Module.finrank (P.Scalar p) (Fin (P.dimension p) → P.Scalar p) = 0
    rw [Module.finrank_fin_fun, Nat.sub_self]
  omega

private theorem has_lift {S : Frame.{u,v} w}
    (F : ParameterFamily (domainAlgebras S.operations))
    (h : quotientImage F.quotients S.meaning ⊆ Set.range (fun b => F.parametrization b))
    (hs : S.meaning.SolvableSpec) :
    (liftingSet F S.meaning).Nonempty := by
  obtain ⟨a, ha⟩ := hs
  obtain ⟨b, hb⟩ := h ⟨a, ha, rfl⟩
  exact ⟨b, a, ha, fun x => (congrFun hb x).symm⟩

private theorem refinement_contains {S : Frame.{u,v} w}
    (F : ParameterFamily (domainAlgebras S.operations))
    (C : Chart F.space.toPrimeSpace)
    (h : quotientImage F.quotients S.meaning ⊆ Set.range (fun b => F.parametrization b))
    {cut : Set F.space.Point} (he : Set.range C.point = cut)
    (hcut : liftingSet F S.meaning ⊆ cut) :
    let G : ParameterFamily (domainAlgebras S.operations) :=
      ⟨selectLinear F.space C.free, F.quotients, F.parametrization.comp (chartHom F.space C)⟩
    quotientImage G.quotients S.meaning ⊆ Set.range (fun b => G.parametrization b) := by
  intro G t ht
  obtain ⟨a, ha, rfl⟩ := ht
  obtain ⟨b, hb⟩ := h ⟨a, ha, rfl⟩
  have hb' : b ∈ liftingSet F S.meaning :=
    ⟨a, ha, fun x => (congrFun hb x).symm⟩
  obtain ⟨c, hc⟩ := he.symm ▸ hcut hb'
  refine ⟨c, ?_⟩
  change F.parametrization (C.point c) = _
  rw [hc]
  exact hb

private theorem affineLoop_correct_of_round
    (terminate : ExplicitTermination.{u,v}) (S : Frame.{u,v} w)
    (hDom : ∀ x, Nonempty (S.D x)) (call : Frame.{u,v} w → Bool)
    (Q : ∀ x, LinearQuotient (domainAlgebras S.operations x))
    (hround : ∀ F : ParameterFamily (domainAlgebras S.operations),
      F.quotients = Q →
      quotientImage F.quotients S.meaning ⊆ Set.range (fun b => F.parametrization b) →
      let order := occurrenceOrder (U := S.domains)
      let oracle : LearningSpec.ExplicitCapOracle S.D := fun ts C =>
        ((({S with tables := ts} : Frame.{u,v} w).cap C).map call).getD false
      let componentOracle : ∀ s : Finset S.Variable,
          LearningSpec.ExplicitCapOracle (fun x : s => S.D x.val) :=
        fun s ts C => (((S.retained (fun x : s => x.val) ts).cap C).map call).getD false
      resultCorrect F S.meaning (runRound S.operations order F oracle componentOracle
        (terminate S.operations order F oracle hDom) S.tables))
    (F : ParameterFamily (domainAlgebras S.operations))
    (hQ : F.quotients = Q)
    (hcontains : quotientImage F.quotients S.meaning ⊆ Set.range (fun b => F.parametrization b)) :
    affineLoop terminate S hDom call F = true ↔ S.meaning.SolvableSpec := by
  let rel := measure (familyDimension (B := domainAlgebras S.operations))
  induction F using rel.wf.induction with
  | h F ih =>
    have hr := hround F hQ hcontains
    let order := occurrenceOrder (U := S.domains)
    let oracle : LearningSpec.ExplicitCapOracle S.D := fun ts C =>
      ((({S with tables := ts} : Frame.{u,v} w).cap C).map call).getD false
    let componentOracle : ∀ s : Finset S.Variable, LearningSpec.ExplicitCapOracle (fun x : s => S.D x.val) :=
      fun s ts C => (((S.retained (fun x : s => x.val) ts).cap C).map call).getD false
    let out := runRound S.operations order F oracle componentOracle
      (terminate S.operations order F oracle hDom) S.tables
    change resultCorrect F S.meaning out at hr
    have hRefine (out : RoundResult F)
        (hkind : match out with | .linked _ | .nonlinked _ _ => True | _ => False)
        (hcut : liftingSet F S.meaning ⊆ refinementCut F out)
        (hproper : refinementCut F out ≠ Set.univ) :
        (match affineRefinement F out with
        | none => false
        | some G =>
          if familyDimension G < familyDimension F then affineLoop terminate S hDom call G
          else false) = true ↔ S.meaning.SolvableSpec := by
      have hsch := affineSchedule F out (by cases out <;> exact hkind) hproper
      cases hA : affineRefinement F out with
      | none =>
        rw [hA] at hsch
        exact ⟨Bool.noConfusion, fun hs => by
          obtain ⟨b, hb⟩ := has_lift F hcontains hs
          exact ((Set.notMem_empty b) (hsch ▸ hcut hb)).elim⟩
      | some G =>
        rw [hA] at hsch
        obtain ⟨C, rfl, he, hlt⟩ := hsch
        simp only [if_pos hlt]
        exact ih _ hlt hQ (refinement_contains F C hcontains he hcut)
    unfold affineLoop
    rw [WellFounded.fix_eq]
    have hout : runRound S.operations order F oracle componentOracle
        (terminate S.operations order F oracle hDom) S.tables = out := rfl
    rw [hout]
    cases eout : out <;> rw [eout] at hr <;> simp only [resultCorrect] at hr
    case accept => exact ⟨fun _ => hr, fun _ => rfl⟩
    case reject => exact ⟨Bool.noConfusion, fun h => (hr h).elim⟩
    case linked e =>
      obtain ⟨C, hC, hc⟩ := hr.2
      apply hRefine (.linked e) trivial hr.1
      change e.points ≠ Set.univ
      rw [← hC]
      exact affine_ne_univ (hc ▸ Nat.zero_lt_one)
    case nonlinked s rows =>
      apply hRefine (.nonlinked s rows) trivial hr.1
      rcases hr.2 with he | ⟨C, hC, hp⟩
      · change LearningSpec.nonlinkedCut (LearningSpec.restrictFamily F (fun x : s => x.val))
          (LearningSpec.componentProduct F s) (some rows) ≠ Set.univ
        rw [he]
        exact Set.empty_ne_univ
      · change LearningSpec.nonlinkedCut (LearningSpec.restrictFamily F (fun x : s => x.val))
          (LearningSpec.componentProduct F s) (some rows) ≠ Set.univ
        rw [← hC]
        exact affine_ne_univ hp

end AffineLoop

section NonlinearChoices

open ExplicitCSPTablesSpec (Choice validChoice)
open Strong.StepsSpec (isStep)
open private noProperRestrictions_of_surjective from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.PolynomialQuotientClasses

private def choiceCap : Choice A → Finset A
  | .ba C | .center C | .pc _ C => C

private def domainCap (U C : Finset A) : Finset ↥U :=
  Finset.univ.filter fun a => a.val ∈ C

private theorem lookupChoice_sound (data : FixedData w) (U : Finset A) (pc : Bool)
    {c : Choice A} (h : data.lookupChoice U pc = some c) :
    validChoice w U c ∧ (match c with | .pc _ _ => pc | _ => !pc) = true := by
  unfold FixedData.lookupChoice at h
  obtain ⟨⟨V, d⟩, he, hd⟩ := Option.map_eq_some_iff.mp h
  have ht := List.find?_some he
  dsimp only at ht hd
  rw [Bool.and_eq_true, beq_iff_eq] at ht
  obtain ⟨rfl, ht⟩ := ht
  subst c
  exact ⟨(data.nonlinearExact _ _).mp (List.mem_of_find?_eq_some he), by cases d <;> exact ht⟩

private theorem nonlinearPin_sound (data : FixedData w) (S : Frame.{u,v} w) (pc : Bool)
    {x : S.Variable} {C : Finset (S.D x)} (h : nonlinearPin data S pc = some ⟨x, C⟩) :
    ∃ c : Choice A, validChoice w (S.domains x) c ∧
      (match c with | .pc _ _ => pc | _ => !pc) = true ∧ C = domainCap (S.domains x) (choiceCap c) := by
  obtain ⟨y, _, hy⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨c, he, hd⟩ := Option.map_eq_some_iff.mp hy
  have hpair : (⟨y, domainCap (S.domains y) (choiceCap c)⟩ :
      Σ z : S.Variable, Finset (S.D z)) = ⟨x, C⟩ := hd
  cases hpair
  exact ⟨c, (lookupChoice_sound data _ pc he).1, by have ht := (lookupChoice_sound data _ pc he).2; cases c <;> exact ht, rfl⟩

private theorem nonlinearPin_none (data : FixedData w) (S : Frame.{u,v} w) (pc : Bool)
    (h : nonlinearPin data S pc = none) (x : S.Variable) (c : Choice A)
    (hc : (match c with | .pc _ _ => pc | _ => !pc) = true) :
    ¬ validChoice w (S.domains x) c := by
  intro hv
  have hx : x ∈ S.vars := (Finset.mem_sort _).mpr (Finset.mem_univ _)
  have hn := List.findSome?_eq_none_iff.mp h x hx
  have he : data.lookupChoice (S.domains x) pc = none := by
    cases h' : data.lookupChoice (S.domains x) pc <;> simp_all
  have hd : (S.domains x, c) ∈ data.nonlinear := (data.nonlinearExact _ _).mpr hv
  unfold FixedData.lookupChoice at he
  have hf : (data.nonlinear.find? fun e =>
    (e.1 == S.domains x) && (match e.2 with | .pc _ _ => pc | _ => !pc)) = none :=
    Option.map_eq_none_iff.mp he
  have hn := List.find?_eq_none.mp hf _ hd
  exact hn (by simp [hc])

private theorem choiceCap_exact {U C : Finset A} (h : C ⊆ U) :
    Frame.eraseSubtype (domainCap U C) = C := by
  ext a
  constructor
  · intro ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_filter.mp hb).2
  · intro ha
    exact Finset.mem_image.mpr ⟨⟨a, h ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩

private theorem choiceCap_proper {U C : Finset A} (h : C.Nonempty ∧ C ⊂ U) :
    (domainCap U C).Nonempty ∧ domainCap U C ⊂ Finset.univ := by
  refine ⟨?_, Finset.ssubset_univ_iff.mpr ?_⟩
  · obtain ⟨a, ha⟩ := h.1
    exact ⟨⟨a, h.2.subset ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  · intro he
    have ht := choiceCap_exact h.2.subset
    rw [he] at ht
    apply h.2.ne
    rw [← ht]
    ext a
    simp only [Frame.eraseSubtype, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨b, hb⟩ => hb ▸ b.property, fun ha => ⟨⟨a, ha⟩, rfl⟩⟩

private theorem representCap {U : Finset A} {G : Set ↥U} (hn : G.Nonempty) (hp : G ≠ Set.univ) :
    ∃ C : Finset A, (C.Nonempty ∧ C ⊂ U) ∧ (domainCap U C : Set ↥U) = G := by
  classical
  let C := G.toFinset.image Subtype.val
  have he (a : ↥U) : a.val ∈ C ↔ a ∈ G := by
    unfold C
    rw [Finset.mem_image]
    constructor
    · rintro ⟨b, hb, h⟩
      exact (Subtype.val_injective h) ▸ Set.mem_toFinset.mp hb
    · intro ha
      exact ⟨a, Set.mem_toFinset.mpr ha, rfl⟩
  refine ⟨C, ⟨?_, ?_⟩, Set.ext (fun a => ?_)⟩
  · obtain ⟨a, ha⟩ := hn
    exact ⟨a.val, (he a).mpr ha⟩
  · refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro a ha
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
      exact b.property
    · intro h
      exact hp (Set.eq_univ_of_forall fun a => (he a).mp (h.symm ▸ a.property))
  · exact (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ a))).trans (he a)

private theorem noAbsorptionOrCenter (data : FixedData w) (S : Frame.{u,v} w)
    (h : nonlinearPin data S false = none) (x : S.Variable) :
    CentersSpec.noProperBinaryAbsorber (domainAlgebras S.operations x) ∧
      CentersSpec.noProperCenter (domainAlgebras S.operations x) () := by
  constructor
  · intro G hG
    by_contra hn
    obtain ⟨C, hC, he⟩ := representCap hG.2.1 hn
    apply nonlinearPin_none data S false h x (.ba C) rfl
    refine ⟨S.closed x, hC, ?_⟩
    have e (a : S.D x) : a ∈ G ↔ a.val ∈ C := by simp [← he, domainCap]
    change CentersSpec.binaryAbsorber (domainAlgebras S.operations x) {a | a.val ∈ C}
    exact Eq.mp (congrArg (CentersSpec.binaryAbsorber (domainAlgebras S.operations x)) (Set.ext e)) hG
  · intro G hG hne
    by_contra hn
    obtain ⟨C, hC, he⟩ := representCap hne hn
    apply nonlinearPin_none data S false h x (.center C) rfl
    refine ⟨S.closed x, hC, ?_⟩
    have e (a : S.D x) : a ∈ G ↔ a.val ∈ C := by simp [← he, domainCap]
    change CentersSpec.center (domainAlgebras S.operations x) () {a | a.val ∈ C}
    exact Eq.mp (congrArg (CentersSpec.center (domainAlgebras S.operations x) ()) (Set.ext e)) hG

private theorem nonlinearFree_of_none (data : FixedData w) (S : Frame.{u,v} w)
    (hw : specialWNUFamily S.operations)
    (hba : nonlinearPin data S false = none) (hpc : nonlinearPin data S true = none) (x : S.Variable) :
    NonlinearFree (S.operations x) := by
  classical
  have hfree := noAbsorptionOrCenter data S hba x
  refine ⟨hfree.1, hfree.2, ?_⟩
  intro σ G hG
  change Strong.IsDividingStep () .PC σ G Set.univ at hG
  obtain ⟨hdiv, htype, hne, q, hq⟩ := hG
  have hnt : Nontrivial (Quotient σ.toSetoid) := by
    letI := hdiv.2.2.2.choose_spec.1
    exact (Subtype.val_injective (p := fun q => q ∈ Strong.quotientImage σ Set.univ)).nontrivial
  have hP := (Strong.dividingFullCoverQuotient (w := S.operations x) σ hdiv).1 htype
  have hQ := noProperRestrictions_of_surjective σ.quotientMap σ.quotientMap_surjective
    hdiv.1 hfree.1 hfree.2
  have hn : G ≠ Set.univ := by
    intro he
    have hpr := (Strong.IsDividingStep.properSubalgebra
      (show Strong.IsDividingStep () .PC σ G Set.univ from ⟨hdiv, htype, hne, q, hq⟩)).2
    exact hpr.ne he
  obtain ⟨C, hC, he⟩ := representCap hne hn
  let R : Finset (↥(S.domains x) × ↥(S.domains x)) :=
    Finset.univ.filter fun ab => σ ab.1 ab.2
  let forget : ↥(S.domains x) × ↥(S.domains x) → A × A := fun ab => (ab.1.val, ab.2.val)
  let graph := R.image forget
  apply nonlinearPin_none data S true hpc x (.pc graph C) rfl
  refine ⟨S.closed x, hC, σ, ⟨hnt, hP, hQ.1, hQ.2⟩, ?_, ?_, ?_⟩
  · intro a b
    constructor
    · intro h
      exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
    · intro h
      obtain ⟨⟨a', b'⟩, hb, eq⟩ := Finset.mem_image.mp h
      have ha' : a' = a := Subtype.val_injective (congrArg Prod.fst eq)
      have hb' : b' = b := Subtype.val_injective (congrArg Prod.snd eq)
      subst a'; subst b'
      exact (Finset.mem_filter.mp hb).2
  · intro a b h
    obtain ⟨⟨a', b'⟩, _, heq⟩ := Finset.mem_image.mp h
    have h₁ : a'.val = a := congrArg Prod.fst heq
    have h₂ : b'.val = b := congrArg Prod.snd heq
    exact ⟨h₁ ▸ a'.property, h₂ ▸ b'.property⟩
  · obtain ⟨a, rfl⟩ := σ.quotientMap_surjective q
    refine ⟨a, fun b => ?_⟩
    have hb : (b ∈ (domainCap (S.domains x) C : Set (S.D x))) ↔ b.val ∈ C := by
      simp [domainCap]
    rw [← hb, he, hq]
    simp only [Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_preimage, Set.mem_singleton_iff,
      σ.quotientMap_eq_iff]
    exact ⟨σ.toSetoid.symm', σ.toSetoid.symm'⟩

end NonlinearChoices

section StageCorrectness

open LearningSpec (ExplicitTermination runRound resultCorrect)
open ExplicitCSPTablesSpec (Choice validChoice)
open Strong.StepsSpec (isStep)

private theorem nonlinearRestriction_correct (data : FixedData w) (S : Frame.{u,v} w)
    (hd : ∀ x, Nonempty (S.D x)) (ha : arityBounded data.arityBound S)
    (hw : specialWNUFamily S.operations)
    (hc : S.meaning.CompatibleSpec (domainAlgebras S.operations))
    (hy : S.meaning.CycleConsistentSpec)
    (hi : CrucialInstanceSpec.supportedIncidenceIrreducible S.meaning)
    (x : S.Variable) (C : Finset (S.D x))
    (hs : isStep (M := domainAlgebras S.operations x) () .BA (C : Set (S.D x)) Set.univ ∨
      isStep (M := domainAlgebras S.operations x) () .C (C : Set (S.D x)) Set.univ ∨
      ∃ σ : Congruence (domainAlgebras S.operations x), isStep () (.PC σ) (C : Set (S.D x)) Set.univ) :
    actionCorrect S (restart (capAt S x C)) ∧
      actionCompatible S data.arityBound (restart (capAt S x C)) := by
  let I : AmbientTableInstance S.D := ⟨S.meaning, inferInstance, fun _ => inferInstance, hd⟩
  have hh := safetyOfNonlinearRestrictionsSupported I S.operations x (C : Set (S.D x)) hw hc hy hi hs
  have hp : Strong.IsProperSubalgebraOf (domainAlgebras S.operations x) (C : Set (S.D x)) Set.univ := by
    rcases hs with h | h | ⟨σ, h⟩
    · exact Strong.IsStep.properSubalgebra (T := .BA) h
    · exact Strong.IsStep.properSubalgebra (T := .C) h
    · exact Strong.IsStep.properSubalgebra (T := .PC σ) h
  apply action_capAt ha hc hp.1.1
    (Finset.ssubset_univ_iff.mpr (fun e => hp.2.ne (by simp [e]))) hh.symm

private theorem nonlinearChoice_step (data : FixedData w) (S : Frame.{u,v} w)
    (hd : ∀ x, Nonempty (S.D x)) (hw : specialWNUFamily S.operations)
    (pc : Bool) {x : S.Variable} {C : Finset (S.D x)}
    (h : nonlinearPin data S pc = some ⟨x, C⟩)
    (hpriority : pc = true → nonlinearPin data S false = none) :
    isStep (M := domainAlgebras S.operations x) () .BA (C : Set (S.D x)) Set.univ ∨
      isStep (M := domainAlgebras S.operations x) () .C (C : Set (S.D x)) Set.univ ∨
      ∃ σ : Congruence (domainAlgebras S.operations x), isStep () (.PC σ) (C : Set (S.D x)) Set.univ := by
  obtain ⟨c, hvalid, hpc, rfl⟩ := nonlinearPin_sound data S pc h
  obtain ⟨hU, hv⟩ := hvalid
  have ehU : hU = S.closed x := Subsingleton.elim .. 
  subst hU
  let M := domainAlgebras S.operations x
  have ham : Strong.IsStrongAmbient M () := ⟨fun _ => (hw.2 x).1.2.1, hw.2 x⟩
  let hTop : IsSubuniverse M (Set.univ : Set (S.D x)) := fun _ _ _ => Set.mem_univ _
  have honto : Function.Surjective hTop.inclusion :=
    fun a => ⟨⟨a, Set.mem_univ _⟩, rfl⟩
  have hproper {cap : Finset A} (hp : cap.Nonempty ∧ cap ⊂ S.domains x)
      (hcl : IsSubuniverse M (domainCap (S.domains x) cap : Set (S.D x))) :
      Strong.IsProperSubalgebraOf M (domainCap (S.domains x) cap : Set (S.D x)) Set.univ := by
    have hcap := choiceCap_proper hp
    exact ⟨⟨hcl, hcap.1⟩, Set.ssubset_univ_iff.mpr (fun he =>
      hcap.2.ne (Finset.coe_injective (he.trans Finset.coe_univ.symm)))⟩
  cases c with
  | ba cap =>
    change (_ ∧ CentersSpec.binaryAbsorber M {a | a.val ∈ cap}) at hv
    let G : Set (S.D x) := domainCap (S.domains x) cap
    have he : G = {a | a.val ∈ cap} := by ext a; simp [G, domainCap]
    have habs : IsBinaryAbsorber M G := he.symm ▸ hv.2
    obtain ⟨hc, hn, t, ht⟩ := habs
    obtain ⟨hcl, hne, hterm⟩ := binaryAbsorption_preimage_of_surjective hTop.inclusion honto hc hn ht
    exact Or.inl ⟨ham, hproper hv.1 hc, hTop, Set.subset_univ _, hcl, hne, t, hterm⟩
  | center cap =>
    change (_ ∧ CentersSpec.center M () {a | a.val ∈ cap}) at hv
    let G : Set (S.D x) := domainCap (S.domains x) cap
    have he : G = {a | a.val ∈ cap} := by ext a; simp [G, domainCap]
    have hcent : IsOneOperationCenter (S.operations x) G := he.symm ▸ hv.2
    exact Or.inr (Or.inl ⟨ham, hproper hv.1 hcent.isSubuniverse, hTop, Set.subset_univ _,
      isCenter_preimage hTop.inclusion (fun i a => Subtype.ext ((ham.1 i).2 a.val))
        (Strong.IsStrongAmbient.subuniverse ham hTop).2 hcent (Or.inr honto)⟩)
  | pc graph cap =>
    obtain ⟨_, σ, hσ, _, _, a, ha⟩ := hv
    have hno := noAbsorptionOrCenter data S (hpriority hpc) x
    letI := hd x
    have hstep := (domainChoiceCompatibility (S.operations x) (hw.2 x)).1
      σ hno.1 hno.2 hσ.1 hσ.2.1 (σ.quotientMap a)
    refine Or.inr (Or.inr ⟨σ, ?_⟩)
    have he : (domainCap (S.domains x) cap : Set (S.D x)) = σ.quotientMap ⁻¹' {σ.quotientMap a} := by
      ext b
      rw [Set.mem_preimage, Set.mem_singleton_iff, σ.quotientMap_eq_iff]
      exact (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ b))).trans
        ((ha b).trans ⟨σ.toSetoid.symm', σ.toSetoid.symm'⟩)
    exact he.symm ▸ hstep


private def affineRoundsExact (terminate : ExplicitTermination.{u,v}) (data : FixedData w)
    (S : Frame.{u,v} w) (call : Frame.{u,v} w → Bool) : Prop :=
  ∀ (hDom : ∀ x, Nonempty (S.D x)) (Q : ∀ x, LinearQuotient (domainAlgebras S.operations x)),
    getQuotients data S = some Q →
    ∀ F : ParameterFamily (domainAlgebras S.operations),
      F.quotients = Q →
      quotientImage F.quotients S.meaning ⊆ Set.range (fun b => F.parametrization b) →
      let order := occurrenceOrder (U := S.domains)
      let oracle : LearningSpec.ExplicitCapOracle S.D := fun ts C =>
        ((({S with tables := ts} : Frame.{u,v} w).cap C).map call).getD false
      let componentOracle : ∀ s : Finset S.Variable,
          LearningSpec.ExplicitCapOracle (fun x : s => S.D x.val) :=
        fun s ts C => (((S.retained (fun x : s => x.val) ts).cap C).map call).getD false
      resultCorrect F S.meaning (runRound S.operations order F oracle componentOracle
        (terminate S.operations order F oracle hDom) S.tables)

private theorem affineStage_correct_of_rounds (terminate : ExplicitTermination.{u,v})
    (data : FixedData w) (S : Frame.{u,v} w) (call : Frame.{u,v} w → Bool)
    (hd : ∀ x, Nonempty (S.D x)) (hw : specialWNUFamily S.operations)
    (hc : S.meaning.CompatibleSpec (domainAlgebras S.operations))
    (hf : ∀ x, NonlinearFree (S.operations x))
    (hround : affineRoundsExact terminate data S call) :
    affineStage terminate data S call = true ↔ S.meaning.SolvableSpec := by
  have hdom (x : S.Variable) : (S.domains x).Nonempty := by
    obtain ⟨a⟩ := hd x
    exact ⟨a.val, a.property⟩
  have hquot (x : S.Variable) :=
    data.quotientComplete (S.domains x) (S.closed x) (hdom x) (hw.2 x) (hf x)
  unfold affineStage
  rw [dite_eq_left hdom]
  cases hQ : getQuotients data S with
  | none => simp [getQuotients, hquot] at hQ
  | some Q =>
    let P := groupQuotients (fun x => (Q x).space) data.validArity
    let rows := initialRows Q P S.tables
    have hrows : systemPoints rows = P.coordinateIso '' quotientCandidates Q S.meaning :=
      Affine.LiftingQueries.initialRowsCorrect Q P S.tables hc
    have hsub := (Affine.LiftingQueries.quotientTables Q S.meaning hc).1
    have hel := (Affine.LiftingQueries.eliminationCorrect P.space.toPrimeSpace rows).2
    let hDom : ∀ x, Nonempty (S.D x) := fun x => ⟨⟨(hdom x).choose, (hdom x).choose_spec⟩⟩
    change (match eliminate P.space.toPrimeSpace rows with
      | none => false
      | some C => affineLoop terminate S hDom call (chartFamily Q P C)) = true ↔ _
    cases h : eliminate P.space.toPrimeSpace rows with
    | none =>
      rw [h] at hel
      refine ⟨Bool.noConfusion, fun ⟨a, ha⟩ => ?_⟩
      let t := fun x => BasicSpec.quotientMap (Q x) (a x)
      have ht : P.coordinateIso t ∈ systemPoints rows :=
        hrows.symm ▸ ⟨t, hsub ⟨a, ha, rfl⟩, rfl⟩
      exact ((Set.notMem_empty _) (hel ▸ ht)).elim
    | some C =>
      rw [h] at hel
      let F := chartFamily Q P C
      have hcontains : quotientImage F.quotients S.meaning ⊆ Set.range (fun b => F.parametrization b) := by
        intro b hb
        have hin : P.coordinateIso b ∈ systemPoints rows := hrows.symm ▸ ⟨b, hsub hb, rfl⟩
        obtain ⟨t, ht⟩ := hel.1.symm ▸ hin
        refine ⟨t, ?_⟩
        change P.coordinateIso.symm (C.point t) = b
        rw [ht]
        exact P.coordinateIso.toEquiv.symm_apply_apply b
      exact affineLoop_correct_of_round terminate S hDom call Q (hround hDom Q hQ) F rfl hcontains

private def rankReplies (data : FixedData w) (entry : Frame.{u,v} w)
    (recur : (T : Frame.{u,v} w) → Edge data T entry → Bool) : Prop :=
  ∀ T h, (∃ P : Frame.{u,v} w, P.normalize = some T) → arityBounded data.arityBound T →
    T.meaning.CompatibleSpec (domainAlgebras T.operations) →
    (recur T h = true ↔ T.meaning.SolvableSpec)

/-- Conditions in force at the actual call to affine learning. -/
private def affineRepliesExact.{a,b} : Prop :=
  ∀ {A : Type a} [Fintype A] [LinearOrder A] {m : ℕ} {w : (Fin m → A) → A}
    (data : FixedData w) (entry S pre : Frame.{a,b} w)
    (recur : (T : Frame.{a,b} w) → Edge data T entry → Bool),
    rankReplies data entry recur →
    RankLE (S.rank data.arityBound) (entry.rank data.arityBound) →
    pre.normalize = some S → S.baseCase = none →
    arityBounded data.arityBound S →
    specialWNUFamily S.operations →
    S.meaning.CompatibleSpec (domainAlgebras S.operations) →
    S.meaning.CycleConsistentSpec →
    CrucialInstanceSpec.supportedIncidenceIrreducible S.meaning →
    (allWeakened S).meaning.SubdirectSolutionsSpec →
    (∀ x, NonlinearFree (S.operations x)) →
    affineRoundsExact Affine.explicitWeakeningTerminates data S (callBelow data entry recur)

private theorem stage_correct (hAffine : affineRepliesExact.{u,v})
    (data : FixedData w) {entry S pre : Frame.{u,v} w} (hn : pre.normalize = some S)
    (recur : (T : Frame.{u,v} w) → Edge data T entry → Bool)
    (hIH : rankReplies data entry recur)
    (hq : RankLE (S.rank data.arityBound) (entry.rank data.arityBound))
    (ha : arityBounded data.arityBound S) (hs : OperationIdentitiesSpec.specialWNU w)
    (hc : S.meaning.CompatibleSpec (domainAlgebras S.operations)) :
    let act := stage Affine.explicitWeakeningTerminates data S (callBelow data entry recur)
    actionCorrect S act ∧ actionCompatible S data.arityBound act := by
  dsimp only
  have hw := inheritedSpecialWNU S hs
  have hid (x : S.Variable) (a : S.D x) := (hw.2 x).1.2.1.2 a
  cases hb : S.baseCase with
  | some b =>
    simp only [stage, hb]
    exact ⟨baseCase_correct hn hb, trivial⟩
  | none =>
    have hpair := PairPropagation.test_correct S.operations S.tables hid hc
    simp only [stage, hb]
    cases hp : PairPropagation.Recipe.test S.tables with
    | reject =>
      simp only [hp] at hpair ⊢
      exact ⟨⟨Bool.noConfusion, fun h => (hpair h).elim⟩, trivial⟩
    | restrict allowed =>
      simp only [hp] at hpair ⊢
      obtain ⟨_, _, hclosed, hPres, _⟩ := hpair
      let C (x : S.Variable) := Finset.univ.filter fun a : S.D x => (⟨x,a⟩ : PairPropagation.Value S.D) ∈ allowed
      have e (x : S.Variable) : (C x : Set (S.D x)) = PairPropagation.caps allowed x := by
        ext a
        simp [C, PairPropagation.caps]
      apply action_cap (C := C) ha hc (fun x => (e x).symm ▸ hclosed x)
      exact ⟨fun ⟨a, ha, _⟩ => ⟨a, ha⟩, fun ⟨a, ha⟩ =>
        ⟨a, ha, fun x => (Set.ext_iff.mp (e x) (a x)).mpr (hPres a ha x)⟩⟩
    | certify =>
      rw [hp] at hpair
      have hcycle : S.meaning.CycleConsistentSpec := hpair
      simp only [hp]
      have hform : (∀ x, Nonempty (S.D x)) ∧ ∀ T ∈ S.tables, T.rows.Nonempty := by
        obtain ⟨ts, hts, rfl⟩ := normalize_case hn
        exact ⟨(ExplicitCSPTables.normalize_input_form _ _ hts).2.1,
          fun T hT => ((ExplicitCSPTables.normalize_input_form _ _ hts).2.2 T hT).1⟩
      obtain ⟨hd, hr⟩ := hform
      let call := callBelow data entry recur
      have hirr := irreducibilityTest_correct data call hd hr ha hw hcycle hc
        (fun root hroot seed hseed x a _ => projection_oracle_correct data recur hIH hq root
          (componentParentConditions data S root hroot hd hr ha hw hcycle hc) seed hseed x a)
      cases hi : irreducibilityTest S call with
      | some out =>
        rw [hi] at hirr
        simpa only [call, hi] using hirr
      | none =>
        rw [hi] at hirr
        simp only [show irreducibilityTest S (callBelow data entry recur) = none from hi]
        have hsub : subdirectTables S := by
          intro T hT
          have hm : T.toTable ∈ S.meaning.constraints := List.mem_map_of_mem hT
          obtain ⟨j, he⟩ := List.mem_iff_get.mp hm
          exact he ▸ hcycle.1 j
        have hsd := subdirectTest_correct call ha hc (weakened_pin_correct data recur hIH hq ha hsub hid)
        cases ht : subdirectTest S call with
        | some out =>
          rw [ht] at hsd
          simpa only [show subdirectTest S (callBelow data entry recur) = some out from ht] using hsd
        | none =>
          rw [ht] at hsd
          simp only [show subdirectTest S (callBelow data entry recur) = none from ht]
          cases hn₁ : nonlinearPin data S false with
          | some p =>
            obtain ⟨x, C⟩ := p
            simp only [hn₁, Option.orElse_some]
            exact nonlinearRestriction_correct data S hd ha hw hc hcycle hirr x C
              (nonlinearChoice_step data S hd hw false hn₁ (by simp))
          | none =>
            cases hn₂ : nonlinearPin data S true with
            | some p =>
              obtain ⟨x, C⟩ := p
              simp only [hn₁, Option.orElse_none, hn₂]
              exact nonlinearRestriction_correct data S hd ha hw hc hcycle hirr x C
                (nonlinearChoice_step data S hd hw true hn₂ (fun _ => hn₁))
            | none =>
              simp only [hn₁, Option.orElse_none, hn₂]
              have hf := nonlinearFree_of_none data S hw hn₁ hn₂
              exact ⟨affineStage_correct_of_rounds Affine.explicitWeakeningTerminates data S call
                hd hw hc hf (hAffine data entry S pre recur hIH hq hn hb ha hw hc hcycle hirr hsd hf), trivial⟩

private theorem rankLE_trans {r s t : ℕ × ℕ} (hrs : RankLE r s) (hst : RankLE s t) : RankLE r t := by
  unfold RankLE at *
  rcases hrs with h | ⟨h, h'⟩ <;> rcases hst with e | ⟨e, e'⟩
  · exact Or.inl (h.trans e)
  · exact Or.inl (h.trans_le e.le)
  · exact Or.inl (h.le.trans_lt e)
  · exact Or.inr ⟨h.trans e, h'.trans e'⟩

private theorem invocation_correct (hAffine : affineRepliesExact.{u,v})
    (data : FixedData w) {entry input : Frame.{u,v} w} (hn : input.normalize = some entry)
    (hs : OperationIdentitiesSpec.specialWNU w)
    (recur : (T : Frame.{u,v} w) → Edge data T entry → Bool)
    (hIH : rankReplies data entry recur)
    (ha : arityBounded data.arityBound entry)
    (hc : entry.meaning.CompatibleSpec (domainAlgebras entry.operations)) :
    invocation Affine.explicitWeakeningTerminates data entry recur = true ↔ entry.meaning.SolvableSpec := by
  let call := callBelow data entry recur
  let run := (measure Frame.totalSize).wf.fix (fun current again =>
    match stage Affine.explicitWeakeningTerminates data current call with
    | .answer b => b
    | .restart raw =>
      match raw.normalize with
      | none => false
      | some next =>
        if h : next.totalSize < current.totalSize then
          if RankLE (next.rank data.arityBound) (current.rank data.arityBound) then
            again next h
          else false
        else false)
  change run entry = true ↔ _
  have hRun (current : Frame.{u,v} w) :
      ∀ (pre : Frame.{u,v} w), pre.normalize = some current →
      RankLE (current.rank data.arityBound) (entry.rank data.arityBound) →
      arityBounded data.arityBound current →
      current.meaning.CompatibleSpec (domainAlgebras current.operations) →
      (run current = true ↔ current.meaning.SolvableSpec) := by
    induction current using (measure Frame.totalSize).wf.induction with
    | h current ih =>
      intro pre hn hq har hco
      have h := stage_correct hAffine data hn recur hIH hq har hs hco
      dsimp only at h
      change actionCorrect current (stage _ data current call) ∧
        actionCompatible current data.arityBound (stage _ data current call) at h
      unfold run
      rw [WellFounded.fix_eq]
      cases he : stage Affine.explicitWeakeningTerminates data current call with
      | answer b =>
        rw [he] at h
        exact h.1
      | restart raw =>
        rw [he] at h
        dsimp only
        cases hN : raw.normalize with
        | none =>
          exact ⟨Bool.noConfusion, fun hSol => (normalize_none hN (h.1.mpr hSol)).elim⟩
        | some next =>
          have hsched := stageRestartSchedule data current call
            (fun x a => ((inheritedSpecialWNU current hs).2 x).1.2.1.2 a) hco har he hN
          obtain ⟨hb, hmax, hrank, hlt⟩ := hsched
          have hrl : RankLE (next.rank data.arityBound) (current.rank data.arityBound) :=
            if hh : next.maximumSize = current.maximumSize then Or.inr ⟨hh, hrank⟩
            else Or.inl (lt_of_le_of_ne hmax hh)
          simp only [dite_eq_left hlt, ite_eq_left hrl]
          have hnext := ih next hlt raw hN (rankLE_trans hrl hq) hb (normalize_compatible h.2.2 hN)
          exact hnext.trans ((normalize_solvable hN).trans h.1)
  exact hRun entry input hn (Or.inr ⟨rfl, le_rfl⟩) ha hc

private theorem frameCorrect_of_affineReplies (hAffine : affineRepliesExact.{u,v}) :
    FiniteDecisionCorrectnessSpec.FrameCorrect.{u,v} := by
  intro A _ _ m w terminate data input hs ha hc
  change decideWith Affine.explicitWeakeningTerminates data input = true ↔ _
  unfold decideWith
  cases hn : input.normalize with
  | none =>
    exact ⟨Bool.noConfusion, fun h => (normalize_none hn h).elim⟩
  | some entry =>
    apply Iff.trans _ (normalize_solvable hn)
    have aux (S : Frame.{u,v} w) :
        ∀ (pre : Frame.{u,v} w), pre.normalize = some S → arityBounded data.arityBound S →
          S.meaning.CompatibleSpec (domainAlgebras S.operations) →
          ((edge_wf data).fix (invocation Affine.explicitWeakeningTerminates data) S = true ↔
            S.meaning.SolvableSpec) := by
      induction S using (edge_wf data).induction with
      | h S ih =>
        intro pre hN hA hC
        rw [WellFounded.fix_eq]
        apply invocation_correct hAffine data hN hs _ _ hA hC
        intro T hT ⟨P, hP⟩ hAr hCo
        exact ih T hT P hP hAr hCo
    exact aux entry input hn (normalize_arity ha hn) (normalize_compatible hc hn)

end StageCorrectness

section AffineQueries

open private maximumSize_eq_maxDomain from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.FiniteCSPDecisionProcedure
open LearningSpec
open private explicit_replacement_compatible runWeakening_invariants
  explicitComponent_correct component_copies uses_iff component_scope_connected
  component_ambient_certificates allWeakened_iff runWeakening_eq linkedTest_iff from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.LearnEquationsFromDeficiency
open private toTable_injective from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.ExplicitCSPTables

private theorem allWeakened_semantics (S : Frame.{u,v} w) (a : ∀ x, S.D x) :
    a ∈ (allWeakened S).meaning.solutionsSpec ↔
      a ∈ (LinkedDeficiencyFieldEnlargementSpec.allWeakened S.meaning S.operations).solutionsSpec := by
  rw [allWeakened_iff]
  change a ∈ (explicitTableInstance (allWeakened S).tables).solutionsSpec ↔ _
  rw [explicitSolutions]
  refine (explicitCSP_all S a).trans ?_
  constructor
  · intro h j
    obtain ⟨T, hT, he⟩ := List.mem_map.mp (List.get_mem (l := S.meaning.constraints) j)
    change T.toTable = S.meaning.table j at he
    rw [← he]
    exact h T hT
  · intro h T hT
    have hmem : T.toTable ∈ S.meaning.constraints := List.mem_map_of_mem hT
    obtain ⟨j, he⟩ := List.mem_iff_get.mp hmem
    change S.meaning.table j = T.toTable at he
    have hEq := congrArg (fun Q : Table S.D => (fun i : Q.scope => a i.val) ∈
      Q.weakeningRowsSpec (domainAlgebras S.operations)) he
    exact Eq.mp hEq (h j)
where
  explicitCSP_all (S : Frame.{u,v} w) (a : ∀ x, S.D x) :
      (∀ Q ∈ (allWeakened S).tables, Q.toTable.holdsSpec a) ↔
        ∀ T ∈ S.tables, (fun i : T.scope => a i.val) ∈
          T.toTable.weakeningRowsSpec (domainAlgebras S.operations) :=
    (forall_congr' fun Q => imp_congr_left ((occurrenceOrder (U := S.domains)).complete _ Q)).trans
      (ExplicitCSPTables.replace_all_correct S.operations S.tables a)

private theorem fibres_closed {V : Type v} {D : V → Type u} [∀ x, Fintype (D x)]
    (f : DomainOperations D m) (F : ParameterFamily (domainAlgebras f)) (b : F.space.Point)
    (x : V) : IsSubuniverse (domainAlgebras f x) (fibers F b x : Set (D x)) := by
  intro sym a ha
  let q := BasicSpec.quotientMap (F.quotients x)
  have hm (z : D x) : z ∈ fibers F b x ↔ q z = F.parametrization b x :=
    Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  apply (hm _).mpr
  have he : (fun i : Fin m => q (a i)) = fun _ => F.parametrization b x :=
    funext fun i => (hm _).mp (ha i)
  exact (q.map_op sym a).trans ((congrArg ((F.quotients x).space.algebraSpec.op sym) he).trans
    ((F.quotients x).space.isSpecialWNU.1.2.1.2 _))

private theorem scalarCaps_closed {V : Type v} {D : V → Type u}
    [Fintype V] [DecidableEq V] [∀ x, Fintype (D x)]
    (f : DomainOperations D m) (Q : ∀ x, LinearQuotient (domainAlgebras f x))
    (P : ProductPresentation fun x => (Q x).space) (s : Finset P.space.Coordinate)
    (b : (projectionSpace P.space.toPrimeSpace s).Point) (x : V) :
    IsSubuniverse (domainAlgebras f x) (scalarCaps Q P s b x : Set (D x)) := by
  intro sym a ha
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  intro p j
  let c : P.space.Coordinate := ⟨p, (blockCoordinates P.space.toPrimeSpace s p).orderEmbOfFin rfl j⟩
  change (if h : (P.coordinates c).1 = x then _ else True)
  by_cases e : (P.coordinates c).1 = x
  · subst x
    rw [dite_eq_left rfl]
    let q := BasicSpec.quotientMap (Q (P.coordinates c).1)
    let k := (P.coordinates c).2
    have ha' (i : Fin m) :
        ZMod.ringEquivCongr (P.prime_eq c) (q (a i) k.1 k.2) = b p j := by
      have h := (Finset.mem_filter.mp (ha i)).2 p j
      change (if e : (P.coordinates c).1 = (P.coordinates c).1 then _ else True) at h
      rw [dite_eq_left (show (P.coordinates c).1 = (P.coordinates c).1 from rfl)] at h
      exact h
    have hs := congrFun (congrFun (q.map_op sym a) k.1) k.2
    change q ((domainAlgebras f _).op sym a) k.1 k.2 =
      ∑ i, q (a i) k.1 k.2 at hs
    have heq : (fun i => q (a i) k.1 k.2) =
      fun _ => (ZMod.ringEquivCongr (P.prime_eq c)).symm (b p j) :=
      funext fun i => by
        simpa only [RingEquiv.symm_apply_apply] using
          congrArg (ZMod.ringEquivCongr (P.prime_eq c)).symm (ha' i)
    rw [hs, heq]
    let z := (ZMod.ringEquivCongr (P.prime_eq c)).symm (b p j)
    let y : (Q (P.coordinates c).1).space.Point := Pi.single k.1 (Pi.single k.2 z)
    have hz : y k.1 k.2 = z := by simp [y]
    have hid := congrFun (congrFun ((Q (P.coordinates c).1).space.isSpecialWNU.1.2.1.2 y) k.1) k.2
    change (∑ _ : Fin m, y k.1 k.2) = y k.1 k.2 at hid
    simp only [hz] at hid
    exact (congrArg (ZMod.ringEquivCongr (P.prime_eq c)) hid).trans (RingEquiv.apply_symm_apply _ _)
  · rw [dite_eq_right e]
    trivial

private theorem blocks_closed {V : Type v} {D : V → Type u}
    [Fintype V] [DecidableEq V] [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)]
    (f : DomainOperations D m) (ts : List (ExplicitTable D)) (root : Σ x, D x)
    (hcy : (explicitTableInstance ts).CycleConsistentSpec)
    (hsc : (explicitTableInstance ts).ScopeConnectedSpec)
    (hco : (explicitTableInstance ts).CompatibleSpec (domainAlgebras f))
    (hid : ∀ x a, f x (fun _ => a) = a) (x : V) :
    IsSubuniverse (domainAlgebras f x)
      {a | (⟨x, a⟩ : Σ y, D y) ∈ LinkedComponentsSpec.componentBlocks ts root} := by
  let I := explicitTableInstance ts
  let C := I.valueGraph.connectedComponentMk root
  obtain ⟨θ, _, h⟩ := LinkedComponents.componentClasses I (domainAlgebras f) hcy hco hsc x
  obtain ⟨a, ha⟩ := h C
  have e : {b : D x | (⟨x, b⟩ : Σ y, D y) ∈ LinkedComponentsSpec.componentBlocks ts root} =
      θ.quotientMap ⁻¹' {θ.quotientMap a} := by
    ext b
    rw [Set.mem_preimage, Set.mem_singleton_iff, θ.quotientMap_eq_iff]
    exact (LinkedComponents.componentBlocksCorrect ts root ⟨x, b⟩).trans
      ((Set.ext_iff.mp ha b).trans ⟨θ.toSetoid.symm', θ.toSetoid.symm'⟩)
  rw [e]
  apply θ.quotientMap.isSubuniverse_preimage
  intro sym a' hb
  have hq : a' = fun _ => θ.quotientMap a := funext fun i => hb i
  subst a'
  rw [← θ.quotientMap.map_op]
  have hi : (domainAlgebras f x).op sym (fun _ => a) = a := hid x a
  rw [hi]
  rfl

private theorem replacement_bounded (S : Frame.{u,v} w) (k : ℕ)
    (ts : List (ExplicitTable S.D)) (ht : ∀ Q ∈ ts, Q.scope.card ≤ k)
    (j : Fin ts.length) :
    ∀ Q ∈ replaceExplicit S.operations (occurrenceOrder (U := S.domains)) ts j, Q.scope.card ≤ k := by
  intro Q hQ
  have hm := (occurrenceOrder (U := S.domains)).complete _ _ |>.mp hQ
  rw [ExplicitCSPTablesSpec.replaceOne, Finset.mem_union] at hm
  rcases hm with h | h
  · exact ht _ (List.mem_of_mem_eraseIdx (List.mem_toFinset.mp h))
  · obtain ⟨_, _, hscope, _, _⟩ := (ExplicitCSPTables.weakening_cylinder S.operations _ Q).mp h
    exact (Finset.card_le_card hscope).trans (ht _ (List.get_mem ts j))

private theorem runWeakening_agrees (S : Frame.{u,v} w) (k : ℕ)
    (F : ParameterFamily (domainAlgebras S.operations))
    (hdom : ∀ x, Nonempty (S.D x))
    (p q : ExplicitCapOracle S.D)
    (heq : ∀ (ts : List (ExplicitTable S.D)), (∀ Q ∈ ts, Q.scope.card ≤ k) →
      (explicitTableInstance ts).CompatibleSpec (domainAlgebras S.operations) →
      ∀ b, liftQuery F (p ts) b = liftQuery F (q ts) b) :
    let order := occurrenceOrder (U := S.domains)
    ∀ (tp : WellFounded (explicitWeakening order F p))
      (tq : WellFounded (explicitWeakening order F q)) ts,
      (∀ Q ∈ ts, Q.scope.card ≤ k) →
      (explicitTableInstance ts).CompatibleSpec (domainAlgebras S.operations) →
      runWeakening order F p tp ts = runWeakening order F q tq ts := by
  intro order tp tq ts
  induction ts using tp.induction with
  | h ts ih =>
    intro hb hc
    have hr (idx : Fin ts.length) :
        (MembershipQuerySpec.seeds F.space.toPrimeSpace).all
          (liftQuery F (p (replaceExplicit S.operations order ts idx))) =
        (MembershipQuerySpec.seeds F.space.toPrimeSpace).all
          (liftQuery F (q (replaceExplicit S.operations order ts idx))) := by
      congr 1
      funext b
      exact heq _ (replacement_bounded S k ts hb idx)
        (explicit_replacement_compatible S.operations order ts idx hc) b
    have hn : nextExplicit S.operations order F p ts = nextExplicit S.operations order F q ts := by
      unfold nextExplicit
      simp only [hr]
    rw [runWeakening_eq S.operations order F p tp, runWeakening_eq S.operations order F q tq, ← hn]
    cases hs : nextExplicit S.operations order F p ts with
    | none => rfl
    | some T =>
      have hd : explicitWeakening order F p T ts := hs
      unfold nextExplicit at hs
      obtain ⟨idx, _, hT⟩ := Option.map_eq_some_iff.mp hs
      subst T
      exact ih _ hd (replacement_bounded S k ts hb idx)
        (explicit_replacement_compatible S.operations order ts idx hc)

private noncomputable def semanticCaps {V : Type v} {D : V → Type u} : ExplicitCapOracle D :=
  fun ts U => @decide _ (Classical.propDecidable
    ((explicitTableInstance ts).capSpec (fun x => (U x : Set (D x)))).SolvableSpec)

private theorem semanticCaps_correct {V : Type v} {D : V → Type u}
    (ts : List (ExplicitTable D)) (U : ∀ x, Finset (D x)) :
    semanticCaps ts U = true ↔
      ((explicitTableInstance ts).capSpec (fun x => (U x : Set (D x)) )).SolvableSpec := by
  classical
  simp [semanticCaps]

private theorem chartQuotients_exact (data : FixedData w) (S : Frame.{u,v} w)
    {Q : ∀ x, LinearQuotient (domainAlgebras S.operations x)} (hq : getQuotients data S = some Q) (x : S.Variable) :
    (Q x).congruence = LeastLinearQuotientSpec.leastLinearCongruence (S.operations x) ∧
      (Nontrivial (S.D x) → Nontrivial (Q x).space.Point) := by
  unfold getQuotients at hq
  split at hq
  · next hh =>
    cases hq
    let l := lookupQuotient data.quotient (S.domains x)
    let q := l.get (hh x)
    have hvalid := data.quotientValid (S.domains x) (S.closed x) q
      (Option.some_get (hh x)).symm
    have h := Affine.LiftingQueries.storedQuotientCorrect (S.operations x) q hvalid
    exact ⟨h.1, h.2.2.mp⟩
  · contradiction

private theorem capQuery_exact (data : FixedData w) {entry S R : Frame.{u,v} w}
    (recur : (T : Frame.{u,v} w) → Edge data T entry → Bool)
    (hIH : rankReplies data entry recur)
    (hq : RankLE (S.rank data.arityBound) (entry.rank data.arityBound))
    (ha : arityBounded data.arityBound R) (hc : R.meaning.CompatibleSpec (domainAlgebras R.operations))
    (C : ∀ x, Finset (R.D x))
    (hC : ∀ x, IsSubuniverse (domainAlgebras R.operations x) (C x : Set (R.D x)))
    (hrank : ∀ raw T, R.cap C = some raw → raw.normalize = some T → T.maximumSize < S.maximumSize) :
    ((R.cap C).map (callBelow data entry recur)).getD false = semanticCaps R.tables C := by
  obtain ⟨raw, hr⟩ := cap_of_compatible R C hC
  rw [hr]
  apply Bool.eq_iff_iff.mpr
  change callBelow data entry recur raw = true ↔ semanticCaps _ _ = true
  rw [semanticCaps_correct]
  refine (callBelow_correct data recur hIH hq (cap_arity ha hr) (cap_compatible hc hr)
    (fun T hn _ => Or.inl (hrank raw T hr hn))).trans ?_
  exact (cap_solvable hr).trans (TableInstance.cap_solvable_iff _ _).symm

private theorem componentRows_bounded (S : Frame.{u,v} w) {k : ℕ}
    (js : List (ExplicitTable S.D)) (hj : ∀ T ∈ js, T.scope.card ≤ k) (root : S.Variable) :
    ∀ T ∈ componentRows js root, T.scope.card ≤ k := by
  intro T ht
  unfold componentRows relabelExplicit at ht
  obtain ⟨Q, hQ, rfl⟩ := List.mem_pmap.mp ht
  change (Q.scope.subtype (· ∈ usedComponent js root)).card ≤ k
  rw [Finset.card_subtype]
  exact (Finset.card_filter_le _ _).trans (hj Q (List.mem_filter.mp hQ).1)

set_option maxHeartbeats 950000 in
/-- Every scalar query made during reconstruction splits into compatible
caps on the value components of the retained scope component. -/
private theorem nonlinkedRecovery_agrees (data : FixedData w) {entry S : Frame.{u,v} w}
    (recur : (T : Frame.{u,v} w) → Edge data T entry → Bool)
    (hIH : rankReplies data entry recur)
    (hq : RankLE (S.rank data.arityBound) (entry.rank data.arityBound))
    (F : ParameterFamily (domainAlgebras S.operations)) (s : Finset S.Variable)
    (cs : List (ExplicitTable (fun x : s => S.D x.val)))
    (ha : ∀ T ∈ cs, T.scope.card ≤ data.arityBound)
    (hc : (explicitTableInstance cs).CompatibleSpec (fun x : s => domainAlgebras S.operations x.val))
    (hy : (explicitTableInstance cs).CycleConsistentSpec)
    (hscope : (explicitTableInstance cs).ScopeConnectedSpec)
    (hnlink : ¬ (explicitTableInstance cs).LinkedSpec)
    (hid : ∀ x (a : S.D x), S.operations x (fun _ => a) = a) :
    let R := S.retained (fun x : s => x.val) cs
    recoverNonlinked F s cs (fun C => ((R.cap C).map (callBelow data entry recur)).getD false) =
      recoverNonlinked F s cs (semanticCaps cs) := by
  intro R
  let g : DomainOperations (fun x : s => S.D x.val) m := fun x => S.operations x.val
  let Q (x : s) := F.quotients x.val
  let P := componentProduct F s
  let p : (∀ x : s, Finset (S.D x.val)) → Bool :=
    fun C => ((R.cap C).map (callBelow data entry recur)).getD false
  have queryExact (C : ∀ x : s, Finset (S.D x.val))
      (hclosed : ∀ x : s, IsSubuniverse (domainAlgebras g x) (C x : Set (S.D x.val)))
      (hRank : ∀ raw T : Frame.{u,v} w, R.cap C = some raw → raw.normalize = some T →
        T.maximumSize < S.maximumSize) :
      p C = semanticCaps cs C :=
    capQuery_exact data recur hIH hq (S := S) (R := R) ha hc C hclosed hRank
  have hh (coords : Finset P.space.Coordinate) (b : (projectionSpace P.space.toPrimeSpace coords).Point) :
      componentQuery cs p (scalarCaps Q P coords b) =
        componentQuery cs (semanticCaps cs) (scalarCaps Q P coords b) := by
    let U := scalarCaps Q P coords b
    have hCap (root : Σ x : s, S.D x.val) :
        p (componentCaps cs U root) = semanticCaps cs (componentCaps cs U root) := by
      refine queryExact (componentCaps cs U root) ?_ ?_
      · intro x sym a h
        exact Finset.mem_filter.mpr
          ⟨scalarCaps_closed g Q P coords b x sym a
              (fun j => (Finset.mem_filter.mp (h j)).1),
            blocks_closed g cs root hy hscope hc (fun x => hid x.val) x sym a
              (fun j => (Finset.mem_filter.mp (h j)).2)⟩
      · intro raw T hcap hnorm
        have hb := Affine.LiftingQueries.componentCapsSmaller cs hy hscope hnlink U root
        have hs := maximumSize_keep_le S (fun x : s => x.val) cs
        rw [maximumSize_cap hcap hnorm]
        exact hb.trans_le ((maximumSize_eq_maxDomain R).symm.le.trans hs)
    change componentQuery cs p U = componentQuery cs (semanticCaps cs) U
    apply Bool.eq_iff_iff.mpr
    simp only [componentQuery, decide_eq_true_eq]
    apply exists_congr
    intro root
    have he : queryCaps p (componentCaps cs U root) =
        queryCaps (semanticCaps cs) (componentCaps cs U root) :=
      congrArg (fun b => if ∀ x, (componentCaps cs U root x).Nonempty then b else false) (hCap root)
    rw [he]
  exact congrArg (reconstruct (P := P.space.toPrimeSpace)) (funext fun coords => funext (hh coords))

set_option maxHeartbeats 750000 in
private theorem affine_replies : affineRepliesExact.{u,v} := by
  intro A _ _ m w data entry S pre recur hIH hquota hpre hbase harity hwnu hcompat hcycle
    hsupported hSD hFree hdom Q hQ F hF hcontains
  let f := S.operations
  let I := S.meaning
  let order := occurrenceOrder (U := S.domains)
  let call := callBelow data entry recur
  let p : ExplicitCapOracle S.D := fun ts C =>
    ((({S with tables := ts} : Frame.{u,v} w).cap C).map call).getD false
  let pc (s : Finset S.Variable) : ExplicitCapOracle (fun x : s => S.D x.val) := fun ts C =>
    (((S.retained (fun x : s => x.val) ts).cap C).map call).getD false
  let q : ExplicitCapOracle S.D := semanticCaps
  let qc (s : Finset S.Variable) : ExplicitCapOracle (fun x : s => S.D x.val) := semanticCaps
  let tp := Affine.explicitWeakeningTerminates f order F p hdom
  let tq := Affine.explicitWeakeningTerminates f order F q hdom
  have hmax : 1 < S.maximumSize := by
    by_contra h
    have hn := Nat.le_of_not_gt h
    unfold Frame.baseCase at hbase
    split at hbase
    · contradiction
    · simp [hn] at hbase
  have hnt : ∃ x, Nontrivial (S.D x) := by
    by_contra! h
    apply (Nat.not_le_of_gt hmax)
    apply Finset.sup_le
    intro x _
    rw [← Fintype.card_coe]
    exact Fintype.card_le_one_iff_subsingleton.mpr (h x)
  have hquot (x : S.Variable) := chartQuotients_exact data S hQ x
  have hl (x : S.Variable) :
      (F.quotients x).congruence = LeastLinearQuotientSpec.leastLinearCongruence (f x) := by
    rw [hF]
    exact (hquot x).1
  have hnon (x : S.Variable) : Nontrivial (S.D x) → Nontrivial (F.quotients x).space.Point := by
    rw [hF]
    exact (hquot x).2
  obtain ⟨hN, hRows⟩ : I.Normalized ∧ ∀ j : I.Index, (I.table j).rows.Nonempty := by
    obtain ⟨ts, hts, rfl⟩ := normalize_case hpre
    obtain ⟨hnd, _, hform⟩ := ExplicitCSPTables.normalize_input_form _ _ hts
    have ht (R : Table pre.D) (hR : R ∈ (explicitTableInstance ts).constraints) :
        R.rows.Nonempty ∧ ∀ i : R.scope, ¬ R.DummySpec i := by
      obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hR
      exact ⟨(hform T hT).1, (hform T hT).2.2.1⟩
    exact ⟨⟨hnd.map toTable_injective, fun T hT => (ht T hT).2⟩,
      fun j => (ht _ (List.get_mem _ j)).1⟩
  have hirr : I.IrreducibleSpec :=
    (I.supportedIncidenceIrreducible_iff_irreducible hdom hRows).mp hsupported
  have hSD' : (LinkedDeficiencyFieldEnlargementSpec.allWeakened I f).SubdirectSolutionsSpec := by
    intro x a
    obtain ⟨t, ht, he⟩ := hSD x a
    exact ⟨t, (allWeakened_semantics S t).mp ht, he⟩
  have hSemantic : resultCorrect F I (runRound f order F q qc tq S.tables) :=
    Affine.finiteRoundCorrect S.tables f order F q qc tq hdom hwnu hcompat hcycle hirr hN hRows
      hFree hl hnon hnt hcontains hSD'
      (fun ts C _ _ => semanticCaps_correct ts C) (fun _ ts C _ _ => semanticCaps_correct ts C)
  have hTop (ts : List (ExplicitTable S.D)) (ha : ∀ T ∈ ts, T.scope.card ≤ data.arityBound)
      (hc : (explicitTableInstance ts).CompatibleSpec (domainAlgebras f)) (b : F.space.Point) :
      liftQuery F (p ts) b = liftQuery F (q ts) b := by
    have he := capQuery_exact data recur hIH hquota (R := {S with tables := ts}) ha hc _ (fibres_closed f F b)
      (fun _ _ h hn => fullFibreSchedule S F hmax hnon ts b h hn)
    unfold liftQuery queryCaps
    exact congrArg (fun z => if ∀ x, (fibers F b x).Nonempty then z else false) he
  have hWeak := runWeakening_agrees S data.arityBound F hdom p q hTop tp tq S.tables harity hcompat
  have heq : runRound f order F p pc tp S.tables = runRound f order F q qc tq S.tables := by
    unfold runRound
    dsimp only
    have hTop0 : liftQuery F (p S.tables) = liftQuery F (q S.tables) :=
      funext (hTop S.tables harity hcompat)
    rw [hTop0]
    by_cases hTest : (MembershipQuerySpec.seeds F.space.toPrimeSpace).any (liftQuery F (q S.tables)) = true
    · simp only [ite_eq_left hTest]
    · simp only [ite_eq_right hTest]
      by_cases hDim : Fintype.card F.space.Coordinate = 0
      · simp only [ite_eq_left hDim]
      · simp only [ite_eq_right hDim]
        have hf : (MembershipQuerySpec.seeds F.space.toPrimeSpace).all
              (liftQuery F (q S.tables)) = false := by
          cases ha : (MembershipQuerySpec.seeds F.space.toPrimeSpace).all (liftQuery F (q S.tables))
          · rfl
          · have hm : (0 : F.space.Point) ∈ MembershipQuerySpec.seeds F.space.toPrimeSpace := by
              simp [MembershipQuerySpec.seeds]
            exact (hTest (List.any_eq_true.mpr ⟨0, hm, List.all_eq_true.mp ha 0 hm⟩)).elim
        let js := runWeakening order F q tq S.tables
        obtain ⟨_, hDesc, hNorm, hComp, _⟩ :=
          runWeakening_invariants f order F q tq S.tables hN hcompat hf
        have hj (T : ExplicitTable S.D) (hT : T ∈ js) : T.scope.card ≤ data.arityBound := by
          have hm : T.toTable ∈ (explicitTableInstance js).constraints := List.mem_map_of_mem hT
          obtain ⟨R, hR, h⟩ := hDesc _ hm
          obtain ⟨W, hW, rfl⟩ := List.mem_map.mp hR
          exact (Finset.card_le_card h.choose).trans (harity W hW)
        rw [hWeak]
        have hTopJs : (fun b => !liftQuery F (p js) b) = (fun b => !liftQuery F (q js) b) := by
          funext b
          rw [hTop js hj hComp]
        rw [hTopJs]
        have hCStruct (root : S.Variable) :
            let s := usedComponent js root
            let cs := componentRows js root
            let R := S.retained (fun x : s => x.val) cs
            arityBounded data.arityBound R ∧
              R.meaning.CompatibleSpec (domainAlgebras R.operations) ∧ R.meaning.CycleConsistentSpec := by
          intro s cs R
          refine ⟨componentRows_bounded S js hj root, ?_, ?_⟩
          · exact (explicitComponent_correct js root
              (fun a C => C.CompatibleSpec (fun x : a => domainAlgebras f x.val))).mpr
              (component_copies (explicitTableInstance js) root f hNorm hdom hComp).1
          · let AI : AmbientTableInstance S.D := ⟨I, inferInstance, fun _ => inferInstance, hdom⟩
            exact (explicitComponent_correct js root (fun _ C => C.CycleConsistentSpec)).mpr
              (component_ambient_certificates AI f _ root hNorm hDesc hcycle hirr hRows hSD').1
        have hCLift (root : S.Variable) (b : F.space.Point) :
            let s := usedComponent js root
            let cs := componentRows js root
            let G := restrictFamily F (fun x : s => x.val)
            liftQuery G (pc s cs) b = liftQuery G (qc s cs) b := by
          intro s cs G
          let R := S.retained (fun x : s => x.val) cs
          obtain ⟨ha, hc, _⟩ := hCStruct root
          have he := capQuery_exact data recur hIH hquota (R := R) ha hc _
            (fibres_closed R.operations G b)
            (fun raw T hc hn => fibreSchedule S s F hmax hnon cs b raw T hc hn)
          unfold liftQuery queryCaps
          exact congrArg (fun z => if ∀ x, (fibers G b x).Nonempty then z else false) he
        cases hb : List.find? (fun b => !liftQuery F (q js) b) (MembershipQuerySpec.seeds F.space.toPrimeSpace) with
        | none => rfl
        | some b =>
          have hfind : findDeficient F pc js b = findDeficient F qc js b := by
            unfold findDeficient
            refine congrArg (fun p => List.find? p _) (funext fun root => ?_)
            exact congrArg (fun z => uses js root && ! z) (hCLift root b)
          dsimp only
          rw [hfind]
          cases hroot : findDeficient F qc js b with
          | none => rfl
          | some root =>
            dsimp only
            let s := usedComponent js root
            let cs := componentRows js root
            let G := restrictFamily F (fun x : s => x.val)
            let R := S.retained (fun x : s => x.val) cs
            have hscope : R.meaning.ScopeConnectedSpec := by
              have h := List.find?_some hroot
              rw [Bool.and_eq_true] at h
              have hused := h.1
              exact (explicitComponent_correct js root (fun _ C => C.ScopeConnectedSpec)).mpr
                (component_scope_connected (explicitTableInstance js) root ((uses_iff js root).mp hused))
            by_cases hLink : linkedTest cs = true
            · have hLeft : linkedTest (componentRows (runWeakening (occurrenceOrder (U := S.domains)) F q tq S.tables) root) = true := hLink
              have hRight : linkedTest (componentRows (runWeakening order F q tq S.tables) root) = true := hLink
              try simp only [ite_eq_left hLeft, ite_eq_left hRight]
              have he : liftQuery G (pc s cs) = liftQuery G (qc s cs) := funext (hCLift root)
              rw [he]
            · have hLeft : ¬linkedTest (componentRows (runWeakening (occurrenceOrder (U := S.domains)) F q tq S.tables) root) = true := hLink
              have hRight : ¬linkedTest (componentRows (runWeakening order F q tq S.tables) root) = true := hLink
              try simp only [ite_eq_right hLeft, ite_eq_right hRight]
              have hnlink : ¬ R.meaning.LinkedSpec := fun h =>
                hLink ((linkedTest_iff cs).mpr h)
              obtain ⟨ha, hc, hy⟩ := hCStruct root
              have ht : recoverNonlinked F s cs (pc s cs) = recoverNonlinked F s cs (qc s cs) :=
                nonlinkedRecovery_agrees data recur hIH hquota F s cs ha hc hy hscope hnlink
                  (fun x a => (hwnu.2 x).1.2.1.2 a)
              rw [ht]
  change resultCorrect F I (runRound f order F p pc tp S.tables)
  exact heq.symm ▸ hSemantic

end AffineQueries

theorem frameCorrect : FiniteDecisionCorrectnessSpec.FrameCorrect.{u,v} :=
  frameCorrect_of_affineReplies affine_replies

theorem encodedCorrect : FiniteDecisionCorrectnessSpec.EncodedCorrect.{u,s} :=
  encoded_of_frameCorrect frameCorrect

theorem wnuEncodedCorrect : FiniteDecisionCorrectnessSpec.WNUEncodedCorrect.{u,s} :=
  wnuEncoded_of_encodedCorrect encodedCorrect

end TopicsUA.CSP.FiniteDecisionCorrectness
