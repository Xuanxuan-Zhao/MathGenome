import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.FiniteCSPDecisionProcedure
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.ExplicitCSPTables
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialInstanceDefinitions
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Consistency.IrreducibilityQueries
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Consistency.PairPropagation
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.LearnEquationsFromDeficiency
import Batteries.Tactic.OpenPrivate

namespace TopicsUA.CSP.FiniteDecision

open UniversalAlgebra WalksSpec
open Affine Affine.BasicSpec Affine.LiftingQueriesSpec
open FiniteDecisionSpec
open ExplicitCSPTablesSpec (explicitTableDecidableEq)
open scoped BigOperators

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

theorem decisionProgram.{a,b} :
    DecisionProgram.{a,b} := by
  intro A _ _ m w data
  refine ⟨decideWith Affine.explicitWeakeningTerminates data, fun _ => rfl, ?_, ?_⟩
  · intro S h
    simp [decideWith, h]
  · intro S T h b hb
    unfold decideWith
    simp only [h]
    rw [WellFounded.fix_eq]
    unfold invocation
    rw [WellFounded.fix_eq]
    simp [stage, hb]

theorem entrySchedule.{a,b} :
    EntrySchedule.{a,b} := by
  intro A _ _ m w data entry current query hle hlt
  unfold Edge RankLess RankLE at *
  rcases hle with hle | ⟨he, hn⟩ <;>
    rcases hlt with hlt | ⟨he', hn'⟩ <;> omega

theorem supportedCertificate.{a,b} :
    SupportedCertificate.{a,b} := by
  intro A _ _ m w S hDom hRows h
  apply (TableInstance.supportedIncidenceIrreducible_iff_irreducible S.meaning hDom _).mpr h
  intro k
  have hk : S.meaning.table k ∈ S.meaning.constraints := List.getElem_mem k.isLt
  obtain ⟨T, hT, he⟩ := List.mem_map.mp hk
  rw [← he]
  exact_mod_cast hRows T hT

universe u v

variable {A : Type u} [Fintype A] [LinearOrder A] {m : ℕ} {w : (Fin m → A) → A}

private theorem cap_case {S : Frame.{u,v} w} {C : ∀ x, Finset (S.D x)}
    {raw : Frame.{u,v} w} (h : S.cap C = some raw) :
    ∃ hc : ∀ x, Frame.operationClosed (w := w) (Frame.eraseSubtype (C x)),
      raw = { S with
        domains := fun x => Frame.eraseSubtype (C x)
        closed := fun x => (hc x).subuniverse
        tables := S.tables.map (S.cappedTable C) } := by
  unfold Frame.cap at h
  split at h
  · next hc => exact ⟨hc, (Option.some.inj h).symm⟩
  · contradiction

private theorem normalize_case {S T : Frame.{u,v} w} (h : S.normalize = some T) :
    ∃ ts, ExplicitCSPTablesSpec.normalizeInput S.tables = some ts ∧
      T = { S with tables := ts } := by
  exact Option.map_eq_some_iff.mp h |>.imp fun ts ht => ⟨ht.1, ht.2.symm⟩

private theorem erased_card {U : Finset A} (C : Finset ↥U) :
    (Frame.eraseSubtype C).card = C.card :=
  Finset.card_image_of_injective _ Subtype.val_injective

private theorem maximumSize_cap {S : Frame.{u,v} w} {C : ∀ x, Finset (S.D x)}
    {raw T : Frame.{u,v} w} (h : S.cap C = some raw) (hn : raw.normalize = some T) :
    T.maximumSize = maxDomain C := by
  obtain ⟨hc, rfl⟩ := cap_case h
  obtain ⟨ts, _, rfl⟩ := normalize_case hn
  simp [Frame.maximumSize, maxDomain, erased_card]

private theorem cap_card_le (S : Frame.{u,v} w) (C : ∀ x, Finset (S.D x)) (x : S.Variable) :
    (C x).card ≤ (S.domains x).card := by
  simpa using Finset.card_le_univ (C x)

private theorem cap_max_le (S : Frame.{u,v} w) (C : ∀ x, Finset (S.D x)) :
    maxDomain C ≤ S.maximumSize := by
  unfold maxDomain Frame.maximumSize
  apply Finset.sup_le
  intro x hx
  exact (cap_card_le S C x).trans (Finset.le_sup (f := fun x => (S.domains x).card) hx)

private theorem maximumSize_keep_le {V : Type v} [LinearOrder V] [Fintype V]
    (S : Frame.{u,v} w) (parent : V → S.Variable)
    (ts : List (ExplicitTable fun x => S.D (parent x))) :
    (S.retained parent ts).maximumSize ≤ S.maximumSize := by
  unfold Frame.maximumSize
  apply Finset.sup_le
  intro x _
  exact Finset.le_sup (f := fun x => (S.domains x).card) (Finset.mem_univ (parent x))

private theorem cap_total_lt {S : Frame.{u,v} w} {C : ∀ x, Finset (S.D x)}
    {raw T : Frame.{u,v} w} (h : S.cap C = some raw) (hn : raw.normalize = some T)
    (hlt : ∃ x, C x ⊂ Finset.univ) : T.totalSize < S.totalSize := by
  obtain ⟨hc, rfl⟩ := cap_case h
  obtain ⟨ts, _, rfl⟩ := normalize_case hn
  unfold Frame.totalSize
  simp only [erased_card]
  obtain ⟨x, hx⟩ := hlt
  apply Finset.sum_lt_sum (fun y _ => cap_card_le S C y)
  exact ⟨x, Finset.mem_univ _, by simpa using Finset.card_lt_card hx⟩

private theorem maximumSize_eq_maxDomain (S : Frame.{u,v} w) :
    S.maximumSize = maxDomain (D := S.D) (fun _ => Finset.univ) := by
  simp [Frame.maximumSize, maxDomain]

private theorem maximumSize_eq_za03 (S : Frame.{u,v} w) :
    S.maximumSize = IrreducibilityQueriesSpec.maximumDomainSize S.D := by
  simp [Frame.maximumSize, IrreducibilityQueriesSpec.maximumDomainSize]

theorem valueComponentSchedule.{a,b} :
    ValueComponentSchedule.{a,b} := by
  intro A _ _ m w S s ts C hcy hconn hn U root raw T hcap hnorm
  rw [maximumSize_cap hcap hnorm]
  apply lt_of_lt_of_le _ (maximumSize_keep_le S (fun x : s => x.val) ts)
  rw [maximumSize_eq_maxDomain]
  exact Affine.LiftingQueries.componentCapsSmaller C.tables hcy hconn hn U root

theorem fibreSchedule.{a,b} :
    FibreSchedule.{a,b} := by
  intro A _ _ m w S s F hmax hn ts b raw T C G hcap hnorm
  rw [maximumSize_cap hcap hnorm]
  by_cases hnontriv : ∃ x, Nontrivial (C.D x)
  · apply (Affine.LiftingQueries.fibersSmaller G hnontriv (fun x hx => hn x.val hx) b).trans_le
    exact (maximumSize_eq_maxDomain C).symm.le.trans
      (maximumSize_keep_le S (fun x : s => x.val) ts)
  · apply lt_of_le_of_lt _ hmax
    unfold maxDomain
    apply Finset.sup_le
    intro x _
    have hs : Subsingleton (C.D x) :=
      not_nontrivial_iff_subsingleton.mp (fun h => hnontriv ⟨x,h⟩)
    exact (Finset.card_le_univ _).trans (Fintype.card_le_one_iff_subsingleton.mpr hs)

/-- The top-level affine oracle queries the current variable set with a new
table list. The change of table list leaves the domain bound unchanged. -/
theorem fullFibreSchedule (S : Frame.{u,v} w)
    (F : ParameterFamily (domainAlgebras S.operations))
    (hmax : 1 < S.maximumSize)
    (hquot : ∀ x, Nontrivial (S.D x) → Nontrivial (F.quotients x).space.Point)
    (ts : List (ExplicitTable S.D)) (b : F.space.Point) {raw T : Frame.{u,v} w}
    (hcap : ({S with tables := ts} : Frame.{u,v} w).cap (fibers F b) = some raw)
    (hnorm : raw.normalize = some T) :
    T.maximumSize < S.maximumSize := by
  rw [maximumSize_cap hcap hnorm]
  have hnontriv : ∃ x, Nontrivial (S.D x) := by
    by_contra! h
    refine (Nat.not_le_of_gt hmax) (Finset.sup_le fun x _ => ?_)
    have hx := Fintype.card_le_one_iff_subsingleton.mpr (h x)
    simpa using hx
  rw [maximumSize_eq_maxDomain S]
  exact Affine.LiftingQueries.fibersSmaller F hnontriv hquot b

section Projection

open IrreducibilityQueriesSpec

private theorem orderedPin_start (S : Frame.{u,v} w) (d : ℕ) (p : Pin S.D d)
    (hp : p ∈ orderedPins S d) : p.1 ∈ starts S.operations := by
  obtain ⟨seed, hs, h⟩ := List.mem_flatMap.mp hp
  obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp h
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨y, _, hy⟩ := List.mem_flatMap.mp hs
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hy
  exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, (mem_orderedBy _ _ _ _).mp hg⟩

private theorem prepared_query_decrease (S : Frame.{u,v} w) (d r : ℕ)
    (hc : ParentConditions S.vars S.tables S.operations d r) (p : Pin S.D d)
    (hp : p ∈ orderedPins S d) (rec : FailedPin S.D d)
    (hr : preparePin S.vars S.tables p = some rec) (a : S.D rec.tested.val) :
    (rec.repin a).maximumDomainSize < S.maximumSize := by
  have hs := orderedPin_start S d p hp
  simp only [preparePin] at hr
  split at hr
  · next hx =>
    obtain rfl := (Option.some.inj hr).symm
    rw [maximumSize_eq_za03]
    exact TopicsUA.CSP.IrreducibilityQueries.recursiveDomainDecrease
      S.vars S.tables S.operations r hc p.1 hs ⟨p.2.1, hx⟩ a
  · contradiction

theorem projectionSchedule.{a,b} :
    ProjectionSchedule.{a,b} := by
  intro A _ _ m w S root r C d hcond p rec hp hrec c raw T hcap hnorm
  have hdec := prepared_query_decrease C d r hcond p hp rec hrec c
  rw [maximumSize_cap hcap hnorm]
  exact hdec.trans_le (maximumSize_keep_le S _ _)

end Projection

section RetypeTables

open ExplicitCSPTablesSpec

variable {V : Type v} [DecidableEq V] {D E : V → Type u}
  [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)]
  [∀ x, Fintype (E x)] [∀ x, DecidableEq (E x)]

private def tupleEquiv (e : ∀ x, D x ≃ E x) (p : Finset V) :
    ScopeTuple D p ≃ ScopeTuple E p :=
  Equiv.piCongrRight fun i => e i.val

private abbrev retypeTable (e : ∀ x, D x ≃ E x) (T : ExplicitTable D) : ExplicitTable E :=
  ⟨T.scope, T.rows.image (tupleEquiv e T.scope)⟩

private theorem mem_retypeTable (e : ∀ x, D x ≃ E x) (T : ExplicitTable D)
    (r : ScopeTuple D T.scope) :
    tupleEquiv e T.scope r ∈ (retypeTable e T).rows ↔ r ∈ T.rows := by
  change _ ∈ T.rows.image (tupleEquiv e T.scope) ↔ _
  rw [Finset.mem_image]
  simp

private theorem restrict_tupleEquiv (e : ∀ x, D x ≃ E x) {p q : Finset V} (h : p ⊆ q)
    (r : ScopeTuple D q) :
    Table.restrictTupleSpec h (tupleEquiv e q r) =
      tupleEquiv e p (Table.restrictTupleSpec h r) := rfl

private theorem supportTest_iff (T : ExplicitTable D) (p : Finset V) (h : p ⊆ T.scope) :
    supportTest T p h ↔
      ∀ (r s : ScopeTuple D T.scope), s ∈ T.rows →
        Table.restrictTupleSpec h s = Table.restrictTupleSpec h r → r ∈ T.rows := by
  change (cylinder (ExplicitCSPTablesSpec.project T p h) T.scope h).rows = T.rows ↔ _
  simp only [cylinder, ExplicitCSPTablesSpec.project]
  constructor
  · intro hh r s hs he
    rw [← hh]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨s, hs, he⟩⟩
  · intro hh
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun ⟨s, hs, he⟩ => hh r s hs he, fun hr => ⟨r, hr, rfl⟩⟩

private theorem supportTest_retype (e : ∀ x, D x ≃ E x) (T : ExplicitTable D)
    (p : Finset V) (h : p ⊆ T.scope) :
    supportTest (retypeTable e T) p h ↔ supportTest T p h := by
  rw [supportTest_iff (retypeTable e T) p h, supportTest_iff T p h]
  constructor
  · intro hh r s hs he
    apply (mem_retypeTable e T r).mp
    exact hh _ _ ((mem_retypeTable e T s).mpr hs)
      (by rw [restrict_tupleEquiv, restrict_tupleEquiv, he])
  · intro hh r' s' hs' he
    obtain ⟨r, rfl⟩ := (tupleEquiv e T.scope).surjective r'
    obtain ⟨s, rfl⟩ := (tupleEquiv e T.scope).surjective s'
    apply (mem_retypeTable e T r).mpr
    apply hh r s ((mem_retypeTable e T s).mp hs')
    rw [restrict_tupleEquiv, restrict_tupleEquiv] at he
    exact (tupleEquiv e p).injective he

private theorem project_retype (e : ∀ x, D x ≃ E x) (T : ExplicitTable D)
    (p : Finset V) (h : p ⊆ T.scope) :
    ExplicitCSPTablesSpec.project (retypeTable e T) p h = retypeTable e (ExplicitCSPTablesSpec.project T p h) := by
  unfold ExplicitCSPTablesSpec.project retypeTable
  simp only [Finset.image_image]
  rfl

private theorem normalize_retype (e : ∀ x, D x ≃ E x) (T : ExplicitTable D) :
    ExplicitCSPTablesSpec.normalize (retypeTable e T) = retypeTable e (ExplicitCSPTablesSpec.normalize T) := by
  have hsc : essentialScope (retypeTable e T) = essentialScope T := by
    unfold essentialScope
    exact Finset.filter_congr fun x _ => not_congr (supportTest_retype e T _ _)
  let p := essentialScope (retypeTable e T)
  let q := essentialScope T
  have hp : p ⊆ T.scope := Finset.filter_subset _ _
  have hq : q ⊆ T.scope := Finset.filter_subset _ _
  have proj_eq (p q : Finset V) (hp : p ⊆ T.scope) (hq : q ⊆ T.scope)
      (he : p = q) :
      ExplicitCSPTablesSpec.project T p hp = ExplicitCSPTablesSpec.project T q hq := by
    subst q
    rfl
  change ExplicitCSPTablesSpec.project (retypeTable e T) p hp =
    retypeTable e (ExplicitCSPTablesSpec.project T q hq)
  exact (project_retype e T p hp).trans (congrArg _ (proj_eq p q hp hq hsc))

private theorem rank_retype (e : ∀ x, D x ≃ E x) (T : ExplicitTable D) (d k : ℕ) :
    rank d k (retypeTable e T) = rank d k T := by
  have hu (i : T.scope) :
      unarySize (retypeTable e T) i = unarySize T i := by
    change ((T.rows.image (tupleEquiv e T.scope)).image (fun r => r i)).card = _
    unfold unarySize
    have he : ((fun r => r i) ∘ tupleEquiv e T.scope) =
        (e i.val) ∘ (fun r : ScopeTuple D T.scope => r i) := rfl
    rw [Finset.image_image, he, ← Finset.image_image]
    exact Finset.card_image_of_injective _ (e i.val).injective
  have hs : unarySizeSum (retypeTable e T) = unarySizeSum T :=
    Finset.sum_congr rfl fun i _ => hu i
  unfold rank
  rw [hs]
  change (_ + _) * _ + (_ - (T.rows.image (tupleEquiv e T.scope)).card) = _
  rw [Finset.card_image_of_injective _ (tupleEquiv e T.scope).injective]

private noncomputable def capEquiv {U : Finset A} (C : Finset ↥U) :
    ↥C ≃ ↥(Frame.eraseSubtype C) :=
  Equiv.ofBijective Frame.retypeValue ⟨
    fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun x : ↥(Frame.eraseSubtype C) => x.val) h)),
    fun ⟨a,ha⟩ => by
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      exact ⟨⟨b,hb⟩, rfl⟩⟩

private theorem rank_cappedTable_normalized (S : Frame.{u,v} w)
    (C : ∀ x, Finset (S.D x)) (T : ExplicitTable S.D) (d k : ℕ) :
    rank d k (ExplicitCSPTablesSpec.normalize (S.cappedTable C T)) = rank d k (ExplicitCSPTablesSpec.normalize (cap T C)) := by
  change rank d k (ExplicitCSPTablesSpec.normalize (retypeTable (fun x => capEquiv (C x)) (cap T C))) = _
  rw [normalize_retype, rank_retype]

end RetypeTables


section RankSchedule

private theorem dom_card_le_template (S : Frame.{u,v} w) (x : S.Variable) :
    Fintype.card (S.D x) ≤ Fintype.card A := by
  simpa using Finset.card_le_univ (S.domains x)

private theorem foldr_max_le {X : Type*} (f : X → ℕ) (l : List X) (b : ℕ) :
    l.foldr (fun x n => max (f x) n) 0 ≤ b ↔ ∀ x ∈ l, f x ≤ b := by
  induction l with
  | nil => simp
  | cons x xs IH => simp [IH]

private theorem foldr_max_lt {X : Type*} (f : X → ℕ) (l : List X) {b : ℕ} (hb : 0 < b) :
    l.foldr (fun x n => max (f x) n) 0 < b ↔ ∀ x ∈ l, f x < b := by
  induction l with
  | nil => simp [hb]
  | cons x xs IH => simp [IH, max_lt_iff]

private theorem arity_normalize_le {V : Type v} [DecidableEq V] {D : V → Type u}
    [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)] (T : ExplicitTable D) :
    (ExplicitCSPTablesSpec.normalize T).scope.card ≤ T.scope.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

private theorem rank_of_member (k : ℕ) (S : Frame.{u,v} w)
    (T : ExplicitTable S.D) (hT : T ∈ S.tables) :
    ExplicitCSPTablesSpec.rank (Fintype.card A) k T ≤ S.tableRank k :=
  (foldr_max_le _ _ _).mp le_rfl T hT

private theorem positive_template_of_proper_table (S : Frame.{u,v} w)
    (T : ExplicitTable S.D) (hne : T.rows.Nonempty) (hfull : ¬ ExplicitCSPTablesSpec.isFull T) :
    0 < Fintype.card A := by
  by_contra h
  haveI : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  obtain ⟨r, hr⟩ := hne
  apply hfull
  change T.rows = Finset.univ
  ext s
  simp only [Finset.mem_univ, iff_true]
  rwa [Subsingleton.elim s r]

theorem restrictionSchedule.{a,b} :
    RestrictionSchedule.{a,b} := by
  intro A _ _ m w k S C raw T hb hcap hnorm
  have hmax := (maximumSize_cap hcap hnorm).le.trans (cap_max_le S C)
  have htotal := fun hp => cap_total_lt hcap hnorm hp
  obtain ⟨hc, rfl⟩ := cap_case hcap
  obtain ⟨ts, he, rfl⟩ := normalize_case hnorm
  have hout := ExplicitCSPTables.normalize_input_form _ ts he
  refine ⟨?_, hmax, ?_, htotal⟩
  · intro Q hQ
    obtain ⟨_, _, _, R, hR, rfl⟩ := hout.2.2 Q hQ
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hR
    exact (arity_normalize_le _).trans (hb P hP)
  · apply (foldr_max_le _ _ _).mpr
    intro Q hQ
    obtain ⟨hne, hfull, _, R, hR, rfl⟩ := hout.2.2 Q hQ
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hR
    have hd : 0 < Fintype.card A :=
      positive_template_of_proper_table _ _ hne hfull
    rw [rank_cappedTable_normalized]
    exact (ExplicitCSPTables.restriction_rank _ _ P C hd
      (dom_card_le_template S) (hb P hP)).trans (rank_of_member k S P hP)

private theorem allWeakened_mem (S : Frame.{u,v} w) (Q : ExplicitTable S.D) :
    Q ∈ (allWeakened S).tables ↔
      ∃ T ∈ S.tables, Q ∈ ExplicitCSPTablesSpec.weakenings S.operations T := by
  change Q ∈ (occurrenceOrder (U := S.domains)).list _ ↔ _
  rw [(occurrenceOrder (U := S.domains)).complete]
  simp [ExplicitCSPTablesSpec.replaceAll]

private theorem weakening_arity_le (S : Frame.{u,v} w) (T Q : ExplicitTable S.D)
    (h : Q ∈ ExplicitCSPTablesSpec.weakenings S.operations T) :
    Q.scope.card ≤ T.scope.card := by
  obtain ⟨h', _⟩ := Finset.mem_filter.mp h
  obtain ⟨R, _, rfl⟩ := Finset.mem_image.mp h'
  exact arity_normalize_le _

theorem simultaneousWeakeningSchedule.{a,b} :
    SimultaneousWeakeningSchedule.{a,b} := by
  intro A _ _ m w data S hs hd x c raw T hpin hnorm hbase
  let k := data.arityBound
  let J := allWeakened S
  letI : LinearOrder S.Variable := S.order
  let C (y : S.Variable) : Finset (S.D y) :=
    if e : x = y then {e ▸ c} else Finset.univ
  change J.cap C = some raw at hpin
  have hJ : arityBounded k J := by
    intro Q hQ
    obtain ⟨P, hP, hweak⟩ := (allWeakened_mem S Q).mp hQ
    exact (weakening_arity_le S P Q hweak).trans (hs P hP)
  have hres := restrictionSchedule k J C raw T hJ hpin hnorm
  have hJne : J.tables ≠ [] := by
    intro hje
    obtain ⟨hc, rfl⟩ := cap_case hpin
    obtain ⟨ts, he, rfl⟩ := normalize_case hnorm
    have hout := ExplicitCSPTables.normalize_input_form _ ts he
    have ht : ts = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro Q hQ
      obtain ⟨_,_,_,R,hR,_⟩ := hout.2.2 Q hQ
      simp [hje] at hR
    simp [Frame.baseCase, ht] at hbase
  have hA : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨c.val⟩
  have hlt (Q : ExplicitTable S.D) (hQ : Q ∈ J.tables) :
      ExplicitCSPTablesSpec.rank (Fintype.card A) k Q < S.tableRank k := by
    obtain ⟨P, hP, hweak⟩ := (allWeakened_mem S Q).mp hQ
    exact (ExplicitCSPTables.weakening_rank S.operations _ _ P Q hA
      (dom_card_le_template S) (hs P hP) (hd P hP) hweak).trans_le (rank_of_member k S P hP)
  obtain ⟨Q, hQ⟩ := List.exists_mem_of_ne_nil _ hJne
  have hpos : 0 < S.tableRank k := (Nat.zero_le _).trans_lt (hlt Q hQ)
  have hJlt : J.tableRank k < S.tableRank k := (foldr_max_lt _ _ hpos).mpr hlt
  unfold Edge RankLess Frame.rank
  change T.maximumSize < S.maximumSize ∨
    T.maximumSize = S.maximumSize ∧ T.tableRank k < S.tableRank k
  have hle : T.maximumSize ≤ S.maximumSize := hres.2.1
  exact (lt_or_eq_of_le hle).imp id fun h => ⟨h, hres.2.2.1.trans_lt hJlt⟩

/-- The recursive ranks are bounded using only the fixed carrier size and arity. -/
theorem frameRankBound (S : Frame.{u,v} w) (k : ℕ) (h : arityBounded k S) :
    S.maximumSize ≤ Fintype.card A ∧
    S.tableRank k < (k + 1) * (k * Fintype.card A + 1) * (Fintype.card A ^ k + 1) := by
  refine ⟨Finset.sup_le (fun x _ => ?_), ?_⟩
  · simpa using dom_card_le_template S x
  · have hb : 0 < (k + 1) * (k * Fintype.card A + 1) * (Fintype.card A ^ k + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)
    apply (foldr_max_lt _ _ hb).mpr
    intro T hT
    exact ExplicitCSPTables.rank_bound (Fintype.card A) k T (dom_card_le_template S) (h T hT)

end RankSchedule

section Weight

private theorem eraseIdx_toFinset {X : Type*} [DecidableEq X] (xs : List X)
    (h : xs.Nodup) (j : Fin xs.length) :
    (xs.eraseIdx j.val).toFinset = xs.toFinset.erase xs[j] := by
  ext x
  simp only [List.mem_toFinset, Finset.mem_erase, List.mem_eraseIdx_iff_getElem]
  constructor
  · rintro ⟨i, hi, hne, he⟩
    refine ⟨?_, he ▸ List.getElem_mem hi⟩
    intro he'
    apply hne
    exact congrArg (fun k : Fin xs.length => k.val)
      ((List.nodup_iff_injective_get.mp h) (show xs.get ⟨i, hi⟩ = xs.get j from he.trans he'))
  · rintro ⟨hne, hmem⟩
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨i, hi, ?_, he⟩
    rintro rfl
    exact hne he.symm

theorem weakeningSchedule.{a,b} :
    WeakeningSchedule.{a,b} := by
  intro A _ _ m w k S hd hbound hsub hnd F oracle ts hstep
  unfold LearningSpec.explicitWeakening LearningSpec.nextExplicit at hstep
  obtain ⟨j, _, hj⟩ := Option.map_eq_some_iff.mp hstep
  let P := S.tables[j]
  let d := Fintype.card A
  let N := 2 ^ (d ^ k)
  let b := N + 1
  let r (Q : ExplicitTable S.D) := ExplicitCSPTablesSpec.rank d k Q
  let W := ExplicitCSPTablesSpec.weakenings S.operations P
  let v (Q : ExplicitTable S.D) := b ^ r Q
  let f := occurrenceOrder (U := S.domains)
  have hts : ts.toFinset = S.tables.toFinset.erase P ∪ W := by
    ext Q
    rw [List.mem_toFinset, ← hj]
    change Q ∈ f.list _ ↔ _
    rw [f.complete, ExplicitCSPTablesSpec.replaceOne, eraseIdx_toFinset _ hnd]
  have hP : P ∈ S.tables := List.getElem_mem j.isLt
  have hr (Q : ExplicitTable S.D) (hQ : Q ∈ W) : r Q < r P :=
    ExplicitCSPTables.weakening_rank S.operations d k P Q hd (dom_card_le_template S)
      (hbound P hP) (hsub P hP) hQ
  have hW : W.card ≤ N :=
    (ExplicitCSPTables.enumeration_bounds S.operations d k P hd (dom_card_le_template S)
      (hbound P hP)).2.2
  have hb : 0 < b := Nat.succ_pos _
  have hsum : ∑ Q ∈ W, v Q < v P := by
    by_cases hz : r P = 0
    · have he : W = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun Q hQ => by
        have h := hr Q hQ
        omega
      simp [he, v, hz]
    · let s := r P - 1
      have he : r P = s + 1 := by dsimp [s]; omega
      calc
        ∑ Q ∈ W, v Q ≤ ∑ _Q ∈ W, b ^ s := by
          apply Finset.sum_le_sum
          intro Q hQ
          apply pow_le_pow_right₀ (Nat.one_le_iff_ne_zero.mpr hb.ne')
          exact Nat.le_sub_one_of_lt (hr Q hQ)
        _ = W.card * b ^ s := by simp
        _ ≤ N * b ^ s := Nat.mul_le_mul_right _ hW
        _ < b * b ^ s := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos hb _)
        _ = v P := by simp only [v, he, pow_succ']
  change ∑ Q ∈ ts.toFinset, v Q < ∑ Q ∈ S.tables.toFinset, v Q
  rw [hts, ← Finset.sum_erase_add _ _ (List.mem_toFinset.mpr hP)]
  apply lt_of_le_of_lt _ (Nat.add_lt_add_left hsum _)
  rw [← Finset.sum_union_inter]
  exact Nat.le_add_right _ _

end Weight

section AffineRefinement

open private centered additive_single_eq_zero from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Affine.SingleTableLifting
open private linear_expansion project_eq_iff from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.AffineLiftingQueries

private theorem linear_row_expansion {P : PrimeSpace} (p : P.primes)
    (g : P.Block p →ₗ[P.Scalar p] P.Scalar p) (x : P.Block p) :
    g x = rowFunctional p (fun i => g (Pi.single i 1)) x := by
  conv_lhs => rw [← linear_expansion x]
  simp [rowFunctional, map_sum, map_smul, smul_eq_mul, mul_comm]

private theorem makeEquation_points (P : PrimeSpace) (p : P.primes)
    (g : P.Block p →ₗ[P.Scalar p] P.Scalar p) (b : P.Scalar p) :
    equationPoints (makeEquation P p g b) = {x | g (x p) = b} := by
  classical
  unfold makeEquation
  split
  · next h =>
    have hz (i : Fin (P.dimension p)) : g (Pi.single i 1) = 0 := by
      have hi := List.find?_eq_none.mp h i (by simp [blockCoordinates])
      simpa using hi
    have hzero (x : P.Block p) : g x = 0 := by rw [linear_row_expansion]; simp [rowFunctional, hz]
    by_cases hb : b = 0 <;> ext x <;> simp [hb, equationPoints, hzero, eq_comm]
  · rfl

private theorem learnedRow_points {P : PrimeSpace} (e : MembershipQuerySpec.RecoveredEquation P) :
    equationPoints (learnedRow e) = e.points := by
  unfold learnedRow
  rw [makeEquation_points]
  ext x
  change ((∑ i, e.coefficient i * x e.prime i) =
    1 + ∑ i, e.coefficient i * e.anchor i) ↔
      (∑ i, e.coefficient i * (x e.prime i - e.anchor i)) = 1
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [sub_eq_iff_eq_add, add_comm (1 : P.Scalar e.prime)]

private theorem pullRow_points {P Q : PrimeLinearSpace m}
    (φ : Hom P.algebraSpec Q.algebraSpec) (row : Equation Q.toPrimeSpace) :
    equationPoints (pullRow φ row) = φ ⁻¹' equationPoints row := by
  classical
  cases row with
  | identity => rfl
  | contradiction => rfl
  | linear p g hg b =>
    let H : P.Point →+ Q.Scalar p :=
      g.toAddMonoidHom.comp ((Pi.evalAddMonoidHom _ p).comp (centered φ))
    have hH (x : P.Point) : H x = g ((φ x) p) - g ((φ 0) p) := by
      change g ((φ x) p - (φ 0) p) = _
      exact map_sub g _ _
    have hsplit (x : P.Point) : H x = ∑ q : P.primes, H (Pi.single q (x q)) := by
      rw [← map_sum]
      congr 1
      funext q
      rw [Finset.sum_apply]
      exact (Fintype.sum_pi_single q x).symm
    have hn (q : P.primes) (hq : q.val ≠ p.val) (x : P.Block q) :
        H (Pi.single q x) = 0 := additive_single_eq_zero p H q hq x
    simp only [pullRow]
    split
    · next hp =>
      let q : P.primes := ⟨p.val, hp⟩
      have hq (x : P.Point) : H x = H (Pi.single q (x q)) := by
        rw [hsplit]
        refine Finset.sum_eq_single q (fun r _ hr => hn r (fun h => hr (Subtype.ext h)) _)
          (fun hr => (hr (Finset.mem_univ _)).elim)
      let inc : P.Block q →+ P.Point :=
        ⟨⟨Pi.single q, Pi.single_zero _⟩, Pi.single_add _⟩
      let f : P.Block q →ₗ[P.Scalar q] P.Scalar q := (H.comp inc).toZModLinearMap q.val
      have hcoeff (i : Fin (P.dimension q)) :
          f (Pi.single i 1) = g ((φ (unit P.toPrimeSpace ⟨q, i⟩)) p) - g ((φ 0) p) :=
        hH _
      have hform (x : P.Point) : H x = rowFunctional q
          (fun i => g ((φ (unit P.toPrimeSpace ⟨q, i⟩)) p) - g ((φ 0) p)) (x q) := by
        rw [hq]
        change f (x q) = _
        exact (linear_row_expansion q f (x q)).trans
          (congrArg (fun a => rowFunctional q a (x q)) (funext hcoeff))
      rw [makeEquation_points]
      ext x
      change _ = b - g ((φ 0) p) ↔ g ((φ x) p) = b
      rw [← hform, hH]
      exact sub_left_inj
    · next hp =>
      have hz (x : P.Point) : H x = 0 := by
        rw [hsplit]
        exact Finset.sum_eq_zero fun q _ => hn q (fun h => hp (h ▸ q.property)) _
      have hc (x : P.Point) : g ((φ x) p) = g ((φ 0) p) :=
        sub_eq_zero.mp ((hH x).symm.trans (hz x))
      by_cases hb : b - g ((φ 0) p) = 0
      · have hb' := sub_eq_zero.mp hb
        ext x
        simp [equationPoints, hc, hb']
      · have hb' : b ≠ g ((φ 0) p) := fun h => hb (sub_eq_zero.mpr h)
        ext x
        simp [hb, equationPoints, hc, Ne.symm hb']

private theorem elimination_refinement {V : Type v} {D : V → Type u}
    {B : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (F : ParameterFamily B) (rows : List (Equation F.space.toPrimeSpace))
    (cut : Set F.space.Point) (hcut : systemPoints rows = cut) (hproper : cut ≠ Set.univ) :
    match refineFamily F rows with
    | none => cut = ∅
    | some G => ∃ C : Chart F.space.toPrimeSpace,
        G = ⟨selectLinear F.space C.free, F.quotients, F.parametrization.comp (chartHom F.space C)⟩ ∧
        Set.range C.point = cut ∧ familyDimension G < familyDimension F := by
  have hel := (Affine.LiftingQueries.eliminationCorrect F.space.toPrimeSpace rows).2
  unfold refineFamily
  cases h : eliminate F.space.toPrimeSpace rows with
  | none =>
    rw [h] at hel
    exact hcut.symm.trans hel
  | some C =>
    rw [h] at hel
    obtain ⟨hrange, hleft⟩ := hel
    refine ⟨C, rfl, hrange.trans hcut, ?_⟩
    have hfree : C.free ≠ Finset.univ := by
      intro hfull
      apply hproper
      rw [← hcut, ← hrange]
      apply Set.eq_univ_of_forall
      intro x
      refine ⟨project C.free x, ?_⟩
      have hproj := project_eq_iff.mp (hleft (project C.free x))
      funext p i
      exact hproj ⟨p, i⟩ (hfull.symm ▸ Finset.mem_univ _)
    change Fintype.card (projectionSpace F.space.toPrimeSpace C.free).Coordinate <
      Fintype.card F.space.Coordinate
    have hsigma : Finset.univ.sigma (blockCoordinates F.space.toPrimeSpace C.free) = C.free := by
      ext ⟨p, i⟩
      simp [blockCoordinates]
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [← Finset.card_sigma, hsigma, ← Finset.card_univ]
    exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hfree)

set_option maxHeartbeats 850000 in
theorem affineSchedule.{a,b} : AffineSchedule.{a,b} := by
  intro V _ _ D m B F out hlo hproper
  cases out with
  | linked e =>
    have he : systemPoints [learnedRow e] = refinementCut F (.linked e) := by
      ext x
      change (∀ r ∈ [learnedRow e], x ∈ equationPoints r) ↔ x ∈ e.points
      rw [← learnedRow_points]
      simp only [List.mem_singleton, forall_eq]
    rw [affineRefinement.eq_1 F e]
    have hr := elimination_refinement F [learnedRow e] _ he hproper
    cases hn : refineFamily F [learnedRow e] <;> simpa only [hn] using hr
  | nonlinked s rows =>
    let G := LearningSpec.restrictFamily F (fun x : s => x.val)
    let P := groupQuotients (fun x => (G.quotients x).space) F.space.validArity.1
    let hom := P.coordinateIso.toHom.comp G.parametrization
    let row := fun e => pullRow hom (embedLearnedEquation e)
    let equations := rows.map row
    have hrow (x : F.space.Point) (e : ProjectedEquation P.space.toPrimeSpace) :
        x ∈ equationPoints (row e) ↔ hom x ∈ e.points := by
      change x ∈ equationPoints (pullRow hom (embedLearnedEquation e)) ↔ _
      rw [pullRow_points, Affine.LiftingQueries.embedLearnedEquationCorrect]
      rfl
    have he : systemPoints equations = refinementCut F (.nonlinked s rows) := by
      ext x
      change (∀ r ∈ equations, x ∈ equationPoints r) ↔ ∀ e ∈ rows, hom x ∈ e.points
      constructor
      · intro hx e hm
        exact (hrow x e).mp (hx _ (List.mem_map_of_mem hm))
      · intro hx r hm
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
        exact (hrow x e).mpr (hx e he)
    have hstep : affineRefinement F (.nonlinked s rows) = refineFamily F equations :=
      affineRefinement.eq_2 F s rows
    rw [hstep]
    have hr := elimination_refinement F equations _ he hproper
    cases hn : refineFamily F equations <;> simpa only [hn] using hr
  | accept | reject | noComponent => contradiction

end AffineRefinement

section PinSearch

open IrreducibilityQueriesSpec (Query FailedPin preparePin)

private theorem query_same_iff (S : Frame.{u,v} w) (q r : Query S.D) :
    FiniteDecisionSpec.Query.same S q r = true ↔ q = r := by
  cases q with
  | mk U ts caps =>
    cases r with
    | mk V us cuts =>
      by_cases h : U = V
      · subst V
        simp [FiniteDecisionSpec.Query.same]
      · simp [FiniteDecisionSpec.Query.same, h]

def CacheAccurate (S : Frame.{u,v} w) (oracle : Query S.D → Bool) (seen : PinCache S) : Prop :=
  ∀ e ∈ seen, e.2 = e.1.reply oracle

theorem cachedReply_exact (S : Frame.{u,v} w) (oracle : Query S.D → Bool) (q : Query S.D)
    (seen : PinCache S) (hseen : CacheAccurate S oracle seen) :
    (cachedReply S oracle q seen).1 = q.reply oracle ∧
    CacheAccurate S oracle (cachedReply S oracle q seen).2 := by
  unfold cachedReply
  split
  · next e he =>
    have hs : FiniteDecisionSpec.Query.same S e.1 q = true := List.find?_some (p := fun e : Query S.D × Bool =>
      FiniteDecisionSpec.Query.same S e.1 q) he
    have heq := (query_same_iff S e.1 q).mp hs
    exact ⟨(hseen e (List.mem_of_find?_eq_some he)).trans (congrArg (·.reply oracle) heq), hseen⟩
  · refine ⟨rfl, ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · rfl
    · exact hseen e he

theorem firstFailed_exact (S : Frame.{u,v} w) (d : ℕ) (oracle : Query S.D → Bool)
    (ps : List (IrreducibilityQueriesSpec.Pin S.D d)) (seen : PinCache S)
    (hseen : CacheAccurate S oracle seen) :
    (firstFailed S d oracle ps seen).map Prod.fst =
      (ps.filterMap (preparePin S.vars S.tables)).find? fun rec => !(rec.repin rec.value).reply oracle := by
  induction ps generalizing seen with
  | nil => rfl
  | cons p ps ih =>
    cases hrec : preparePin S.vars S.tables p with
    | none => simpa [firstFailed, hrec] using ih seen hseen
    | some rec =>
      have hc := cachedReply_exact S oracle (rec.repin rec.value) seen hseen
      cases hb : (rec.repin rec.value).reply oracle with
      | false => simp [firstFailed, hrec, hc.1, hb]
      | true => simpa [firstFailed, hrec, hc.1, hb] using ih _ hc.2

theorem completePin_exact (S : Frame.{u,v} w) {d : ℕ} (rec : FailedPin S.D d)
    (oracle : Query S.D → Bool) (seen : PinCache S) (hseen : CacheAccurate S oracle seen)
    (a : S.D rec.tested.val) : a ∈ completePin S rec oracle seen ↔ (rec.repin a).reply oracle = true := by
  let add (state : Finset (S.D rec.tested.val) × PinCache S) (c : S.D rec.tested.val) :=
    let (success, cache) := cachedReply S oracle (rec.repin c) state.2
    (if success then insert c state.1 else state.1, cache)
  have loop (xs : List (S.D rec.tested.val)) (allowed : Finset (S.D rec.tested.val))
      (cache : PinCache S) (hc : CacheAccurate S oracle cache) :
      a ∈ (xs.foldl add (allowed, cache)).1 ↔
        a ∈ allowed ∨ (a ∈ xs ∧ (rec.repin a).reply oracle = true) := by
    induction xs generalizing allowed cache with
    | nil => simp
    | cons c xs ih =>
      have he := cachedReply_exact S oracle (rec.repin c) cache hc
      simp only [List.foldl_cons]
      rw [ih _ _ he.2]
      simp only [he.1, List.mem_cons]
      by_cases h : a = c
      · subst c
        cases (rec.repin a).reply oracle <;> simp
      · cases (rec.repin c).reply oracle <;> simp [h]
  change a ∈ ((S.values rec.tested.val).foldl add (∅, seen)).1 ↔ _
  rw [loop _ _ _ hseen]
  simp [Frame.values]

end PinSearch

section FixedTemplateData

private theorem quotient_entry_of_lookup (data : QuotientDictionary m A) (U : Finset A)
    (entry : QuotientData m ↥U) (h : lookupQuotient data U = some entry) :
    (⟨U, entry⟩ : Σ W : Finset A, QuotientData m ↥W) ∈ data := by
  obtain ⟨⟨W, e⟩, hmem, he⟩ := List.exists_of_findSome?_eq_some h
  change (if h : W = U then some (h ▸ e) else none) = some entry at he
  split at he
  · next eq =>
    subst W
    exact (Option.some.inj he) ▸ hmem
  · contradiction

/-- Precompute the fixed input to the solver. Only the finite lookup lists
are used at runtime. -/
theorem fixedDataExists (arityBound : ℕ) (hm : 3 ≤ m) :
    ∃ data : FixedData w, data.arityBound = arityBound := by
  classical
  obtain ⟨choices, hchoices⟩ := ExplicitCSPTables.dictionary_correct w
  obtain ⟨quotients, hquotients⟩ := Affine.LiftingQueries.quotientDictionaryCorrect w hm
  let valid (e : Σ U : Finset A, QuotientData m ↥U) : Prop :=
    ∀ hU : IsSubuniverse (OperationIdentitiesSpec.algebra w) (e.1 : Set A),
      e.2.Valid (domainOp w e.1 hU)
  let kept := quotients.filter fun e => decide (valid e)
  let entries := (choices.filter fun e => e.2 ∈ ExplicitCSPTablesSpec.allChoices).toList
  refine ⟨⟨arityBound, hm, entries, ?_, kept, ?_, ?_⟩, rfl⟩
  · intro U c
    simpa [entries, ExplicitCSPTablesSpec.lookup, and_comm] using hchoices U c
  · intro U hU e he
    have hmem := quotient_entry_of_lookup kept U e he
    exact (of_decide_eq_true (List.mem_filter.mp hmem).2 : valid ⟨U, e⟩) hU
  · intro U hU hn hw hf
    obtain ⟨e, he, hv⟩ := hquotients U hU hn hw hf
    have hmem : (⟨U, e⟩ : Σ U : Finset A, QuotientData m ↥U) ∈ kept :=
      List.mem_filter.mpr ⟨quotient_entry_of_lookup quotients U e he,
        decide_eq_true (show valid ⟨U, e⟩ from fun _ => hv)⟩
    cases h : lookupQuotient kept U with
    | some => rfl
    | none =>
      have hh := List.findSome?_eq_none_iff.mp h ⟨U, e⟩ hmem
      simp at hh

end FixedTemplateData

section StageSchedule

open private reachedScope_iff uses_iff from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.LearnEquationsFromDeficiency

theorem componentParentConditions (data : FixedData w) (S : Frame.{u,v} w)
    (root : S.Variable) (hroot : root ∈ componentRoots S)
    (hdom : ∀ x, Nonempty (S.D x)) (hrows : ∀ T ∈ S.tables, T.rows.Nonempty)
    (harity : arityBounded data.arityBound S)
    (hwnu : specialWNUFamily S.operations) (hcycle : S.meaning.CycleConsistentSpec)
    (hcompat : S.meaning.CompatibleSpec (domainAlgebras S.operations)) :
    let C := testComponent S root
    IrreducibilityQueriesSpec.ParentConditions C.vars C.tables C.operations
      (Fintype.card A) data.arityBound := by
  have hh := (List.mem_filter.mp hroot).2
  rw [Bool.and_eq_true] at hh
  have hused := (uses_iff S.tables root).mp hh.1
  let C := testComponent S root
  have hvars : C.vars.Nodup := by unfold Frame.vars; exact Finset.sort_nodup _ _
  have hmem (x : C.Variable) : x ∈ C.vars := by
    unfold Frame.vars
    exact (Finset.mem_sort _).mpr (Finset.mem_univ _)
  exact IrreducibilityQueries.componentInput S.tables S.operations data.arityBound
    hdom (dom_card_le_template S) (fun T hT => ⟨hrows T hT, harity T hT⟩)
    data.validArity hwnu hcycle hcompat
    _ root hused (reachedScope_iff S.tables root)
    C.vars hvars hmem

private theorem capAt_restart (S : Frame.{u,v} w) (x : S.Variable) (C : Finset (S.D x))
    {raw : Frame.{u,v} w} (h : capAt S x C = some raw) :
    ∃ U : ∀ y, Finset (S.D y), S.cap U = some raw ∧ ∃ y, U y ⊂ Finset.univ := by
  unfold capAt at h
  split at h
  · next hp =>
    let U (y : S.Variable) : Finset (S.D y) :=
      if e : x = y then e ▸ C else Finset.univ
    exact ⟨U, h, x, by simpa [U] using hp.2⟩
  · contradiction

private theorem restart_some {candidate : Option (Frame.{u,v} w)} {raw : Frame.{u,v} w}
    (h : restart candidate = .restart raw) : candidate = some raw := by
  cases candidate <;> simp_all [restart]

private theorem irreducibilityRestart_caps (S : Frame.{u,v} w) (call : Frame.{u,v} w → Bool)
    {raw : Frame.{u,v} w} (h : irreducibilityTest S call = some (some raw)) :
    ∃ U : ∀ y, Finset (S.D y), S.cap U = some raw ∧ ∃ y, U y ⊂ Finset.univ := by
  unfold irreducibilityTest at h
  obtain ⟨root, _, hr⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at hr
  split at hr
  · contradiction
  · exact capAt_restart S _ _ (Option.some.inj hr)

private theorem subdirectRestart_caps (S : Frame.{u,v} w) (call : Frame.{u,v} w → Bool)
    {raw : Frame.{u,v} w} (h : subdirectTest S call = some (some raw)) :
    ∃ U : ∀ y, Finset (S.D y), S.cap U = some raw ∧ ∃ y, U y ⊂ Finset.univ := by
  unfold subdirectTest at h
  obtain ⟨x, _, hx⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at hx
  split at hx
  · contradiction
  · exact capAt_restart S x _ (Option.some.inj hx)

/-- Even with arbitrary recursive replies, every requested restart shrinks a list.
ZA02 supplies strictness for its compatible restriction; the other branches
check strictness before constructing the new frame. -/
theorem stageRestartSchedule (data : FixedData w) (S : Frame.{u,v} w)
    (call : Frame.{u,v} w → Bool)
    (hid : ∀ x a, S.operations x (fun _ => a) = a)
    (hcompat : S.meaning.CompatibleSpec (domainAlgebras S.operations))
    (harity : arityBounded data.arityBound S) {raw T : Frame.{u,v} w}
    (hstage : stage Affine.explicitWeakeningTerminates data S call = .restart raw)
    (hnorm : raw.normalize = some T) :
    arityBounded data.arityBound T ∧ T.maximumSize ≤ S.maximumSize ∧
    T.tableRank data.arityBound ≤ S.tableRank data.arityBound ∧ T.totalSize < S.totalSize := by
  suffices h : ∃ U : ∀ y, Finset (S.D y), S.cap U = some raw ∧ ∃ y, U y ⊂ Finset.univ by
    obtain ⟨U, hcap, hstrict⟩ := h
    obtain ⟨hbound, hmax, hrank, htotal⟩ :=
      restrictionSchedule data.arityBound S U raw T harity hcap hnorm
    exact ⟨hbound, hmax, hrank, htotal hstrict⟩
  unfold stage at hstage
  split at hstage
  · contradiction
  · split at hstage
    · contradiction
    · next allowed hallowed =>
      let C (x : S.Variable) : Finset (S.D x) :=
        Finset.univ.filter fun a => (⟨x,a⟩ : PairPropagation.Value S.D) ∈ allowed
      refine ⟨C, restart_some hstage, ?_⟩
      have h := PairPropagation.test_correct S.operations S.tables hid hcompat
      rw [hallowed] at h
      obtain ⟨x, hx⟩ := h.1
      refine ⟨x, Finset.ssubset_univ_iff.mpr fun he => hx ?_⟩
      have he' := congrArg (fun s : Finset (S.D x) => (s : Set (S.D x))) he
      simpa [C, PairPropagation.caps] using he'
    · split at hstage
      · next out he =>
        exact irreducibilityRestart_caps S call (he.trans (congrArg some (restart_some hstage)))
      · split at hstage
        · next out he =>
          exact subdirectRestart_caps S call (he.trans (congrArg some (restart_some hstage)))
        · split at hstage
          · exact capAt_restart S _ _ (restart_some hstage)
          · contradiction

/-- A compatible cap passes the finite closure test on the original carrier. -/
theorem cap_of_compatible (S : Frame.{u,v} w) (C : ∀ x, Finset (S.D x))
    (hc : ∀ x, IsSubuniverse (domainAlgebras S.operations x) (C x : Set (S.D x))) :
    ∃ raw, S.cap C = some raw := by
  classical
  unfold Frame.cap
  have h x : Frame.operationClosed (w := w) (Frame.eraseSubtype (C x)) := by
    intro a
    have hb (i : Fin m) :
        ∃ b : S.D x, b ∈ C x ∧ b.val = (a i).val :=
      Finset.mem_image.mp (a i).property
    choose b hb he using hb
    apply Finset.mem_image.mpr
    refine ⟨S.operations x b, hc x () b hb, ?_⟩
    exact congrArg w (funext he)
  rw [dite_eq_left h]
  exact ⟨_, rfl⟩

theorem callBelow_of_schedule (data : FixedData w) (entry current query T : Frame.{u,v} w)
    (recur : (U : Frame.{u,v} w) → Edge data U entry → Bool)
    (hquota : RankLE (current.rank data.arityBound) (entry.rank data.arityBound))
    (hnorm : query.normalize = some T) (hbase : T.baseCase = none) (hlocal : Edge data T current) :
    callBelow data entry recur query = recur T (entrySchedule data entry current T hquota hlocal) := by
  have he := entrySchedule data entry current T hquota hlocal
  simp only [callBelow, hnorm, hbase, dite_eq_left he]

/-- Every frame uses the operation of the fixed template on its current lists. -/
theorem inheritedSpecialWNU (S : Frame.{u,v} w) (hw : OperationIdentitiesSpec.specialWNU w) :
    specialWNUFamily S.operations := by
  obtain ⟨⟨hm, ⟨hpos, hid⟩, hone⟩, hspecial⟩ := hw
  refine ⟨hm, fun x => ⟨⟨hm, ⟨hpos, ?_⟩, ?_⟩, ?_⟩⟩
  · intro a
    apply Subtype.ext
    exact hid a.val
  · intro a b i j
    have h (k : Fin m) :
        (fun l => (OperationIdentitiesSpec.oneException k a b l).val) =
          OperationIdentitiesSpec.oneException k a.val b.val := by
      funext l
      by_cases e : l = k <;> simp [OperationIdentitiesSpec.oneException, e]
    apply Subtype.ext
    change w (fun l => (OperationIdentitiesSpec.oneException i a b l).val) =
      w (fun l => (OperationIdentitiesSpec.oneException j a b l).val)
    rw [h i, h j]
    exact hone a.val b.val i j
  · intro i a b
    have h (c : S.D x) :
        (fun l => (OperationIdentitiesSpec.oneException i a c l).val) =
          OperationIdentitiesSpec.oneException i a.val c.val := by
      funext l
      by_cases e : l = i <;> simp [OperationIdentitiesSpec.oneException, e]
    apply Subtype.ext
    change w (fun l => (OperationIdentitiesSpec.oneException i a
      (S.operations x (OperationIdentitiesSpec.oneException i a b)) l).val) =
      w (fun l => (OperationIdentitiesSpec.oneException i a b l).val)
    rw [h]
    change w (OperationIdentitiesSpec.oneException i a.val
      (w (fun l => (OperationIdentitiesSpec.oneException i a b l).val))) =
      w (fun l => (OperationIdentitiesSpec.oneException i a b l).val)
    rw [h b]
    exact hspecial i a.val b.val

end StageSchedule

section TestCertificates

open IrreducibilityQueriesSpec

private theorem orderedPin_mem (S : Frame.{u,v} w) (d : ℕ) (p : Pin S.D d)
    (hp : p.1 ∈ starts S.operations) : p ∈ orderedPins S d := by
  have hs := (Finset.mem_sigma.mp hp).2
  unfold orderedPins orderedSeeds
  apply List.mem_flatMap.mpr
  refine ⟨p.1, List.mem_flatMap.mpr ?_, ?_⟩
  · refine ⟨p.1.1, (Finset.mem_sort _).mpr (Finset.mem_univ _), List.mem_map.mpr ?_⟩
    refine ⟨p.1.2, (mem_orderedBy _ _ _ _).mpr hs, rfl⟩
  · exact List.mem_flatMap.mpr ⟨p.2.1, (Finset.mem_sort _).mpr (Finset.mem_univ _),
      List.mem_map.mpr ⟨p.2.2, (Finset.mem_sort _).mpr (Finset.mem_univ _), rfl⟩⟩

/-- The absence of a failed record after the ordered cached scan gives the ZA03
certificate when the smaller queries have their specified semantics. -/
theorem firstFailed_certificate (S : Frame.{u,v} w) (d r : ℕ)
    (hparent : ParentConditions S.vars S.tables S.operations d r)
    (oracle : Query S.D → Bool)
    (hanswer : ∀ (seed : Run S.D d), seed ∈ starts S.operations →
      ∀ (x : reached (run S.vars S.tables seed)) (a : S.D x.val),
        let q := pinQuery (run S.vars S.tables seed) S.tables x a
        ¬ q.singletonOnly → (oracle q = true ↔ q.Solvable))
    (hnone : firstFailed S d oracle (orderedPins S d) [] = none) :
    S.meaning.IrreducibleSpec := by
  have hall := firstFailed_exact S d oracle (orderedPins S d) [] (by simp [CacheAccurate])
  rw [hnone] at hall
  have hn := List.find?_eq_none.mp hall.symm
  apply (IrreducibilityQueries.checkCorrect S.vars S.tables S.operations r hparent oracle hanswer).2
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hpin, hbad⟩ := Finset.mem_filter.mp hp
  have hstart : p.1 ∈ starts S.operations :=
    (Finset.mem_product.mp (Finset.mem_filter.mp hpin).1).1
  dsimp only at hbad
  split at hbad
  · next hx =>
    let record : FailedPin S.D d :=
      ⟨p.1, run S.vars S.tables p.1, S.tables.map (projectTable _), ⟨p.2.1, hx⟩, p.2.2⟩
    have hprepare : preparePin S.vars S.tables p = some record := by
      unfold preparePin
      exact dite_eq_left hx
    have hm := List.mem_filterMap.mpr ⟨p, orderedPin_mem S d p hstart, hprepare⟩
    have hf := hn record hm
    change (pinQuery (run S.vars S.tables p.1) S.tables ⟨p.2.1, hx⟩ p.2.2).reply oracle = false at hbad
    change ¬ (!((pinQuery (run S.vars S.tables p.1) S.tables ⟨p.2.1, hx⟩ p.2.2).reply oracle)) = true at hf
    exact hf (by rw [hbad]; rfl)
  · contradiction

/-- The all-weakened scan uses one instance for all pins. Its certificate
therefore has the quantifier order required for subdirect solutions. -/
theorem subdirectTest_acceptsPins (S : Frame.{u,v} w) (call : Frame.{u,v} w → Bool)
    (h : subdirectTest S call = none) (x : S.Variable) (a : S.D x) :
    ((pinAt (allWeakened S) x a).map call).getD false = true := by
  unfold subdirectTest at h
  have hxvars : x ∈ S.vars := by
    unfold Frame.vars
    exact (Finset.mem_sort _).mpr (Finset.mem_univ x)
  have hx := List.findSome?_eq_none_iff.mp h x hxvars
  dsimp only at hx
  split at hx
  · next hfull =>
    have ha : a ∈ (Finset.univ : Finset (S.D x)) := Finset.mem_univ _
    have hm : a ∈ Finset.univ.filter
        (fun c : S.D x => ((pinAt (allWeakened S) x c).map call).getD false = true) :=
      hfull.symm ▸ ha
    exact (Finset.mem_filter.mp hm).2
  · contradiction

open private walk_backward from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Consistency.IrreducibilityQueries
open private reachedScope_iff uses_iff from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.LearnEquationsFromDeficiency

private theorem componentRoots_complete (S : Frame.{u,v} w) (x : S.Variable)
    (hx : S.meaning.UsedSpec x) :
    ∃ r ∈ componentRoots S, LearningSpec.reachedScope S.tables r =
      LearningSpec.reachedScope S.tables x := by
  let U := LearningSpec.reachedScope S.tables x
  letI : LinearOrder S.Variable := S.order
  have hxU : x ∈ U := (reachedScope_iff S.tables x x).mpr SimpleGraph.Reachable.rfl
  have hxsort : x ∈ U.sort (· ≤ ·) := (Finset.mem_sort _).mpr hxU
  obtain ⟨r, rs, hrs⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hxsort)
  have hrU : r ∈ U := (Finset.mem_sort _).mp (hrs.symm ▸ List.mem_cons_self)
  have hrx := (reachedScope_iff S.tables x r).mp hrU
  have hreach : LearningSpec.reachedScope S.tables r = U := by
    ext y
    exact (reachedScope_iff S.tables r y).trans
      (Iff.trans ⟨hrx.trans, hrx.symm.trans⟩ (reachedScope_iff S.tables x y).symm)
  have hused : S.meaning.UsedSpec r := by
    obtain ⟨p⟩ := hrx.symm
    exact walk_backward (P := S.meaning.UsedSpec) p hx (by
      intro a b e _
      obtain ⟨_, ⟨s⟩⟩ := e
      exact ⟨s.index, s.left⟩)
  refine ⟨r, List.mem_filter.mpr ⟨(Finset.mem_sort _).mpr (Finset.mem_univ _), ?_⟩, hreach⟩
  rw [Bool.and_eq_true]
  exact ⟨(uses_iff S.tables r).mpr hused, by simp [hreach, hrs]⟩

/-- Combining the component certificates yields supported incidence
irreducibility of the normalized current frame. -/
theorem componentCertificates_supported (S : Frame.{u,v} w)
    (hdom : ∀ x, Nonempty (S.D x)) (hrows : ∀ T ∈ S.tables, T.rows.Nonempty)
    (hcert : ∀ r ∈ componentRoots S, (testComponent S r).meaning.IrreducibleSpec) :
    CrucialInstanceSpec.supportedIncidenceIrreducible S.meaning := by
  apply supportedCertificate S hdom hrows
  apply IrreducibilityQueries.componentwise S.tables hdom hrows
  intro I U hU
  obtain ⟨x, hx, he⟩ := hU
  obtain ⟨r, hr, hrx⟩ := componentRoots_complete S x hx
  have hEq : LearningSpec.reachedScope S.tables r = U := by
    rw [hrx]
    exact Finset.ext fun y => (reachedScope_iff S.tables x y).trans (he y).symm
  rw [← hEq]
  exact hcert r hr

/-- Handoff from the successful ZA03 scans to the nonlinear and affine steps. -/
theorem irreducibilityTest_supported (data : FixedData w) (S : Frame.{u,v} w)
    (call : Frame.{u,v} w → Bool)
    (hdom : ∀ x, Nonempty (S.D x)) (hrows : ∀ T ∈ S.tables, T.rows.Nonempty)
    (harity : arityBounded data.arityBound S) (hwnu : specialWNUFamily S.operations)
    (hcycle : S.meaning.CycleConsistentSpec)
    (hcompat : S.meaning.CompatibleSpec (domainAlgebras S.operations))
    (hanswer : ∀ root ∈ componentRoots S,
      let C := testComponent S root
      ∀ (seed : Run C.D (Fintype.card A)), seed ∈ starts C.operations →
        ∀ (x : reached (run C.vars C.tables seed)) (a : C.D x.val),
          let q := pinQuery (run C.vars C.tables seed) C.tables x a
          ¬ q.singletonOnly →
            (((queryFrame C q).map call).getD false = true ↔ q.Solvable))
    (hnone : irreducibilityTest S call = none) :
    CrucialInstanceSpec.supportedIncidenceIrreducible S.meaning := by
  apply componentCertificates_supported S hdom hrows
  intro root hroot
  let C := testComponent S root
  let oracle := fun q => ((queryFrame C q).map call).getD false
  have hconditions := componentParentConditions data S root hroot hdom hrows harity hwnu hcycle hcompat
  apply firstFailed_certificate C (Fintype.card A) data.arityBound hconditions oracle (hanswer root hroot)
  unfold irreducibilityTest at hnone
  have h := List.findSome?_eq_none_iff.mp hnone root hroot
  dsimp only at h
  split at h
  · assumption
  · contradiction

end TestCertificates

end TopicsUA.CSP.FiniteDecision
