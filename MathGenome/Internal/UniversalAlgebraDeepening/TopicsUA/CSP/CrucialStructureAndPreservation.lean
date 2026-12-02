import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.CrucialStructureAndPreservation
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.LinearBlockFamilyTransport
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.AbsorptionExcludesLinearLoss
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CoverObstructionUnderAbsorption
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialRectangularityAtRank
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.DeficientBlockWeakenings
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.NonsubdirectCoverFromBlockFamily
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.ObstructionWhenEveryClosureEmpty
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.PropagateSingleCap
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.ExistenceOfDividingStep
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.LinearBlockFamilyTransport
namespace TopicsUA.CSP

open UniversalAlgebra
open CrucialStructureAndPreservationSpec CrucialRectangularityAtRankSpec
open Strong.StepsSpec
open WalksSpec (domainAlgebras specialWNUFamily)

section
universe u v w s

open private TableInstance.map_reachable from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialInstanceDefinitions
open private Strong.strongIn_appendWeakStep from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.ChainIntersection
open private scope_nonempty_of_crucial_rows_nonempty capRank_lt_of_ssubset
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialRectangularityAtRank
open private TableInstance.crucial_incidenceConnected from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CommonPinLinearBridges

private def withTables {X : Type v} {D : X → Type u}
    (I : AmbientTableInstance D) (J : TableInstance D) : AmbientTableInstance D :=
  { I with toTableInstance := J }

private theorem strong_nonemptySubalgebra {S : UniversalAlgebra.Signature.{s}}
    {E : Type u} [Finite E] {A : Algebra S E} {w : S.Symbol} {U : Set E}
    (h : isStrong A w U) : nonemptySubalgebra A U :=
  h.some.last ▸ h.some.subalgebra (Fin.last h.some.length)

private theorem cap_rank_lt {X : Type v} {D : X → Type u} [Finite X] [∀ x, Finite (D x)]
    {U V : ∀ x, Set (D x)} (h : V ≤ U) (hne : V ≠ U) : capRank V < capRank U := by
  classical
  have hex : ∃ x, V x ≠ U x := by
    by_contra! he
    exact hne (funext he)
  obtain ⟨x, hx⟩ := hex
  exact capRank_lt_of_ssubset (fun x => h x) ((h x).ssubset_of_ne hx)

private theorem uniformAbsorption_data {X : Type v} {D : X → Type u} {n : ℕ}
    [∀ x, Finite (D x)] {f : DomainOperations D n} {U V : ∀ x, Set (D x)}
    (hU : StrongCaps (domainAlgebras f) () U) (h : UniformAbsorption f U V) :
    V ≤ U ∧ StrongCaps (domainAlgebras f) () V ∧
      ((∀ x, V x = U x ∨ baStep (domainAlgebras f x) () (V x) (U x)) ∨
       (∀ x, V x = U x ∨ centerStep (domainAlgebras f x) () (V x) (U x))) := by
  have data (x : X) (t : StepType (domainAlgebras f x))
      (ht : isChainType t) (hs : isWeakStep () t (V x) (U x)) :
      V x ⊆ U x ∧ isStrong (domainAlgebras f x) () (V x) ∧
      (V x = U x ∨ isStep () t (V x) (U x)) := by
    refine ⟨?_, Strong.strongIn_appendWeakStep (hU x) ht hs, hs.imp And.left id⟩
    rcases hs with ⟨he, _, _⟩ | hs
    · rw [he]
    · exact (Strong.IsStep.properSubalgebra hs).2.le
  rcases h with h | h
  · exact ⟨fun x => (data x .BA trivial (h x)).1,
      fun x => (data x .BA trivial (h x)).2.1,
      Or.inl fun x => (data x .BA trivial (h x)).2.2⟩
  · exact ⟨fun x => (data x .C trivial (h x)).1,
      fun x => (data x .C trivial (h x)).2.1,
      Or.inr fun x => (data x .C trivial (h x)).2.2⟩

private theorem cap_solvable_mono {X : Type v} {D : X → Type u} {I : TableInstance D}
    {U V : ∀ x, Set (D x)} (h : V ≤ U) (hs : (I.cap V).Solvable) :
    (I.cap U).Solvable := by
  obtain ⟨a, ha, hV⟩ := (I.cap_solvable_iff V).mp hs
  exact (I.cap_solvable_iff U).mpr ⟨a, ha, fun x => h x (hV x)⟩

private theorem crucial_of_restoration {X : Type v} {D : X → Type u} [∀ x, Finite (D x)]
    {S : UniversalAlgebra.Signature.{s}} {A : ∀ x, Algebra S (D x)}
    {I : TableInstance D} {U V : ∀ x, Set (D x)}
    (hI : I.Crucial A U) (hfail : ¬ (I.cap V).Solvable)
    (hrest : ∀ k, ((I.replaceByWeakenings A k).cap V).Solvable) :
    I.Crucial A V :=
  ⟨hI.1, fun k => ⟨hfail, hrest k, (hI.2 k).2.2⟩⟩

private theorem replacement_descendant {X : Type v} {D : X → Type u}
    [∀ x, Finite (D x)] {S : UniversalAlgebra.Signature.{s}} (A : ∀ x, Algebra S (D x))
    (I : TableInstance D) (k : I.Index) :
    I.Descendant (I.replaceByWeakenings A k) := by
  intro T hT
  have hmem : T ∈ I.constraints.eraseIdx k.val ++ (I.table k).weakeningTables A := hT
  rcases List.mem_append.mp hmem with h | h
  · exact ⟨T, List.mem_of_mem_eraseIdx h, ⟨Finset.Subset.rfl, fun r hr => hr⟩⟩
  · obtain ⟨hs, hstrict⟩ := Table.strictlyWeakens_of_mem_weakeningTables A h
    exact ⟨I.table k, List.mem_iff_get.mpr ⟨k, rfl⟩, hs, fun r hr => hstrict.le hr⟩

private theorem replacement_compatible {X : Type v} {D : X → Type u}
    [∀ x, Finite (D x)] {S : UniversalAlgebra.Signature.{s}} (A : ∀ x, Algebra S (D x))
    (I : TableInstance D) (hc : I.Compatible A) (k : I.Index) :
    (I.replaceByWeakenings A k).Compatible A := by
  intro l
  have hmem : (I.replaceByWeakenings A k).table l ∈
      I.constraints.eraseIdx k.val ++ (I.table k).weakeningTables A :=
    List.mem_iff_get.mpr ⟨l, rfl⟩
  rcases List.mem_append.mp hmem with h | h
  · obtain ⟨j, hj⟩ := List.mem_iff_get.mp (List.mem_of_mem_eraseIdx h)
    exact hj ▸ hc j
  · exact ((I.table k).weakeningTable_properties A h).1

/-- Give the cover variables fresh labels. -/
private theorem labelCover {X : Type v} {Y : Type w} {D : X → Type u}
    {S : UniversalAlgebra.Signature.{s}} {A : ∀ x, Algebra S (D x)}
    {I : TableInstance D} {p : Y → X} {J : TableInstance (fun y => D (p y))}
    (h : IsExpandedCover I p J) (hc : J.Compatible (fun y => A (p y))) :
    IsLabelledExpandedCover I p J (fun _ => none) A (fun y => A (p y)) :=
  ⟨fun _ => rfl, ⟨by simp, by simp⟩, fun k => (h k).imp (fun hk => ⟨hc k, hk⟩) id⟩

private theorem omitNullary_compatible {X : Type v} {D : X → Type u}
    {S : UniversalAlgebra.Signature.{s}} {A : ∀ x, Algebra S (D x)}
    {I : TableInstance D} (h : I.Compatible A) :
    (CrucialInstanceSpec.omitNullary I).Compatible A := by
  intro k
  have hk := List.mem_iff_get.mpr ⟨k, rfl⟩
  have hk' : (CrucialInstanceSpec.omitNullary I).table k ∈ I.constraints.filter
      (fun T => decide T.scope.Nonempty) := hk
  obtain ⟨l, hl⟩ := List.mem_iff_get.mp (List.mem_filter.mp hk').1
  exact hl ▸ h l


private theorem extend_on_embedding {X : Type v} {Y : Type w} {D : X → Type u}
    (p : Y ↪ X) {U : ∀ x, Set (D x)} (hU : ∀ x, (U x).Nonempty)
    (b : ∀ y, U (p y)) : ∃ a : ∀ x, U x, ∀ y, a (p y) = b y := by
  classical
  let a (x : X) : U x :=
    if h : x ∈ Set.range p then h.choose_spec ▸ b h.choose
    else ⟨(hU x).choose, (hU x).choose_spec⟩
  refine ⟨a, fun y => ?_⟩
  have h : p y ∈ Set.range p := ⟨y, rfl⟩
  have e : h.choose = y := p.injective h.choose_spec
  unfold a
  rw [dite_eq_left h]
  exact (show ∀ (z : Y) (e : z = y) (he : p z = p y),
    (he ▸ b z : U (p y)) = b y from by
      intro z e he
      subst z
      rfl) h.choose e h.choose_spec

namespace WholeTable

variable {X : Type v} {Y : Type w} {D : X → Type u}
variable {p : Y → X} {T : Table D} {Q : Table (fun y => D (p y))}

private noncomputable def scopeMap (h : Table.ExactCopy p T Q) : Q.scope ≃ T.scope :=
  Equiv.ofBijective _ h.choose_spec.1

/-- The tuple map induced by the scope bijection of a whole copied table. -/
private noncomputable def rowMap (h : Table.ExactCopy p T Q) :
    ScopeTuple D T.scope ≃ ScopeTuple (fun y => D (p y)) Q.scope := by
  classical
  exact (Equiv.piCongrLeft (fun i : T.scope => D i.val) (scopeMap h)).symm

private theorem rowMap_apply (h : Table.ExactCopy p T Q)
    (r : ScopeTuple D T.scope) (i : Q.scope) :
    rowMap h r i = r ⟨p i.val, h.choose i⟩ := by
  rfl

private theorem rowMap_mem (h : Table.ExactCopy p T Q) (r : ScopeTuple D T.scope) :
    rowMap h r ∈ Q.rows ↔ r ∈ T.rows := by
  rw [show rowMap h r = ExpandedCoverSpec.copyRow p h.choose r from
    funext (rowMap_apply h r)]
  exact (h.choose_spec.2 r).symm

private theorem holds_iff (h : Table.ExactCopy p T Q) (a : ∀ x, D x) :
    Q.holds (fun y => a (p y)) ↔ T.holds a :=
  (h.choose_spec.2 (fun i => a i.val)).symm

private theorem weakeningRows_iff {S : UniversalAlgebra.Signature.{s}}
    (h : Table.ExactCopy p T Q) (A : ∀ x, Algebra S (D x))
    (r : ScopeTuple D T.scope) :
    rowMap h r ∈ Q.weakeningRows (fun y => A (p y)) ↔
      r ∈ T.weakeningRows A := by
  classical
  let e := rowMap h
  have hm : e '' T.rows = Q.rows := by
    ext r'
    obtain ⟨r', rfl⟩ := e.surjective r'
    refine ⟨fun ⟨x, hx, he⟩ => (rowMap_mem h r').mpr (e.injective he ▸ hx), ?_⟩
    exact fun hr => ⟨r', (rowMap_mem h r').mp hr, rfl⟩
  have mop (f : S.Symbol) (a : Fin (S.arity f) → ScopeTuple D T.scope) :
      e (fun i => (A i.val).op f (fun j => a j i)) =
        fun i => (A (p i.val)).op f (fun j => e (a j) i) := by
    funext i
    simp only [e, rowMap_apply]
  constructor
  · intro hr R hR
    have he : Q.StrictWeakeningSpec (fun y => A (p y)) (e '' R) := by
      refine ⟨?_, ?_⟩
      · rw [← hm]
        apply Set.ssubset_iff_exists.mpr
        obtain ⟨r, hr, hn⟩ := Set.exists_of_ssubset hR.1
        exact ⟨Set.image_mono hR.1.le, e r, ⟨r, hr, rfl⟩,
          fun ⟨b, hb, he⟩ => hn (e.injective he ▸ hb)⟩
      · intro f a ha
        have hw (j) : ∃ b ∈ R, e b = a j := ha j
        choose b hb he using hw
        have hf : e (fun i => (A i.val).op f (fun j => b j i)) =
            fun i => (A (p i.val)).op f (fun j => a j i) := by
          rw [mop]
          simp only [he]
        exact ⟨_, hR.2 f b hb, hf⟩
    obtain ⟨b, hb, hbr⟩ := hr _ he
    exact e.injective hbr ▸ hb
  · intro hr R hR
    have he : T.StrictWeakeningSpec A (e ⁻¹' R) := by
      refine ⟨?_, ?_⟩
      · apply Set.ssubset_iff_exists.mpr
        refine ⟨fun a ha => hR.1.le ((rowMap_mem h a).mpr ha), ?_⟩
        obtain ⟨a, ha, hn⟩ := Set.exists_of_ssubset hR.1
        obtain ⟨b, rfl⟩ := e.surjective a
        exact ⟨b, ha, fun hb => hn ((rowMap_mem h b).mpr hb)⟩
      · intro f a ha
        change e (fun i => (A i.val).op f (fun j => a j i)) ∈ R
        rw [mop]
        exact hR.2 f (fun j => e (a j)) ha
    exact hr _ he

end WholeTable


namespace WholeTable

variable {X : Type v} {Y : Type w} {D : X → Type u} {S : UniversalAlgebra.Signature.{s}}
variable {p : Y → X} {T : Table D} {Q : Table (fun y => D (p y))}

open private TableInstance.sameColumn_iff_rows from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CommonPinLinearBridges

private theorem sameColumn_iff (h : Table.ExactCopy p T Q) (i : Q.scope)
    (a b : D (p i.val)) :
    Q.sameColumn i a b ↔ T.sameColumn (scopeMap h i) a b := by
  refine (TableInstance.sameColumn_iff_rows Q i a b).trans
    (Iff.trans ?_ (TableInstance.sameColumn_iff_rows T (scopeMap h i) a b).symm)
  let e := scopeMap h
  constructor
  · rintro ⟨r, hr, t, ht, hra, htb, hrt⟩
    obtain ⟨r, rfl⟩ := (rowMap h).surjective r
    obtain ⟨t, rfl⟩ := (rowMap h).surjective t
    refine ⟨r, (rowMap_mem h r).mp hr, t, (rowMap_mem h t).mp ht, hra, htb, ?_⟩
    intro j hj
    obtain ⟨j, rfl⟩ := e.surjective j
    exact hrt j (fun he => hj (congrArg e he))
  · rintro ⟨r, hr, t, ht, hra, htb, hrt⟩
    exact ⟨rowMap h r, (rowMap_mem h r).mpr hr, rowMap h t,
      (rowMap_mem h t).mpr ht, hra, htb, fun j hj => hrt (e j) (fun he => hj (e.injective he))⟩

private theorem binary_iff (h : Table.ExactCopy p T Q) (i j : Q.scope)
    (a : D (p i.val)) (b : D (p j.val)) :
    Q.binary i j a b ↔ T.binary (scopeMap h i) (scopeMap h j) a b := by
  constructor
  · rintro ⟨r, hr, ha, hb⟩
    obtain ⟨r, rfl⟩ := (rowMap h).surjective r
    exact ⟨r, (rowMap_mem h r).mp hr, ha, hb⟩
  · rintro ⟨r, hr, ha, hb⟩
    exact ⟨rowMap h r, (rowMap_mem h r).mpr hr, ha, hb⟩

private theorem compatible (h : Table.ExactCopy p T Q) (A : ∀ x, Algebra S (D x))
    (hc : T.Compatible A) : Q.Compatible (fun y => A (p y)) := by
  classical
  intro f a ha
  have hex (j) := (rowMap h).surjective (a j)
  choose b hb using hex
  have hr := hc f b (fun j => (rowMap_mem h (b j)).mp (hb j ▸ ha j))
  have he : rowMap h (fun i => (A i.val).op f (fun j => b j i)) =
      fun i => (A (p i.val)).op f (fun j => a j i) := by
    funext i
    change (A (p i.val)).op f (fun j => rowMap h (b j) i) = _
    simp only [hb]
  change (fun i : Q.scope => (A (p i.val)).op f (fun j => a j i)) ∈ Q.rows
  rw [← he]
  exact (rowMap_mem h _).mpr hr

private theorem cap_subdirect (h : Table.ExactCopy p T Q) (U : ∀ x, Set (D x))
    (hc : (T.cap U).Subdirect) : (Q.cap (fun y => U (p y))).Subdirect := by
  apply ((Q.cap (fun y => U (p y))).subdirect_iff).mpr
  intro i a
  obtain ⟨r, hr, ha⟩ := (T.cap U).subdirect_iff.mp hc (scopeMap h i) a
  let b : ScopeTuple (fun y => U (p y)) Q.scope := fun j => r (scopeMap h j)
  exact ⟨b, (rowMap_mem h (fun j => (r j).val)).mpr hr, ha⟩

open private Table.support_of_invariant from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialWeakening

private theorem dummy_parent (h : Table.ExactCopy p T Q) (i : Q.scope)
    (hd : Q.Dummy i) : T.Dummy (scopeMap h i) := by
  classical
  let e := scopeMap h
  let hT := Finset.erase_subset (e i).val T.scope
  let hQ := Finset.erase_subset i.val Q.scope
  apply Table.support_of_invariant hT
  intro a b he ha
  apply (rowMap_mem h b).mp
  apply ((Q.supports_iff_of_subset hQ).mp hd _).mp
  refine ⟨rowMap h a, (rowMap_mem h a).mpr ha, ?_⟩
  funext j
  let j' : Q.scope := ⟨j.val, hQ j.property⟩
  have hne : (e j').val ≠ (e i).val := by
    intro hj
    exact (Finset.ne_of_mem_erase j.property)
      (congrArg (fun k : Q.scope => k.val) (e.injective (Subtype.ext hj)))
  exact congrFun he ⟨(e j').val, Finset.mem_erase.mpr ⟨hne, (e j').property⟩⟩

private theorem rectangular_parent (h : Table.ExactCopy p T Q)
    (hr : Q.Rectangular) : T.Rectangular := by
  classical
  intro cut _ a b c d ha hb hc hab hac
  let cut' := Q.scope.filter fun y => p y ∈ cut
  apply (rowMap_mem h d).mp
  exact hr cut' (Finset.filter_subset _ _) _ _ _ _
    ((rowMap_mem h a).mpr ha) ((rowMap_mem h b).mpr hb) ((rowMap_mem h c).mpr hc)
    (fun i hi => hab (scopeMap h i) (Finset.mem_filter.mp hi).2)
    (fun i hi => hac (scopeMap h i) (fun hmem => hi (Finset.mem_filter.mpr ⟨i.property, hmem⟩)))

end WholeTable


namespace TablePresentation

variable {X : Type v} {D : X → Type u} {I J : TableInstance D}

/-- Changing occurrences without changing the set of presented tables
leaves the ambient solutions and the available walk relations unchanged. -/
private theorem solutions_eq (h : ∀ T, T ∈ I.constraints ↔ T ∈ J.constraints) :
    I.solutions = J.solutions := by
  ext a
  simp only [I.mem_solutions_iff, J.mem_solutions_iff]
  exact ⟨fun hs T ht => hs T ((h T).mpr ht), fun hs T ht => hs T ((h T).mp ht)⟩

open private TableInstance.step_of_table_eq from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialInstanceDefinitions

private theorem linked_of_map (g : I.Index → J.Index)
    (hg : ∀ k, J.table (g k) = I.table k) (h : I.Linked) : J.Linked := by
  intro x a b
  obtain ⟨p, hp⟩ := h x a b
  have mapWalk {x y : X} (p : I.Walk x y) :
      ∃ q : J.Walk x y, ∀ a b, p.rel a b → q.rel a b := by
    induction p with
    | nil => exact ⟨.nil, fun _ _ h => h⟩
    | @cons x y z e p ih =>
      obtain ⟨q, hq⟩ := ih
      obtain ⟨e', he'⟩ := TableInstance.step_of_table_eq I e (hg e.index)
      refine ⟨.cons e' q, fun a b hab => ?_⟩
      obtain ⟨c, hac, hcb⟩ := hab
      exact ⟨c, (he' a c).mpr hac, hq c b hcb⟩
  obtain ⟨q, hq⟩ := mapWalk p
  exact ⟨q, hq a b hp⟩


private theorem bridgeConnected_of_map {S : UniversalAlgebra.Signature.{s}}
    (A : ∀ x, Algebra S (D x)) (g : I.Index → J.Index)
    (hg : ∀ k, J.table (g k) = I.table k)
    (hsurj : Function.Surjective g)
    (h : I.BridgeConnected A) : J.BridgeConnected A := by
  refine ⟨?_, ?_⟩
  · intro l
    obtain ⟨k, rfl⟩ := hsurj l
    rw [hg]
    exact h.1 k
  · have hstep (k l : I.Index) (he : (I.bridgeGraph A).Adj k l) :
        (J.bridgeGraph A).Reachable (g k) (g l) := by
      by_cases e : g k = g l
      · rw [e]
      obtain ⟨_, x, hk, hl, hf⟩ := he
      refine SimpleGraph.Adj.reachable (G := J.bridgeGraph A)
        ⟨e, x, by rw [hg]; exact hk, by rw [hg]; exact hl, ?_⟩
      have transfer {T Q : Table D} (he : T = Q) {x : X} (hq : x ∈ Q.scope)
          (θ : Congruence (A x)) :
          T.IsRowCongruence A ⟨x, he ▸ hq⟩ θ ↔ Q.IsRowCongruence A ⟨x, hq⟩ θ := by
        cases he
        rfl
      obtain ⟨σ, τ, hσ, hτ, R, hR, hRf⟩ := hf
      exact ⟨σ, τ, (transfer (hg k) hk σ).mpr hσ, (transfer (hg l) hl τ).mpr hτ, R, hR, hRf⟩
    refine { preconnected := ?_, nonempty := h.2.nonempty.map g }
    intro k l
    obtain ⟨k, rfl⟩ := hsurj k
    obtain ⟨l, rfl⟩ := hsurj l
    exact TableInstance.map_reachable g hstep (h.2 k l)

private theorem dedup_data {S : UniversalAlgebra.Signature.{s}}
    (A : ∀ x, Algebra S (D x)) (hL : I.Linked) (hB : I.BridgeConnected A)
    (hN : ¬ I.SubdirectSolutions) :
    I.deduplicate.Linked ∧ I.deduplicate.BridgeConnected A ∧
      ¬ I.deduplicate.SubdirectSolutions := by
  classical
  have hmem (T : Table D) : T ∈ I.constraints ↔ T ∈ I.deduplicate.constraints :=
    List.mem_dedup.symm
  have hex (k : I.Index) : ∃ j : I.deduplicate.Index, I.deduplicate.table j = I.table k :=
    List.mem_iff_get.mp ((hmem _).mp (List.mem_iff_get.mpr ⟨k, rfl⟩))
  choose g hg using hex
  have hsurj (l : I.deduplicate.Index) : ∃ k, g k = l := by
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp ((hmem _).mpr (List.mem_iff_get.mpr ⟨l, rfl⟩))
    refine ⟨k, ?_⟩
    have hn : I.deduplicate.constraints.Nodup := List.nodup_dedup _
    exact (List.nodup_iff_injective_get.mp hn) ((hg k).trans hk)
  refine ⟨linked_of_map g hg hL, bridgeConnected_of_map A g hg hsurj hB, ?_⟩
  intro hs
  apply hN
  intro x a
  obtain ⟨b, hb, he⟩ := hs x a
  refine ⟨b, ?_, he⟩
  change b ∈ I.solutions
  rwa [solutions_eq hmem]

end TablePresentation


open private projection_table_origin from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Instances.ExpandedCover
open private TableInstance.supportedIndexEquiv TableInstance.supported_table
  TableInstance.supported_scope_mem
  TableInstance.supported_used TableInstance.supported_incidenceConnected
  TableInstance.supported_subdirect_imp TableInstance.mem_usedVariables
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CommonPinLinearBridges
open CommonPinLinearBridgesSpec (supportedProjection supportedOccurrence)

private theorem occurrence_exactCopy {X : Type v} {D : X → Type u} {J : TableInstance D}
    {p : Finset X} (c : J.ProjectedOccurrence p)
    (h : ∀ x ∈ (J.table c.parent).scope, ∃ i : c.scope, i.val.val = x) :
    Table.ExactCopy (fun x : p => x.val) (J.table c.parent) c.table := by
  let g (i : c.scope) : (J.table c.parent).scope := ⟨i.val.val, c.included i⟩
  have hg : Function.Injective g := fun _ _ e =>
    Subtype.ext (Subtype.ext (congrArg (fun j : (J.table c.parent).scope => j.val) e))
  have hs : Function.Surjective g := fun j =>
    (h j.val j.property).imp fun i hi => Subtype.ext hi
  refine ⟨c.included, ⟨hg, hs⟩, fun r => ⟨fun hr => ⟨r, hr, fun _ => rfl⟩, ?_⟩⟩
  rintro ⟨a, ha, he⟩
  have e : a = r := by
    funext i
    obtain ⟨j, rfl⟩ := hs i
    exact he j
  exact e ▸ ha

private theorem supported_whole {X : Type v} {D : X → Type u} (I : TableInstance D)
    (c : I.ProjectedOccurrence (supportedProjection I).retained)
    (hc : c ∈ (supportedProjection I).occurrences) :
    ∀ x ∈ (I.table c.parent).scope, ∃ i : c.scope, i.val.val = x := by
  change c ∈ List.ofFn (supportedOccurrence I) at hc
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hc
  intro x hx
  let x' : (supportedProjection I).retained :=
    ⟨x, (TableInstance.mem_usedVariables x).mpr ⟨k, hx⟩⟩
  exact ⟨⟨x', (TableInstance.supported_scope_mem k x').mpr hx⟩, rfl⟩


namespace WholeInstance

variable {X : Type v} {Y : Type w} {D : X → Type u} {S : UniversalAlgebra.Signature.{s}}
variable {p : Y ↪ X} {I : TableInstance D} {J : TableInstance (fun y => D (p y))}
variable (e : J.Index ≃ I.Index) (h : ∀ k, Table.ExactCopy p (I.table (e k)) (J.table k))
include e h

private theorem expandedCover : IsExpandedCover I p J := by
  intro k
  obtain ⟨hmem, hinj, hrows⟩ := h k
  exact Or.inl ⟨fun _ _ he => hinj.1 (Subtype.ext he), e k, hmem, fun r hr => (hrows r).mp hr⟩

private theorem solutions_iff (a : ∀ x, D x) :
    (fun y => a (p y)) ∈ J.solutions ↔ a ∈ I.solutions := by
  constructor
  · intro ha l
    obtain ⟨k, rfl⟩ := e.surjective l
    exact (WholeTable.holds_iff (h k) a).mp (ha k)
  · exact fun ha k => (WholeTable.holds_iff (h k) a).mpr (ha (e k))

private theorem crucial_copy [∀ x, Finite (D x)] (A : ∀ x, Algebra S (D x))
    (U : ∀ x, Set (D x)) (hU : ∀ x, (U x).Nonempty) (hcr : I.Crucial A U) :
    J.Crucial (fun y => A (p y)) (fun y => U (p y)) := by
  refine ⟨hcr.1.map e.symm, fun k => ⟨?_, ?_, ?_⟩⟩
  · intro hsol
    obtain ⟨b, hb⟩ := hsol
    obtain ⟨a, ha⟩ := extend_on_embedding p hU b
    apply (hcr.2 (e k)).1
    apply (I.cap_solvable_iff U).mpr
    have he : (fun y => (a (p y)).val) = fun y => (b y).val :=
      funext fun y => congrArg Subtype.val (ha y)
    refine ⟨fun x => (a x).val, (solutions_iff e h _).mp ?_, fun x => (a x).property⟩
    rw [he]
    exact (J.cap_solutions_iff _ b).mp hb
  · obtain ⟨a, ha, hcap⟩ := ((I.replaceByWeakenings A (e k)).cap_solvable_iff U).mp
      (hcr.2 (e k)).2.1
    obtain ⟨hother, hweak⟩ := (I.replaceByWeakenings_solutions_iff A (e k) a).mp ha
    apply ((J.replaceByWeakenings (fun y => A (p y)) k).cap_solvable_iff _).mpr
    refine ⟨fun y => a (p y), (J.replaceByWeakenings_solutions_iff _ k _).mpr ⟨?_, ?_⟩,
      fun y => hcap (p y)⟩
    · exact fun l hne => (WholeTable.holds_iff (h l) a).mpr
        (hother (e l) (fun he => hne (e.injective he)))
    · exact (WholeTable.weakeningRows_iff (h k) A _).mpr hweak
  · exact fun j hj => (hcr.2 (e k)).2.2 _ (WholeTable.dummy_parent (h k) j hj)

private theorem bridgeConnected_parent (A : ∀ x, Algebra S (D x))
    (hb : J.BridgeConnected (fun y => A (p y))) : I.BridgeConnected A := by
  refine ⟨?_, { preconnected := ?_, nonempty := hb.2.nonempty.map e }⟩
  · intro k
    obtain ⟨l, rfl⟩ := e.surjective k
    refine ⟨WholeTable.rectangular_parent (h l) (hb.1 l).1, fun i => ?_⟩
    obtain ⟨j, rfl⟩ := (WholeTable.scopeMap (h l)).surjective i
    obtain ⟨θ, hθ, hir⟩ := (hb.1 l).2 j
    exact ⟨θ, fun a b => (hθ a b).trans (WholeTable.sameColumn_iff (h l) j a b), hir⟩
  · have hadj (k l : J.Index) (he : (J.bridgeGraph (fun y => A (p y))).Adj k l) :
        (I.bridgeGraph A).Reachable (e k) (e l) := by
      obtain ⟨hn, y, hk, hl, θ, η, hθ, hη, R, hR, hRf⟩ := he
      exact SimpleGraph.Adj.reachable (G := I.bridgeGraph A)
        ⟨fun hkl => hn (e.injective hkl), p y, (h k).choose ⟨y, hk⟩, (h l).choose ⟨y, hl⟩,
          θ, η, fun a b => (hθ a b).trans (WholeTable.sameColumn_iff (h k) ⟨y, hk⟩ a b),
            fun a b => (hη a b).trans (WholeTable.sameColumn_iff (h l) ⟨y, hl⟩ a b), R, hR, hRf⟩
    intro k l
    obtain ⟨k, rfl⟩ := e.surjective k
    obtain ⟨l, rfl⟩ := e.surjective l
    exact TableInstance.map_reachable e hadj (hb.2 k l)

private theorem linear_parent (A : ∀ x, Algebra S (D x))
    (hr : ∀ k, (I.table k).Rectangular)
    (hl : J.LinearType (fun y => A (p y))) : I.LinearType A := by
  intro k i
  obtain ⟨l, rfl⟩ := e.surjective k
  obtain ⟨j, rfl⟩ := (WholeTable.scopeMap (h l)).surjective i
  obtain ⟨_, θ, hθ, hlin⟩ := hl l j
  exact ⟨(hr _).rectangularAt _, θ,
    fun a b => (hθ a b).trans (WholeTable.sameColumn_iff (h l) j a b), hlin⟩

private theorem walk_parent {y z : Y} (r : J.Walk y z) :
    ∃ q : I.Walk (p y) (p z), ∀ a b, r.rel a b → q.rel a b := by
  induction r with
  | nil => exact ⟨.nil, fun _ _ h => h⟩
  | @cons x y z s r ih =>
    obtain ⟨q, hq⟩ := ih
    let t : I.Step (p x) (p y) :=
      ⟨e s.index, (h s.index).choose ⟨x, s.left⟩, (h s.index).choose ⟨y, s.right⟩⟩
    refine ⟨.cons t q, fun a b hab => ?_⟩
    obtain ⟨c, hac, hcb⟩ := hab
    exact ⟨c, (WholeTable.binary_iff (h s.index) ⟨x, s.left⟩ ⟨y, s.right⟩ a c).mp hac,
      hq c b hcb⟩

private theorem linked_parent (hp : Function.Surjective p) (hl : J.Linked) : I.Linked := by
  intro x a b
  obtain ⟨y, rfl⟩ := hp x
  obtain ⟨r, hr⟩ := hl y a b
  obtain ⟨q, hq⟩ := walk_parent e h r
  exact ⟨q, hq a b hr⟩

private theorem subdirect_copy (hs : I.SubdirectSolutions) : J.SubdirectSolutions := by
  intro y a
  obtain ⟨b, hb, he⟩ := hs (p y) a
  exact ⟨fun y => b (p y), (solutions_iff e h b).mpr hb, he⟩

private theorem linked_copy (hl : I.Linked) : J.Linked := by
  have lift {x z : X} (q : I.Walk x z) :
      ∀ y : Y, ∀ hy : p y = x, ∀ a : D (p y), ∀ b : D z, q.rel (cast (congrArg D hy) a) b →
        ∃ y' : Y, ∃ hy' : p y' = z, ∃ r : J.Walk y y', ∃ c : D (p y'),
          cast (congrArg D hy') c = b ∧ r.rel a c := by
    induction q with
    | nil =>
      intro y he a b hrel
      exact ⟨y, he, .nil, a, hrel, rfl⟩
    | @cons x t z step q ih =>
      intro y hy a b hab
      obtain ⟨b', hab', hb'b⟩ := hab
      obtain ⟨k, hk⟩ := e.surjective step.index
      have hcopy : Table.ExactCopy p (I.table step.index) (J.table k) := hk ▸ h k
      obtain ⟨i, hi⟩ := (WholeTable.scopeMap hcopy).surjective ⟨x, step.left⟩
      obtain ⟨j, hj⟩ := (WholeTable.scopeMap hcopy).surjective ⟨t, step.right⟩
      have hi' : p i.val = x := congrArg Subtype.val hi
      have hj' : p j.val = t := congrArg Subtype.val hj
      have hiy : i.val = y := p.injective (hi'.trans hy.symm)
      let step' : J.Step y j.val := ⟨k, hiy ▸ i.property, j.property⟩
      let c : D (p j.val) := cast (congrArg D hj'.symm) b'
      have hc : cast (congrArg D hj') c = b' := by simp [c]
      obtain ⟨y', hy', r, d, hdb, hcd⟩ := ih j.val hj' c b (hc.symm ▸ hb'b)
      refine ⟨y', hy', .cons step' r, d, hdb, c, ?_, hcd⟩
      have lifted_binary {T : Table D} {i j i' j' : T.scope}
          (hi : i = i') (hj : j = j') (a : D i.val) (b : D j.val) :
          T.binary i' j' (cast (congrArg (fun k : T.scope => D k.val) hi) a)
            (cast (congrArg (fun k : T.scope => D k.val) hj) b) ↔
            T.binary i j a b := by
        cases hi
        cases hj
        rfl
      have hi_eq : (⟨y, step'.left⟩ : (J.table k).scope) = i := Subtype.ext hiy.symm
      have hi_step : WholeTable.scopeMap hcopy ⟨y, step'.left⟩ = ⟨x, step.left⟩ :=
        (congrArg (WholeTable.scopeMap hcopy) hi_eq).trans hi
      apply (WholeTable.binary_iff hcopy ⟨y, step'.left⟩ j a c).mpr
      apply (lifted_binary hi_step hj a c).mp
      change (I.table step.index).binary ⟨x, step.left⟩ ⟨t, step.right⟩ (cast (congrArg D hy) a) (cast (congrArg D hj') c)
      rw [hc]
      exact hab'
  intro y a b
  obtain ⟨q, hq⟩ := hl (p y) a b
  obtain ⟨y', he, r, c, hcb, hr⟩ := lift q y rfl a b hq
  have hy' : y' = y := p.injective he
  subst y'
  have hc : c = b := hcb
  exact ⟨r, hc ▸ hr⟩

private theorem bridgeConnected_copy (A : ∀ x, Algebra S (D x))
    (hr : ∀ k, (J.table k).Rectangular)
    (hb : I.BridgeConnected A) : J.BridgeConnected (fun y => A (p y)) := by
  let B y := A (p y)
  refine ⟨?_, { preconnected := ?_, nonempty := hb.2.nonempty.map e.symm }⟩
  · intro k
    refine ⟨hr k, fun i => ?_⟩
    obtain ⟨θ, hθ, hir⟩ := (hb.1 (e k)).2 (WholeTable.scopeMap (h k) i)
    exact ⟨θ, fun a b => (hθ a b).trans (WholeTable.sameColumn_iff (h k) i a b).symm, hir⟩
  · have hadj (a b : I.Index) (hab : (I.bridgeGraph A).Adj a b) :
        (J.bridgeGraph B).Reachable (e.symm a) (e.symm b) := by
      obtain ⟨hn, x, ha, hb, θ, η, hθ, hη, R, hR, hRf⟩ := hab
      let k := e.symm a
      let l := e.symm b
      have hk : Table.ExactCopy p (I.table a) (J.table k) := e.apply_symm_apply a ▸ h k
      have hl : Table.ExactCopy p (I.table b) (J.table l) := e.apply_symm_apply b ▸ h l
      obtain ⟨i, hi⟩ := (WholeTable.scopeMap hk).surjective ⟨x, ha⟩
      obtain ⟨j, hj⟩ := (WholeTable.scopeMap hl).surjective ⟨x, hb⟩
      have hxy : p i.val = x := congrArg Subtype.val hi
      have hij : i.val = j.val := p.injective (hxy.trans (congrArg Subtype.val hj).symm)
      let i' : (J.table l).scope := ⟨i.val, hij.symm ▸ j.property⟩
      have hi' : i' = j := Subtype.ext hij
      have hi'l : WholeTable.scopeMap hl i' = ⟨x, hb⟩ :=
        (congrArg (WholeTable.scopeMap hl) hi').trans hj
      subst x
      exact SimpleGraph.Adj.reachable (G := J.bridgeGraph B)
        ⟨fun hkl => hn (e.symm.injective hkl), i.val, i.property, i'.property, θ, η,
          fun a b => (hθ a b).trans (WholeTable.sameColumn_iff hk i a b).symm,
          fun a b => (hη a b).trans (WholeTable.sameColumn_iff hl i' a b).symm, R, hR, hRf⟩
    intro k l
    simpa using TableInstance.map_reachable e.symm hadj (hb.2 (e k) (e l))


end WholeInstance


private theorem projection_obstruction {X : Type v} {D : X → Type u}
    [Finite X] [∀ x, Finite (D x)] [∀ x, Nonempty (D x)]
    {n : ℕ} {f : DomainOperations D n} {J : TableInstance D}
    {U V : ∀ x, Set (D x)} (hW : specialWNUFamily f)
    (hc : J.Compatible (domainAlgebras f)) (hcy : J.CycleConsistent)
    (hcr : J.Crucial (domainAlgebras f) V) (hu : UniformAbsorption f U V)
    (hP : linkedBridgeSubinstance J f) :
    ¬ (J.cap U).Solvable := by
  classical
  obtain ⟨P, _, hwhole, hlink, hB, hsub⟩ := hP
  let K := P.toInstance.deduplicate
  let inc : (↑P.retained) ↪ X := ⟨Subtype.val, Subtype.val_injective⟩
  obtain ⟨hlink, hB, hsub⟩ := TablePresentation.dedup_data
    (fun x : P.retained => domainAlgebras f x.val) hlink hB hsub
  have hex (k : K.Index) : ∃ c ∈ P.occurrences, c.table = K.table k := by
    have hk : K.table k ∈ K.constraints := List.mem_iff_get.mpr ⟨k, rfl⟩
    have hmem : K.table k ∈ P.toInstance.constraints := List.mem_dedup.mp hk
    exact List.mem_map.mp hmem
  choose c hcm hct using hex
  have hcp (k : K.Index) : Table.ExactCopy inc (J.table (c k).parent) (K.table k) :=
    hct k ▸ occurrence_exactCopy (c k) (hwhole (c k) (hcm k))
  let incl : K.Index ↪ J.Index :=
    ⟨fun k => (c k).parent, by
      intro k l he
      change (c k).parent = (c l).parent at he
      have hn : K.constraints.Nodup := List.nodup_dedup _
      apply (List.nodup_iff_injective_get.mp hn)
      change K.table k = K.table l
      rw [← hct k, ← hct l]
      have hscope : (c k).scope = (c l).scope := by
        ext i
        constructor <;> intro hi
        · obtain ⟨j, hj⟩ := hwhole (c l) (hcm l) i.val (he ▸ (c k).included ⟨i, hi⟩)
          exact (Subtype.ext hj : j.val = i) ▸ j.property
        · obtain ⟨j, hj⟩ := hwhole (c k) (hcm k) i.val (he.symm ▸ (c l).included ⟨i, hi⟩)
          exact (Subtype.ext hj : j.val = i) ▸ j.property
      have ext_occ (a b : J.ProjectedOccurrence P.retained)
          (hparent : a.parent = b.parent) (hscope : a.scope = b.scope) : a = b := by
        cases a
        cases b
        cases hparent
        cases hscope
        rfl
      have hce := ext_occ (c k) (c l) he hscope
      exact congrArg TableInstance.ProjectedOccurrence.table hce⟩
  exact TableInstance.unsatisfiable_of_linked_bridgeConnected_subinstance
    f J U V hW hc hcy hcr hu ⟨_, inc, K, incl, hcp, hlink, hB, hsub⟩

private theorem linearAlternative {X : Type v} {D : X → Type u}
    [Finite X] [∀ x, Finite (D x)] [∀ x, Nonempty (D x)]
    {n : ℕ} {f : DomainOperations D n} {I : TableInstance D} {U : ∀ x, Set (D x)}
    (hc : I.Compatible (domainAlgebras f)) (hr : ∀ k, (I.table k).Rectangular)
    (h : LinearBlockFamilyTransportSpec.structuralAlternative I (domainAlgebras f) U) :
    structuralConclusion I f U := by
  refine ⟨hr, h.imp id ?_⟩
  rintro ⟨hcov, hcr, hused, hlink, hb, hn⟩
  let J : AmbientTableInstance D := ⟨I, inferInstance, inferInstance, inferInstance⟩
  exact ⟨X, id, J, some, hcov, hc, hcr, supportedProjection I, hused,
    fun c => supported_whole I c, hlink, hb, hn⟩

open BlockClosureTreesSpec (totalSize copyTable blockClosure)
open NonsubdirectCoverFromBlockFamilySpec (HasCrucialNonsubdirectCover StructuralAlternativeBelow)
open private Table.exists_assignment from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialWeakening

private theorem renameTable_exactCopy {X : Type v} {Y : Type w} {D : X → Type u}
    (p : Y ↪ X) (Q : Table (fun y => D (p y))) :
    Table.ExactCopy p (copyTable (p := p) (q := id) p (fun _ => rfl) Q) Q := by
  let h (i : Q.scope) : p i.val ∈ Q.scope.map p :=
    Finset.mem_map.mpr ⟨i.val, i.property, rfl⟩
  refine ⟨h, ⟨fun i j e => Subtype.ext (p.injective (congrArg Subtype.val e)), ?_⟩, ?_⟩
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    exact ⟨⟨y, hy⟩, rfl⟩
  · exact fun _ => Iff.rfl

private theorem renameTable_eq_of_exactCopy {X : Type v} {Y : Type w} {D : X → Type u}
    [∀ x, Nonempty (D x)] {p : Y ↪ X} {T : Table D} {Q : Table (fun y => D (p y))}
    (h : Table.ExactCopy p T Q) :
    copyTable (p := p) (q := id) p (fun _ => rfl) Q = T := by
  let R := copyTable (p := p) (q := id) p (fun _ => rfl) Q
  have hscope : R.scope = T.scope := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      exact h.choose ⟨y, hy⟩
    · intro hx
      obtain ⟨j, hj⟩ := (WholeTable.scopeMap h).surjective ⟨x, hx⟩
      exact Finset.mem_map.mpr ⟨j.val, j.property, congrArg Subtype.val hj⟩
  have hholds : ∀ a, R.holds a ↔ T.holds a := fun a =>
    ((WholeTable.holds_iff (renameTable_exactCopy p Q) a).symm).trans (WholeTable.holds_iff h a)
  have aux (P T : Table D) (hs : P.scope = T.scope)
      (hh : ∀ a, P.holds a ↔ T.holds a) : P = T := by
    obtain ⟨p, rp⟩ := P
    obtain ⟨q, rq⟩ := T
    change p = q at hs
    subst q
    congr 1
    ext r
    obtain ⟨a, ha⟩ := Table.exists_assignment (T := Table.mk p rp)
      (fun x => inferInstance) r
    have h := hh a
    change (fun i : p => a i.val) ∈ rp ↔ (fun i : p => a i.val) ∈ rq at h
    rwa [ha] at h
  exact aux R T hscope hholds

private theorem structuralAlternativeBelow_of_structuralBelow.{a,b} {n rank : ℕ}
    (hbelow : structuralBelow.{a,b} rank) : StructuralAlternativeBelow.{a,b} n rank := by
  classical
  intro X D _ _ A I U hlt hW hne hc hcy hir hscope hac hstrong hcr
  let : ∀ x, Nonempty (D x) := fun x => ⟨(hne x).choose⟩
  let J : AmbientTableInstance D := ⟨I, inferInstance, inferInstance, inferInstance⟩
  let f : DomainOperations D n := fun x => (A x).op ()
  have he (x : X) : domainAlgebras f x = A x := by
    change OperationIdentitiesSpec.algebra ((A x).op ()) = A x
    generalize A x = B
    cases B with
    | mk op =>
      change UniversalAlgebra.Algebra.mk (fun _ a => op () a) = UniversalAlgebra.Algebra.mk op
      congr 1
  have hA : domainAlgebras f = A := funext he
  have hcf : I.Compatible (domainAlgebras f) := by rw [hA]; exact hc
  have hsf : StrongCaps (domainAlgebras f) () U := by rw [hA]; exact hstrong
  have hcrf : I.Crucial (domainAlgebras f) U := by rw [hA]; exact hcr
  rcases (hbelow J f U hcf hcy hir hscope hsf hac hcrf hlt).2 with hl | hcov
  · exact Or.inl (hA ▸ hl)
  · obtain ⟨Y, p, K, old, hcover, hKc, hKcr, P, _, hwhole, hlink, hbridge, hsub⟩ := hcov
    let := K.finiteDomain
    let := K.nonemptyDomain
    let inc : (↑P.retained) ↪ Y := ⟨Subtype.val, Subtype.val_injective⟩
    have hKc' : K.toTableInstance.Compatible (fun y => A (p y)) := by
      rw [← hA]
      exact hKc
    have hKcr' : K.toTableInstance.Crucial (fun y => A (p y)) (fun y => U (p y)) := by
      rw [← hA]
      exact hKcr
    refine Or.inr ⟨Y, K.finiteVariables, p, K.toTableInstance,
      (IsLabelledExpandedCover.isAlgebraExpandedCover hcover).2, hKc', hKcr',
      ↑P.retained, inferInstance, inc, P.toInstance, ?_, hlink, ?_, hsub⟩
    · intro T ht
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp ht
      obtain ⟨c, hcm, hc⟩ := projection_table_origin P k
      change copyTable inc (fun _ => rfl) (P.toInstance.table k) ∈ K.constraints
      have hh := renameTable_eq_of_exactCopy (p := inc) (occurrence_exactCopy c (hwhole c hcm))
      rw [← hc]
      exact hh.symm ▸ (List.mem_iff_get.mpr ⟨c.parent, rfl⟩ :
        K.table c.parent ∈ K.constraints)
    · rw [← hA]
      exact hbridge


open private TableInstance.supported_rectangular from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CommonPinLinearBridges

private theorem supported_exactCopy {X : Type v} {D : X → Type u} (I : TableInstance D)
    (k : (supportedProjection I).toInstance.Index) :
    Table.ExactCopy (fun x : (supportedProjection I).retained => x.val) (I.table
      ((TableInstance.supportedIndexEquiv I).symm k)) ((supportedProjection I).toInstance.table k) := by
  obtain ⟨k, rfl⟩ := (TableInstance.supportedIndexEquiv I).surjective k
  rw [Equiv.symm_apply_apply, TableInstance.supported_table k]
  exact occurrence_exactCopy (supportedOccurrence I k)
    (supported_whole I _ (List.mem_ofFn.mpr ⟨k, rfl⟩))

private theorem embeddedWholeWitness {X Y : Type v} {D : X → Type u}
    [Finite Y] [∀ x, Nonempty (D x)] {n : ℕ} (f : DomainOperations D n)
    {J : TableInstance D} (e : Y ↪ X) (H : TableInstance (fun y => D (e y)))
    (he : NonsubdirectCoverFromBlockFamilySpec.IsSubinstance J e H)
    (hused : ∀ y, H.Used y) (hlink : H.Linked)
    (hb : H.BridgeConnected (fun y => domainAlgebras f (e y)))
    (hn : ¬ H.SubdirectSolutions) :
    linkedBridgeSubinstance J f := by
  classical
  let := Fintype.ofFinite Y
  let V := Finset.univ.map e
  let r : Y ↪ V :=
    ⟨fun y => ⟨e y, Finset.mem_map.mpr ⟨y, Finset.mem_univ _, rfl⟩⟩,
      fun _ _ h => e.injective (congrArg Subtype.val h)⟩
  have hsurj : Function.Surjective r := by
    rintro ⟨x, hx⟩
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact ⟨y, rfl⟩
  have hparent (k : H.Index) : ∃ j, J.table j =
      copyTable (p := e) (q := id) e (fun _ => rfl) (H.table k) :=
    List.mem_iff_get.mp (he _ (List.mem_iff_get.mpr ⟨k, rfl⟩))
  choose l hl using hparent
  have hcopy (k : H.Index) : Table.ExactCopy e (J.table (l k)) (H.table k) := by
    rw [hl k]
    exact renameTable_exactCopy e (H.table k)
  let o (k : H.Index) : J.ProjectedOccurrence V :=
    ⟨l k, (H.table k).scope.map r, fun i => by
      obtain ⟨y, hy, hey⟩ := Finset.mem_map.mp i.property
      have hh := (hcopy k).choose ⟨y, hy⟩
      exact (congrArg Subtype.val hey) ▸ hh⟩
  let P : J.ProjectionInstance := ⟨V, List.ofFn o⟩
  have hwhole (k : H.Index) : ∀ x ∈ (J.table (l k)).scope,
      ∃ i : (o k).scope, i.val.val = x := by
    intro x hx
    obtain ⟨j, hj⟩ := (WholeTable.scopeMap (hcopy k)).surjective ⟨x, hx⟩
    exact ⟨⟨r j.val, Finset.mem_map.mpr ⟨j.val, j.property, rfl⟩⟩, congrArg Subtype.val hj⟩
  have hrows (k : H.Index) (a : ScopeTuple (fun x : V => D x.val) (o k).scope) :
      a ∈ (o k).table.rows ↔
        (fun j : (H.table k).scope => a ⟨r j.val, Finset.mem_map.mpr ⟨j.val, j.property, rfl⟩⟩) ∈
          (H.table k).rows := by
    let b (j : (H.table k).scope) : (o k).scope :=
      ⟨r j.val, Finset.mem_map.mpr ⟨j.val, j.property, rfl⟩⟩
    have hbs : Function.Surjective b := by
      rintro ⟨j, hj⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      exact ⟨⟨i, hi⟩, rfl⟩
    have heq (s : ScopeTuple D (J.table (l k)).scope) (i : (H.table k).scope) :
        WholeTable.rowMap (hcopy k) s i = s ⟨(b i).val.val, (o k).included (b i)⟩ := rfl
    change (∃ s ∈ (J.table (l k)).rows, ∀ i : (o k).scope,
      s ⟨i.val.val, (o k).included i⟩ = a i) ↔ (fun j => a (b j)) ∈ (H.table k).rows
    constructor
    · rintro ⟨s, hs, hsa⟩
      have hsa' : WholeTable.rowMap (hcopy k) s = fun j => a (b j) :=
        funext fun j => (heq s j).trans (hsa (b j))
      rw [← hsa']
      exact (WholeTable.rowMap_mem (hcopy k) s).mpr hs
    · intro ha
      obtain ⟨s, hs⟩ := (WholeTable.rowMap (hcopy k)).surjective (fun j => a (b j))
      refine ⟨s, (WholeTable.rowMap_mem (hcopy k) s).mp (hs.symm ▸ ha), ?_⟩
      intro i
      obtain ⟨j, rfl⟩ := hbs i
      exact (heq s j).symm.trans (congrFun hs j)
  let ei : H.Index ≃ P.toInstance.Index :=
    finCongr (by simp [P, TableInstance.ProjectionInstance.toInstanceSpec])
  have htab (k : H.Index) : P.toInstance.table (ei k) = (o k).table := by
    simp [TableInstance.table, ei, P, TableInstance.ProjectionInstance.toInstanceSpec, finCongr]
  have hExact (k : H.Index) : Table.ExactCopy r (P.toInstance.table (ei k)) (H.table k) := by
    rw [htab]
    have hT : (o k).table = copyTable (D := fun x : V => D x.val) (p := r) (q := id) r (fun _ => rfl) (H.table k) := by
      change Table.mk ((H.table k).scope.map r) (o k).table.rows =
        Table.mk ((H.table k).scope.map r) _
      congr 1
      exact Set.ext (hrows k)
    rw [hT]
    exact renameTable_exactCopy (D := fun x : V => D x.val) r (H.table k)
  refine ⟨P, ?_, ?_, WholeInstance.linked_parent (p := r) (I := P.toInstance) ei hExact hsurj hlink,
    WholeInstance.bridgeConnected_parent (p := r) (I := P.toInstance) ei hExact
      (fun x : V => domainAlgebras f x.val) hb,
    fun hs => hn (WholeInstance.subdirect_copy (p := r) (I := P.toInstance) ei hExact hs)⟩
  · intro x
    obtain ⟨y, rfl⟩ := hsurj x
    obtain ⟨k, hk⟩ := hused y
    exact ⟨o k, List.mem_ofFn.mpr ⟨k, rfl⟩, Finset.mem_map.mpr ⟨y, hk, rfl⟩⟩
  · intro c hc
    change c ∈ List.ofFn o at hc
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hc
    exact hwhole k

open private copy_comp from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.NonsubdirectCoverFromBlockFamily

private theorem embeddedWitness {X Y : Type v} {D : X → Type u}
    [Finite Y] [∀ x, Nonempty (D x)] {n : ℕ} (f : DomainOperations D n)
    {J : TableInstance D} (e : Y ↪ X) (H : TableInstance (fun y => D (e y)))
    (he : NonsubdirectCoverFromBlockFamilySpec.IsSubinstance J e H)
    (hscope : ∀ k : J.Index, (J.table k).scope.Nonempty)
    (hlink : H.Linked)
    (hb : H.BridgeConnected (fun y => domainAlgebras f (e y)))
    (hn : ¬ H.SubdirectSolutions) :
    linkedBridgeSubinstance J f := by
  let P := supportedProjection H
  let inc : (↑P.retained) ↪ Y := ⟨Subtype.val, Subtype.val_injective⟩
  let t := (TableInstance.supportedIndexEquiv H).symm
  have hc (k) : Table.ExactCopy inc (H.table (t k)) (P.toInstance.table k) :=
    supported_exactCopy H k
  have hne : ∃ y, H.Used y := by
    obtain ⟨k⟩ := hb.2.nonempty
    have ht := he (H.table k) (List.mem_iff_get.mpr ⟨k, rfl⟩)
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp ht
    obtain ⟨y, hy⟩ := hscope j
    have hjs : (J.table j).scope = (H.table k).scope.map e :=
      congrArg (fun T : Table D => T.scope) hj
    have hy' : y ∈ (H.table k).scope.map e := hjs ▸ hy
    obtain ⟨z, hz, _⟩ := Finset.mem_map.mp hy'
    exact ⟨z, k, hz⟩
  refine embeddedWholeWitness f (inc.trans e) P.toInstance ?_
    (TableInstance.supported_used (I := H)) (WholeInstance.linked_copy (p := inc) (I := H) t hc hlink)
    (WholeInstance.bridgeConnected_copy (p := inc) (I := H) t hc (fun y => domainAlgebras f (e y)) ?_ hb)
    (fun hs => hn (TableInstance.supported_subdirect_imp hne hs))
  · intro T ht
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp ht
    have hT := renameTable_eq_of_exactCopy (p := inc) (hc k)
    have h := copy_comp inc e (P.toInstance.table k) (fun _ => inferInstance)
    change copyTable (inc.trans e) (fun _ => rfl) (P.toInstance.table k) ∈ J.constraints
    change copyTable (D := D) (p := inc.trans e) (q := id) (inc.trans e) (fun _ => rfl) (P.toInstance.table k) =
      copyTable (D := D) (p := e) (q := id) e (fun _ => rfl)
        (copyTable (D := fun y : Y => D (e y)) (p := inc) (q := id) inc (fun _ => rfl) (P.toInstance.table k)) at h
    have h' := h.trans (congrArg (fun T => copyTable (D := D) (p := e) (q := id) e (fun _ => rfl) T) hT)
    exact h'.symm ▸ he _ (List.mem_iff_get.mpr ⟨t k, rfl⟩)
  · intro k
    obtain ⟨k, rfl⟩ := t.symm.surjective k
    exact (TableInstance.supported_table (I := H) k).symm ▸
      TableInstance.supported_rectangular k (hb.1 k).1


private theorem preservation_of_smallerRank {X : Type v} {D : X → Type u} {n : ℕ}
    (I : AmbientTableInstance D) (f : DomainOperations D n) (U : ∀ x, Set (D x))
    (hbelow : structuralBelow.{u, v} (letI := I.finiteVariables; capRank U))
    (hW : specialWNUFamily f)
    (hc : I.toTableInstance.Compatible (domainAlgebras f))
    (hcy : I.toTableInstance.CycleConsistent) (hir : I.toTableInstance.SupportedIncidenceIrreducible)
    (hscope : ∀ k, (I.table k).scope.Nonempty)
    (hU : letI := I.finiteDomain; StrongCaps (domainAlgebras f) () U)
    (hs : (I.toTableInstance.cap U).Solvable)
    (V : ∀ x, Set (D x)) (hV : letI := I.finiteDomain; UniformAbsorption f U V)
    (hVac : I.toTableInstance.ArcConsistentCap V) :
    (I.toTableInstance.cap V).Solvable := by
  classical
  let := I.finiteVariables
  let := I.finiteDomain
  let := I.nonemptyDomain
  let A := domainAlgebras f
  by_cases he : V = U
  · exact he.symm ▸ hs
  obtain ⟨hsub, hVstrong, hweak⟩ := uniformAbsorption_data hU hV
  have hVne (x : X) : (V x).Nonempty := (strong_nonemptySubalgebra (hVstrong x)).2
  by_contra hfail
  obtain ⟨K, _, _, hKc, hdesc, hKcr⟩ :=
    I.toTableInstance.exists_crucial_descendant A V hVne hc hfail
  let K' := withTables I K
  have hcov := hdesc.isExpandedCover
  have hrows := I.toTableInstance.rows_nonempty_of_arcConsistent I.nonemptyDomain hcy.1
    (fun k h => ((Finset.not_nonempty_iff_eq_empty.mpr h) (hscope k)).elim)
  obtain ⟨hKcy, hKir, hKrows⟩ := expandedCover_descendant_preserves_supported_incidence_consistency
    I id (J := I.toTableInstance) K' (by
      intro k
      exact Or.inl ⟨Subtype.val_injective, k, Subtype.property, fun _ hr => hr⟩) hdesc hcy hir hrows
  have hKscope := scope_nonempty_of_crucial_rows_nonempty hKcr hKrows
  have hKac := TableInstance.arcConsistentCap_of_descendant V hdesc hVac
  obtain ⟨_, hlin | hcover⟩ :=
    hbelow K' f V hKc hKcy hKir hKscope hVstrong hKac hKcr (cap_rank_lt hsub he)
  · obtain ⟨_, hl, hsd⟩ := hlin
    obtain ⟨k⟩ := hKcr.1
    have hKs := expandedCover_lift_cap_solution U hcov hs
    exact AbsorptionExcludesLinearLoss.noCrucialLinearTable K A U V hKc hsd hU
      ((K.cap_solvable_iff U).mp hKs) hweak k (hl k) (hKcr.2 k)
  · obtain ⟨Y, p, J, old, hcovJ, hJc, hJcr, hP⟩ := hcover
    let := J.finiteVariables
    let := J.finiteDomain
    let := J.nonemptyDomain
    have hcovJ := (IsLabelledExpandedCover.isAlgebraExpandedCover hcovJ).2
    have hJcy := expandedCover_cycleConsistent I.nonemptyDomain hcovJ hKcy
    have hJs := expandedCover_lift_cap_solution U (expandedCover_trans hcov hcovJ) hs
    have hV' : UniformAbsorption (fun y => f (p y)) (fun y => U (p y)) (fun y => V (p y)) :=
      hV.imp (fun h y => h (p y)) (fun h y => h (p y))
    exact projection_obstruction ⟨hW.1, fun y => hW.2 (p y)⟩ hJc hJcy hJcr hV' hP hJs

private abbrev PreservationAtRank.{a, b} (r : ℕ) : Prop :=
  ∀ {X : Type b} {D : X → Type a} {n : ℕ} (I : AmbientTableInstance D),
    letI := I.finiteVariables
    letI := I.finiteDomain
    ∀ (f : DomainOperations D n) (U : ∀ x, Set (D x)),
      capRank U = r → specialWNUFamily f →
      I.toTableInstance.Compatible (domainAlgebras f) →
      I.toTableInstance.CycleConsistent → I.toTableInstance.SupportedIncidenceIrreducible →
      (∀ k, (I.table k).scope.Nonempty) → StrongCaps (domainAlgebras f) () U →
      I.toTableInstance.ArcConsistentCap U →
      (I.toTableInstance.cap U).Solvable →
      ∀ V : ∀ x, Set (D x), UniformAbsorption f U V → I.toTableInstance.ArcConsistentCap V →
        (I.toTableInstance.cap V).Solvable

private theorem structure_of_absorbing_descent {X : Type v} {D : X → Type u} {n : ℕ}
    (I : AmbientTableInstance D) (f : DomainOperations D n) (U : ∀ x, Set (D x))
    (hbelow : structuralBelow.{u, v} (letI := I.finiteVariables; capRank U))
    (hpres : PreservationAtRank.{u, v} (letI := I.finiteVariables; capRank U))
    (hW : specialWNUFamily f)
    (hc : I.toTableInstance.Compatible (domainAlgebras f))
    (hcy : I.toTableInstance.CycleConsistent) (hir : I.toTableInstance.SupportedIncidenceIrreducible)
    (hscope : ∀ k, (I.table k).scope.Nonempty)
    (hU : letI := I.finiteDomain; StrongCaps (domainAlgebras f) () U)
    (hUa : I.toTableInstance.ArcConsistentCap U)
    (hcr : letI := I.finiteDomain; I.toTableInstance.Crucial (domainAlgebras f) U)
    (V : ∀ x, Set (D x)) (hV : letI := I.finiteDomain; UniformAbsorption f U V)
    (hVa : I.toTableInstance.ArcConsistentCap V) (hne : V ≠ U) :
    (letI := I.finiteDomain; structuralConclusion I.toTableInstance f U) := by
  classical
  let := I.finiteVariables
  let := I.finiteDomain
  let := I.nonemptyDomain
  let A := domainAlgebras f
  let K := I.toTableInstance
  obtain ⟨hsub, hVstrong, _⟩ := uniformAbsorption_data hU hV
  have hrows := K.rows_nonempty_of_arcConsistent I.nonemptyDomain hcy.1
    (fun k h => ((Finset.not_nonempty_iff_eq_empty.mpr h) (hscope k)).elim)
  have hVcr : K.Crucial A V := by
    refine crucial_of_restoration hcr (fun h => (hcr.2 hcr.1.some).1 (cap_solvable_mono hsub h)) ?_
    intro k
    let L := K.replaceByWeakenings A k
    have hdesc := replacement_descendant A K k
    have hLc := replacement_compatible A K hc k
    have hi : IsExpandedCover K id K := by
      intro j
      exact Or.inl ⟨Subtype.val_injective, j, Subtype.property, fun _ hr => hr⟩
    obtain ⟨_, _, hLrows⟩ :=
      expandedCover_descendant_preserves_supported_incidence_consistency
        I id (withTables I L) hi hdesc hcy hir hrows
    obtain ⟨hnd, hsol⟩ := L.omitNullary_descendant (fun j _ => hLrows j)
    have cap_iff (W : ∀ x, Set (D x)) : (L.omitNullary.cap W).Solvable ↔ (L.cap W).Solvable := by
      rw [L.omitNullary.cap_solvable_iff, L.cap_solvable_iff, hsol]
    let J := withTables I L.omitNullary
    obtain ⟨hJcy, hJir, _⟩ := expandedCover_descendant_preserves_supported_incidence_consistency
      I id J hdesc.isExpandedCover hnd hcy hir hrows
    have hJscope (j : J.toTableInstance.Index) : (J.table j).scope.Nonempty := by
      have hj : J.table j ∈ L.constraints.filter (fun T => decide T.scope.Nonempty) :=
        List.mem_iff_get.mpr ⟨j, rfl⟩
      exact of_decide_eq_true (List.mem_filter.mp hj).2
    exact (cap_iff V).mp <| hpres J f U rfl hW (omitNullary_compatible hLc) hJcy hJir
      hJscope hU (TableInstance.arcConsistentCap_of_descendant U hnd
        (TableInstance.arcConsistentCap_of_descendant U hdesc hUa))
      ((cap_iff U).mpr (hcr.2 k).2.1) V hV
      (TableInstance.arcConsistentCap_of_descendant V hnd
        (TableInstance.arcConsistentCap_of_descendant V hdesc hVa))
  obtain ⟨hrect, hlin | hcover⟩ :=
    hbelow I f V hc hcy hir hscope hVstrong hVa hVcr (cap_rank_lt hsub hne)
  · exact ⟨hrect, Or.inl hlin⟩
  · obtain ⟨Y, p, J, old, hcov, hJc, hJcr, hP⟩ := hcover
    let := J.finiteVariables
    let := J.finiteDomain
    let := J.nonemptyDomain
    have hJcy := expandedCover_cycleConsistent I.nonemptyDomain (IsLabelledExpandedCover.isAlgebraExpandedCover hcov).2 hcy
    have hV' : UniformAbsorption (fun y => f (p y)) (fun y => U (p y)) (fun y => V (p y)) :=
      hV.imp (fun h y => h (p y)) (fun h y => h (p y))
    have hfail := projection_obstruction ⟨hW.1, fun y => hW.2 (p y)⟩ hJc hJcy hJcr hV' hP
    refine ⟨hrect, Or.inr ⟨Y, p, J, old, hcov, hJc, ?_, hP⟩⟩
    exact crucial_of_restoration hJcr hfail (fun j =>
      cap_solvable_mono (fun y => hsub (p y)) (hJcr.2 j).2.1)


/-- Assemble the three block-closure branches after restricting to the used support. -/
private theorem dividing_on_support
    (linearFamily : LinearBlockFamilyTransportSpec.linearBlockFamilyTransport.{u, v})
    {X : Type v} {D : X → Type u} [Finite X] [∀ x, Finite (D x)] [∀ x, Nonempty (D x)]
    {n : ℕ} {f : DomainOperations D n} {I : TableInstance D} {U : ∀ x, Set (D x)}
    (hbelow : structuralBelow.{u, v} (capRank U))
    (hW : specialWNUFamily f) (hc : I.Compatible (domainAlgebras f))
    (hcy : I.CycleConsistent) (hir : I.SupportedIncidenceIrreducible)
    (hscope : ∀ k, (I.table k).scope.Nonempty) (hused : ∀ x, I.Used x)
    (hcon : I.IncidenceConnected) (hU : StrongCaps (domainAlgebras f) () U)
    (hUa : I.ArcConsistentCap U) (hcr : I.Crucial (domainAlgebras f) U)
    (hrect : ∀ k, (I.table k).Rectangular ∧ ∀ i : (I.table k).scope,
      ∃ θ, (I.table k).IsRowCongruence (domainAlgebras f) i θ ∧ Bridges.IsIrreducible θ)
    (z : X) (σ : Congruence (domainAlgebras f z)) (t : DividingType) (C : Set (D z))
    (ht : t = .PC ∨ t = .L) (hstep : dividingStep () t σ C (U z)) :
    structuralConclusion I f U := by
  classical
  let A := domainAlgebras f
  have hr k := (hrect k).1
  have hU' x := (strong_nonemptySubalgebra (hU x)).2
  by_cases hLive : Nonempty (DeficientBlockWeakeningsSpec.LiveBlock I U σ)
  · obtain ⟨K₀, hperm, F, hF⟩ := deficientBlockWeakeningFamily A I U z σ t C hc hcr hstep hLive
    by_cases hf : ∀ K ∈ F, K.toInstance.BridgeConnected A ∧
        K.toInstance.LinearType A ∧ K.toInstance.SubdirectSolutions
    · have hclosure := TopicsUA.CSP.blockArcClosures A I U z σ t C hc hcy hscope
        hused hcon hUa hU hstep
      have hs (b : DeficientBlockWeakeningsSpec.LiveBlock I U σ) :
          StrongCaps A () (blockClosure I U σ b.val) ∧
          I.ArcConsistentCap (blockClosure I U σ b.val) ∧
          totalSize (blockClosure I U σ b.val) < totalSize U := by
        obtain ⟨_, hgreat, hx | ⟨hstr, hlt⟩⟩ := hclosure.2 b.val
        · exact ((b.property z).ne_empty (hx z)).elim
        · exact ⟨fun x => (hstr x).2.2, hgreat.1.2, hlt⟩
      obtain ⟨L, hL⟩ := simultaneousBlockTrees A I U z σ hcy.1 hUa
      exact linearAlternative hc hr (linearFamily f I U z σ t C hW hc hcy hscope (hused z)
        hcon hir hcr hU hUa ht hstep hrect hLive hs L hL K₀ hperm F hF hf)
    · push Not at hf
      obtain ⟨K, hKF, hbad⟩ := hf
      have hBelow : StructuralAlternativeBelow.{u, v} n (totalSize U) :=
        structuralAlternativeBelow_of_structuralBelow hbelow
      obtain ⟨Y, hY, p, J, hcov, hJc, hJcr, Z, hZ, e, H, hH, hlink, hbridge, hsub⟩ :=
        nonsubdirectCoverFromBlockFamily A I U z σ t C hW.2 hU' hc hcy hir hscope hused
          hcon hUa hU hcr hstep hBelow K₀ F hF K hKF (fun h => hbad h.1 h.2.1 h.2.2)
      let := hY
      let := hZ
      let J' : AmbientTableInstance (fun y => D (p y)) :=
        ⟨J, inferInstance, inferInstance, inferInstance⟩
      have hrows k : (I.table k).rows.Nonempty := I.rows_nonempty_of_arcConsistent
        (fun _ => inferInstance) hcy.1 (fun j h => ((Finset.not_nonempty_iff_eq_empty.mpr h) (hscope j)).elim) k
      have hJrows (k : J.Index) : (J.table k).rows.Nonempty := by
        rcases hcov k with ⟨_, j, _, hrows'⟩ | ⟨_, hdiag⟩
        · obtain ⟨r, hr⟩ := hrows j
          exact ⟨_, hrows' r hr⟩
        · exact ⟨_, hdiag (fun x => (inferInstance : Nonempty (D x)).some)⟩
      exact ⟨hr, Or.inr ⟨Y, p, J', (fun _ => none), labelCover hcov hJc, hJc, hJcr,
        embeddedWitness (fun y => f (p y)) e H hH
          (scope_nonempty_of_crucial_rows_nonempty hJcr hJrows) hlink hbridge hsub⟩⟩
  · have hEmpty (b : BlockClosureTreesSpec.Block U σ) :
        ¬ ∀ x, (blockClosure I U σ b x).Nonempty := fun h => hLive ⟨⟨b, h⟩⟩
    exact linearAlternative hc hr (ObstructionWhenEveryClosureEmpty.emptyBlockClosures
      I A U hc hcr hir hcy hscope hU hUa hr (fun k => (hrect k).2) z σ hstep.1 hEmpty)

private theorem capRank_subtype {X : Type v} {D : X → Type u} [Finite X]
    (V : Finset X) (U : ∀ x, Set (D x)) :
    capRank (fun x : V => U x.val) ≤ capRank U := by
  classical
  let := Fintype.ofFinite X
  unfold capRank
  rw [show Fintype.ofFinite (↑V) = (inferInstance : Fintype ↥V) from Subsingleton.elim _ _]
  rw [← Finset.sum_subtype V (fun x => (Iff.rfl : x ∈ V ↔ x ∈ V))
    (fun x => Nat.card (U x))]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ V)

private theorem dividing_structure
    (linearFamily : LinearBlockFamilyTransportSpec.linearBlockFamilyTransport.{u, v})
    {X : Type v} {D : X → Type u} {n : ℕ}
    (I : AmbientTableInstance D) (f : DomainOperations D n) (U : ∀ x, Set (D x))
    (hbelow : structuralBelow.{u, v} (letI := I.finiteVariables; capRank U))
    (hW : specialWNUFamily f)
    (hc : I.toTableInstance.Compatible (domainAlgebras f))
    (hcy : I.toTableInstance.CycleConsistent) (hir : I.toTableInstance.SupportedIncidenceIrreducible)
    (hscope : ∀ k, (I.table k).scope.Nonempty)
    (hU : letI := I.finiteDomain; StrongCaps (domainAlgebras f) () U)
    (hUa : I.toTableInstance.ArcConsistentCap U)
    (hcr : letI := I.finiteDomain; I.toTableInstance.Crucial (domainAlgebras f) U)
    (hfree : letI := I.finiteDomain; ∀ x (h : IsSubuniverse (domainAlgebras f x) (U x)),
      CentersSpec.noProperBinaryAbsorber h.algebra ∧ CentersSpec.noProperCenter h.algebra ())
    (z : X) (hz : I.toTableInstance.Used z) (σ : Congruence (domainAlgebras f z))
    (t : DividingType) (C : Set (D z)) (ht : t = .PC ∨ t = .L)
    (hstep : letI := I.finiteDomain; dividingStep () t σ C (U z)) :
    (letI := I.finiteDomain; structuralConclusion I.toTableInstance f U) := by
  classical
  let := I.finiteVariables
  let := I.finiteDomain
  let := I.nonemptyDomain
  let A := domainAlgebras f
  let K := I.toTableInstance
  have hrect := crucialRectangularityAtRank I f U hc hcy hir hscope hU hUa hcr hfree
    ⟨z, σ, C, hstep.1, hstep.1.2.1, hstep.2.2⟩ hbelow
  let P := supportedProjection K
  let p : (↑P.retained) ↪ X := ⟨Subtype.val, Subtype.val_injective⟩
  let J := P.toInstance
  let J' : AmbientTableInstance (fun y => D (p y)) := ⟨J, inferInstance, inferInstance, inferInstance⟩
  let e := (TableInstance.supportedIndexEquiv K).symm
  have hcopies (k) : Table.ExactCopy p (K.table (e k)) (J.table k) :=
    supported_exactCopy K k
  have hcov := WholeInstance.expandedCover (p := p) (I := K) e hcopies
  have hJc : J.Compatible (domainAlgebras fun y => f (p y)) := fun k =>
    WholeTable.compatible (hcopies k) A (hc _)
  have hrows := K.rows_nonempty_of_arcConsistent I.nonemptyDomain hcy.1
    (fun j h => ((Finset.not_nonempty_iff_eq_empty.mpr h) (hscope j)).elim)
  obtain ⟨hJcy, hJir⟩ := TableInstance.expandedCover_preserves_supported_incidence_consistency
    I p J' hcov hcy hir hrows
  have hJscope (k : J.Index) : (J.table k).scope.Nonempty := by
    obtain ⟨x, hx⟩ := hscope (e k)
    obtain ⟨i, _⟩ := (WholeTable.scopeMap (hcopies k)).surjective ⟨x, hx⟩
    exact ⟨i.val, i.property⟩
  have hJcr := WholeInstance.crucial_copy (p := p) (I := K) e hcopies A U
    (fun x => (strong_nonemptySubalgebra (hU x)).2) hcr
  have hJac : J.ArcConsistentCap (fun y => U (p y)) := by
    -- The cap operation keeps the occurrence list in the same order.
    let eI : (K.cap U).Index ≃ K.Index := finCongr (List.length_map ..)
    let eJ : (J.cap (fun y => U (p y))).Index ≃ J.Index := finCongr (List.length_map ..)
    intro k
    have hI (l : (K.cap U).Index) : (K.cap U).table l = (K.table (eI l)).cap U := by
      simp [TableInstance.table, TableInstance.capSpec, Table.cap, eI, finCongr]
      rfl
    have hJ (k : (J.cap (fun y => U (p y))).Index) :
        (J.cap (fun y => U (p y))).table k = (J.table (eJ k)).cap (fun y => U (p y)) := by
      simp [TableInstance.table, TableInstance.capSpec, Table.cap, eJ, finCongr]
      rfl
    have ha := hUa (eI.symm (e (eJ k)))
    change ((K.cap U).table _).Subdirect at ha
    rw [hI, Equiv.apply_symm_apply] at ha
    change ((J.cap (fun y => U (p y))).table k).Subdirect
    rw [hJ]
    exact WholeTable.cap_subdirect (hcopies (eJ k)) U ha
  have hJrect (k : J.Index) : (J.table k).Rectangular ∧
      ∀ i : (J.table k).scope,
        ∃ θ, (J.table k).IsRowCongruence (domainAlgebras fun y => f (p y)) i θ ∧
          Bridges.IsIrreducible θ := by
    refine ⟨?_, ?_⟩
    · obtain ⟨l, rfl⟩ := e.symm.surjective k
      exact (TableInstance.supported_table (I := K) l).symm ▸
        TableInstance.supported_rectangular l (hrect l).1
    · intro i
      obtain ⟨θ, hθ, hIr⟩ := (hrect (e k)).2 (WholeTable.scopeMap (hcopies k) i)
      exact ⟨θ, fun a b => (hθ a b).trans (WholeTable.sameColumn_iff (hcopies k) i a b).symm, hIr⟩
  have hRank : structuralBelow.{u, v} (capRank (fun y : P.retained => U (p y))) := by
    intro Y E m B g W hBc hBcy hBir hBs hBW hBac hBcr hlt
    exact hbelow B g W hBc hBcy hBir hBs hBW hBac hBcr
      (lt_of_lt_of_le hlt (capRank_subtype P.retained U))
  let z' : P.retained := ⟨z, (TableInstance.mem_usedVariables z).mpr hz⟩
  have hs : structuralConclusion J (fun y => f (p y)) (fun y => U (p y)) :=
    dividing_on_support linearFamily hRank ⟨hW.1, fun y => hW.2 (p y)⟩ hJc hJcy hJir
      hJscope (TableInstance.supported_used (I := K))
      (TableInstance.supported_incidenceConnected (TableInstance.crucial_incidenceConnected hcr))
      (fun y => hU (p y)) hJac hJcr hJrect z' σ t C ht hstep
  refine ⟨fun k => (hrect k).1, ?_⟩
  rcases hs.2 with hlin | hcover
  · exact Or.inl ⟨WholeInstance.bridgeConnected_parent (p := p) (I := K) e hcopies A hlin.1,
      WholeInstance.linear_parent (p := p) (I := K) e hcopies A (fun k => (hrect k).1) hlin.2.1,
      TableInstance.supported_subdirect_imp ⟨z, hz⟩ hlin.2.2⟩
  · obtain ⟨Y, q, H, old, hH, hHc, hHcr, hP⟩ := hcover
    let r : Y → X := p ∘ q
    have hcovH := expandedCover_trans hcov (IsLabelledExpandedCover.isAlgebraExpandedCover hH).2
    exact Or.inr ⟨Y, r, H, fun _ => none, labelCover hcovH hHc, hHc, hHcr, hP⟩


private theorem exists_used_nonsingleton {X : Type v} {D : X → Type u} {n : ℕ}
    [∀ x, Finite (D x)] {f : DomainOperations D n} {I : TableInstance D} {U : ∀ x, Set (D x)}
    (hscope : ∀ k, (I.table k).scope.Nonempty) (hU : StrongCaps (domainAlgebras f) () U)
    (hUa : I.ArcConsistentCap U) (hcr : I.Crucial (domainAlgebras f) U) :
    ∃ z, I.Used z ∧ Nontrivial (U z) := by
  classical
  by_contra! h
  let a (x : X) : U x :=
    ⟨(strong_nonemptySubalgebra (hU x)).2.choose, (strong_nonemptySubalgebra (hU x)).2.choose_spec⟩
  apply (hcr.2 hcr.1.some).1
  refine (I.cap_solvable_iff U).mpr ⟨fun x => (a x).val, ?_, fun x => (a x).property⟩
  intro k
  let e : (I.cap U).Index ≃ I.Index := finCongr (List.length_map ..)
  have htab (l : (I.cap U).Index) : (I.cap U).table l = (I.table (e l)).cap U := by
    simp [TableInstance.table, TableInstance.capSpec, Table.cap, e, finCongr]
    rfl
  have hs := hUa (e.symm k)
  change ((I.cap U).table _).Subdirect at hs
  rw [htab, Equiv.apply_symm_apply] at hs
  obtain ⟨x, hx⟩ := hscope k
  obtain ⟨r, hr, _⟩ := ((I.table k).cap U).subdirect_iff.mp hs ⟨x, hx⟩ (a x)
  have he : (fun i : (I.table k).scope => (a i.val).val) =
      fun i : (I.table k).scope => (r i).val := by
    funext i
    let : Subsingleton (U i.val) := h i.val ⟨k, i.property⟩
    exact congrArg Subtype.val (Subsingleton.elim _ _)
  change (fun i : (I.table k).scope => (a i.val).val) ∈ (I.table k).rows
  rw [he]
  exact hr

open private Strong.subtype_image_proper from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.ExistenceOfDividingStep

private theorem no_restrictions_of_no_step {X : Type v} {D : X → Type u}
    [∀ x, Finite (D x)] {n : ℕ} (A : ∀ x, UniversalAlgebra.Algebra (OperationIdentitiesSpec.signature n) (D x))
    (U : ∀ x, Set (D x)) (hU : StrongCaps A () U)
    (hn : ¬ ∃ x B, baStep (A x) () B (U x) ∨ centerStep (A x) () B (U x)) :
    ∀ x (h : IsSubuniverse (A x) (U x)),
      CentersSpec.noProperBinaryAbsorber h.algebra ∧ CentersSpec.noProperCenter h.algebra () := by
  intro x hx
  have hA := (hU x).some.ambient
  constructor
  · intro L hL
    by_contra hproper
    let B := Subtype.val '' L
    have hB : properSubalgebra (A x) B (U x) :=
      Strong.subtype_image_proper hx hL.1 hL.2.1 hproper
    apply hn
    refine ⟨x, B, Or.inl ⟨hA, hB, hx, hB.2.le, ?_⟩⟩
    change CentersSpec.binaryAbsorber hx.algebra (Subtype.val ⁻¹' (Subtype.val '' L))
    simpa only [Set.preimage_image_eq L Subtype.val_injective] using hL
  · intro L hL hne
    by_contra hproper
    have hclosed : IsSubuniverse hx.algebra L := by
      obtain ⟨_, _, _, _, _, N, R, hw, _, hR, _, rfl⟩ := hL
      apply fullRows_isSubuniverse (N := N) _ hR
      intro s
      cases s
      exact hw.1.2.1
    let B := Subtype.val '' L
    have hB : properSubalgebra (A x) B (U x) :=
      Strong.subtype_image_proper hx hclosed hne hproper
    apply hn
    refine ⟨x, B, Or.inr ⟨hA, hB, hx, hB.2.le, ?_⟩⟩
    change CentersSpec.center hx.algebra () (Subtype.val ⁻¹' (Subtype.val '' L))
    simpa only [Set.preimage_image_eq L Subtype.val_injective] using hL

private abbrev StructureAtRank.{a, b} (r : ℕ) : Prop :=
  ∀ {X : Type b} {D : X → Type a} {n : ℕ} (I : AmbientTableInstance D),
    letI := I.finiteVariables
    letI := I.finiteDomain
    ∀ (f : DomainOperations D n) (U : ∀ x, Set (D x)),
      capRank U = r →
      I.toTableInstance.Compatible (domainAlgebras f) →
      I.toTableInstance.CycleConsistent → I.toTableInstance.SupportedIncidenceIrreducible →
      (∀ k, (I.table k).scope.Nonempty) → StrongCaps (domainAlgebras f) () U →
      I.toTableInstance.ArcConsistentCap U →
      I.toTableInstance.Crucial (domainAlgebras f) U → structuralConclusion I.toTableInstance f U

/-- At each rank, establish preservation before using it for the structural conclusion. -/
private theorem joint_rank_induction
    (linearFamily : LinearBlockFamilyTransportSpec.linearBlockFamilyTransport.{u, v})
    (r : ℕ) : PreservationAtRank.{u, v} r ∧ StructureAtRank.{u, v} r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    have hbelow : structuralBelow.{u, v} r := by
      intro X D n I f U hc hcy hir hscope hU hUa hcr hlt
      exact (ih _ hlt).2 I f U rfl hc hcy hir hscope hU hUa hcr
    have hpres : PreservationAtRank.{u, v} r := by
      intro X D n I f U hr hW hc hcy hir hscope hU _ hs V hV hVac
      exact preservation_of_smallerRank I f U (hr.symm ▸ hbelow)
        hW hc hcy hir hscope hU hs V hV hVac
    refine ⟨hpres, ?_⟩
    intro X D n I f U hr hc hcy hir hscope hU hUa hcr
    let := I.finiteVariables
    let := I.finiteDomain
    let := I.nonemptyDomain
    let A := domainAlgebras f
    let K := I.toTableInstance
    obtain ⟨z, hused, hn⟩ := exists_used_nonsingleton hscope hU hUa hcr
    have hW : specialWNUFamily f :=
      ⟨(hU z).some.ambient.2.1.1, fun x => (hU x).some.ambient.2⟩
    have hbelow' : structuralBelow.{u, v} (capRank U) := hr.symm ▸ hbelow
    have hpres' : PreservationAtRank.{u, v} (capRank U) := hr.symm ▸ hpres
    by_cases hex : ∃ x B, baStep (A x) () B (U x) ∨ centerStep (A x) () B (U x)
    · have step_exists : ∃ (x : X) (B : Set (D x)) (T : StepType (A x)),
          (T = .BA ∨ T = .C) ∧ isStep () T B (U x) := by
        obtain ⟨x, B, hB | hB⟩ := hex
        · exact ⟨x, B, .BA, Or.inl rfl, hB⟩
        · exact ⟨x, B, .C, Or.inr rfl, hB⟩
      obtain ⟨x, B, T, hT, hStep⟩ := step_exists
      obtain ⟨V, hVa, _, _, hpin, hba, hc', _⟩ := propagateSingleCap A K U x B T hc hcy hU hUa
        (hT.imp id Or.inl) hStep
      have hV : UniformAbsorption f U V :=
        hT.elim (fun h => Or.inl (hba h).1) (fun h => Or.inr (hc' h))
      have hvne : V ≠ U := by
        intro h
        exact (Strong.IsStep.properSubalgebra hStep).2.not_ge (h ▸ hpin)
      exact structure_of_absorbing_descent I f U hbelow' hpres' hW hc hcy hir hscope hU hUa hcr
        V hV hVa hvne
    · obtain ⟨C, hBA | hC | ⟨σ, hPC | hL⟩⟩ := Strong.exists_properStrongStep (hU z) hn
      · exact (hex ⟨z, C, Or.inl hBA⟩).elim
      · exact (hex ⟨z, C, Or.inr hC⟩).elim
      · exact dividing_structure linearFamily I f U hbelow' hW hc hcy hir hscope hU hUa hcr
          (no_restrictions_of_no_step A U hU hex) z hused σ .PC C (Or.inl rfl) hPC
      · exact dividing_structure linearFamily I f U hbelow' hW hc hcy hir hscope hU hUa hcr
          (no_restrictions_of_no_step A U hU hex) z hused σ .L C (Or.inr rfl) hL

/-- Conditional derivation of V214 with the supported incidence hypothesis. -/
theorem crucialStructureAndPreservationSupported_conditional
    (linearFamily : LinearBlockFamilyTransportSpec.linearBlockFamilyTransport.{u, v}) :
    CrucialStructureAndPreservationSpec.crucialStructureAndPreservationSupported.{u, v} := by
  intro X D n I f U hW hc hcy hir hscope hU hUa
  let := I.finiteVariables
  obtain ⟨hp, hs⟩ := joint_rank_induction linearFamily (capRank U)
  exact ⟨hs I f U rfl hc hcy hir hscope hU hUa, hp I f U rfl hW hc hcy hir hscope hU hUa⟩

/-- Conditional derivation of V214 with the original all-retained incidence test. -/
theorem crucialStructureAndPreservation_conditional
    (linearFamily : LinearBlockFamilyTransportSpec.linearBlockFamilyTransport.{u, v}) :
    CrucialStructureAndPreservationSpec.crucialStructureAndPreservation.{u, v} := by
  intro X D n I f U hW hc hcy hir
  exact crucialStructureAndPreservationSupported_conditional linearFamily I f U hW hc hcy
    (TableInstance.IncidenceIrreducible.supported hir)

end
end TopicsUA.CSP

universe v8_closure_4d7a81cb8aba2716_u0 v8_closure_4d7a81cb8aba2716_u1
theorem _root_.«TopicsUA».«CSP».«crucialStructureAndPreservation» : _root_.«TopicsUA».«CSP».«CrucialStructureAndPreservationSpec».«crucialStructureAndPreservation».{v8_closure_4d7a81cb8aba2716_u0, v8_closure_4d7a81cb8aba2716_u1} :=
  @_root_.«TopicsUA».«CSP».«crucialStructureAndPreservation_conditional».{v8_closure_4d7a81cb8aba2716_u0, v8_closure_4d7a81cb8aba2716_u1} (@_root_.«TopicsUA».«CSP».«linearBlockFamilyTransport».{v8_closure_4d7a81cb8aba2716_u0, v8_closure_4d7a81cb8aba2716_u1})
theorem _root_.«TopicsUA».«CSP».«crucialStructureAndPreservationSupported» : _root_.«TopicsUA».«CSP».«CrucialStructureAndPreservationSpec».«crucialStructureAndPreservationSupported».{v8_closure_4d7a81cb8aba2716_u0, v8_closure_4d7a81cb8aba2716_u1} :=
  @_root_.«TopicsUA».«CSP».«crucialStructureAndPreservationSupported_conditional».{v8_closure_4d7a81cb8aba2716_u0, v8_closure_4d7a81cb8aba2716_u1} (@_root_.«TopicsUA».«CSP».«linearBlockFamilyTransport».{v8_closure_4d7a81cb8aba2716_u0, v8_closure_4d7a81cb8aba2716_u1})
