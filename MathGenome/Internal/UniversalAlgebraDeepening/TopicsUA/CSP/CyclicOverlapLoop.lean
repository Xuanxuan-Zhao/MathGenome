import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Identities.Preservation
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.CyclicOverlapLoop
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CyclicEndpointRelations
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.MinimalAbsorberRectangles
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CompatibleLoop

/-! The overlap digraph step in the proof of the prime-arity cyclic term theorem. -/

namespace TopicsUA.CSP

open UniversalAlgebra SmoothWalks

universe s u v

variable {S : Signature.{s}} {A : Type u} {p n : ℕ}
  {M : Algebra S A} {R : Set (Fin p → A)} [Finite A]

private abbrev Prefix (R : Set (Fin p → A)) (h : n + 1 ≤ p) :=
  cyclicPrefix R (Nat.le_trans (Nat.le_succ n) h)

private def overlap (R : Set (Fin p → A)) (h : n + 1 ≤ p)
    (a b : Prefix R h) : Prop :=
  ∃ c ∈ cyclicPrefix R h, Fin.init c = a.val ∧ Fin.tail c = b.val

omit [Finite A] in
private theorem init_mem {h : n + 1 ≤ p} {c : Fin (n + 1) → A}
    (hc : c ∈ cyclicPrefix R h) : Fin.init c ∈ Prefix R h := by
  obtain ⟨a, ha, hca⟩ := hc
  exact ⟨a, ha, fun i => hca i.castSucc⟩

private theorem suffix_image (hR : IsCyclicObstruction M R) (hn : 0 < n)
    (h : n + 1 ≤ p) :
    Fin.tail '' cyclicPrefix R h = Prefix R h := by
  calc
    Fin.tail '' cyclicPrefix R h =
        (fun (c : Fin (n + 1) → A) (i : Fin n) =>
          c (Fin.castLE (show 1 + n ≤ n + 1 by omega) (Fin.natAdd 1 i))) '' cyclicPrefix R h := by
      congr 1
      funext c i
      exact congrArg c (Fin.ext (Nat.add_comm i.val 1))
    _ = Prefix R h := cyclicPrefix_subblock hR.rotate_mem h (by omega : 1 + n ≤ n + 1) hn

private theorem tail_mem (hR : IsCyclicObstruction M R) (hn : 0 < n)
    {h : n + 1 ≤ p} {c : Fin (n + 1) → A} (hc : c ∈ cyclicPrefix R h) :
    Fin.tail c ∈ Prefix R h := by
  rw [← suffix_image hR hn h]
  exact Set.mem_image_of_mem Fin.tail hc

private abbrev appendEntry {B : Type*} (a : Fin n → B) (b : B) : Fin (n + 1) → B :=
  Fin.snoc a b

private theorem overlap_smooth (hR : IsCyclicObstruction M R) (hn : 0 < n)
    (h : n + 1 ≤ p) : smooth (overlap R h) := by
  intro x
  have hx : x.val ∈ Fin.tail '' cyclicPrefix R h := by
    rw [suffix_image hR hn h]
    exact x.property
  obtain ⟨c, hc, hcx⟩ := hx
  obtain ⟨a, ha⟩ := ((isSubdirect_iff _).1 (hR.prefixExtension_subdirect h)).1 x
  have hnext : appendEntry x.val a ∈ cyclicPrefix R h :=
    (cyclicPrefixExtension_mem_iff R h (x, a)).1 ha
  let y : Prefix R h := ⟨Fin.tail (appendEntry x.val a), tail_mem hR hn hnext⟩
  exact ⟨⟨⟨Fin.init c, init_mem hc⟩, c, hc, rfl, hcx⟩,
    ⟨y, appendEntry x.val a, hnext, Fin.init_snoc _ _, rfl⟩⟩

private theorem overlap_compatible (hR : IsCyclicObstruction M R) (h : n + 1 ≤ p) :
    IsCompatibleRelation (cyclicPrefixAlgebra hR.subuniverse (Nat.le_trans (Nat.le_succ n) h))
      (cyclicPrefixAlgebra hR.subuniverse (Nat.le_trans (Nat.le_succ n) h))
      {z | overlap R h z.1 z.2} := by
  classical
  intro σ z hz
  change ∀ j, ∃ c ∈ cyclicPrefix R h, Fin.init c = (z j).1.val ∧
    Fin.tail c = (z j).2.val at hz
  choose c hc hinit htail using hz
  refine ⟨fun i => M.op σ (fun j => c j i), cyclicPrefix_isSubuniverse hR.subuniverse h σ c hc,
    funext fun i => ?_, funext fun i => ?_⟩
  · exact congrArg (M.op σ) (funext fun j => congrFun (hinit j) i)
  · exact congrArg (M.op σ) (funext fun j => congrFun (htail j) i)

private theorem overlap_component (hR : IsCyclicObstruction M R) (hn : 0 < n)
    {h : n + 1 ≤ p}
    (hrect : CyclicPrefixRectangleInvariant hR.subuniverse (Nat.le_trans (Nat.le_succ n) h))
    (hrectNext : CyclicPrefixRectangleInvariant hR.subuniverse h)
    {D : Fin n → Set A} (hD : ∀ i, IsMinimalAbsorber M (D i))
    {x y : Prefix R h} (hx : ∀ i, x.val i ∈ D i) (hy : ∀ i, y.val i ∈ D i) :
    y ∈ weakComponent (overlap R h) x := by
  -- Appending the same entry moves the region of agreement one position to the left.
  suffices reach : ∀ (m : ℕ) (D : Fin n → Set A), (∀ i, IsMinimalAbsorber M (D i)) →
      ∀ x y : Prefix R h, (∀ i, x.val i ∈ D i) → (∀ i, y.val i ∈ D i) →
      (∀ i : Fin n, m ≤ i.val → x.val i = y.val i) →
        y ∈ weakComponent (overlap R h) x by
    exact reach n D hD x y hx hy (fun i hi => (Nat.not_le_of_gt i.isLt hi).elim)
  intro m
  induction m with
  | zero =>
    intro D hD x y _ _ heq
    have : x = y := Subtype.ext (funext fun i => heq i (Nat.zero_le _))
    subst y
    exact Relation.ReflTransGen.refl
  | succ m ih =>
    intro D hD x y hx hy heq
    have hU := (hrect D hD ⟨x.val, x.property, hx⟩).2.1
    have hN := hU.rightNeighbors (cyclicPrefixExtension_compatible hR.subuniverse h)
      (hR.prefixExtension_subdirect h)
    obtain ⟨J, hJsub, hJ⟩ := hN.exists_minimalAbsorber_subset
    obtain ⟨a, ha⟩ := hJ.1.2.1
    obtain ⟨z, hz, hza⟩ := hJsub ha
    have snoc_mem {v : Prefix R h} (hv : ∀ i, v.val i ∈ D i) :
        ∀ i, appendEntry v.val a i ∈ appendEntry D J i := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_last] using ha
      · simpa only [Fin.snoc_castSucc] using hv j
    have hDnext : ∀ i, IsMinimalAbsorber M (appendEntry D J i) := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_last] using hJ
      · simpa only [Fin.snoc_castSucc] using hD j
    have hfull := (hrectNext (appendEntry D J) hDnext
      ⟨_, (cyclicPrefixExtension_mem_iff R h (z, a)).1 hza, snoc_mem hz⟩).1
    let x' : Prefix R h := ⟨_, tail_mem hR hn (hfull _ (snoc_mem hx))⟩
    let y' : Prefix R h := ⟨_, tail_mem hR hn (hfull _ (snoc_mem hy))⟩
    have heq' (i : Fin n) (hi : m ≤ i.val) : x'.val i = y'.val i := by
      change appendEntry x.val a i.succ = appendEntry y.val a i.succ
      by_cases hend : i.val + 1 = n
      · have hj : i.succ = Fin.last n := Fin.ext hend
        simp only [hj, appendEntry, Fin.snoc_last]
      · let j : Fin n := ⟨i.val + 1, by have := i.isLt; omega⟩
        have hj : i.succ = j.castSucc := Fin.ext rfl
        simpa only [hj, appendEntry, Fin.snoc_castSucc] using heq j (Nat.succ_le_succ hi)
    have hreach := ih (Fin.tail (appendEntry D J)) (fun i => hDnext i.succ) x' y'
      (fun i => snoc_mem hx i.succ) (fun i => snoc_mem hy i.succ) heq'
    have hxx' : overlap R h x x' := ⟨_, hfull _ (snoc_mem hx), Fin.init_snoc _ _, rfl⟩
    have hyy' : overlap R h y y' := ⟨_, hfull _ (snoc_mem hy), Fin.init_snoc _ _, rfl⟩
    change Relation.ReflTransGen (fun a b => overlap R h a b ∨ overlap R h b a) x' y'
      at hreach
    have hforward : overlap R h x x' ∨ overlap R h x' x := Or.inl hxx'
    have hbackward : overlap R h y' y ∨ overlap R h y y' := Or.inr hyy'
    have hstart : Relation.ReflTransGen (fun a b => overlap R h a b ∨ overlap R h b a) x y' :=
      hreach.head hforward
    exact hstart.tail hbackward


open private idempotent_subuniverse commonTaylor_subuniverses from
  MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.MinimalAbsorberRectangles

omit [Finite A] in
private theorem minimalAbsorber_restrict {U I : Set A} (hU : Absorbs M U)
    (hI : IsMinimalAbsorber M I) (hIU : I ⊆ U) :
    IsMinimalAbsorber hU.1.algebra (Subtype.val ⁻¹' I : Set U) := by
  obtain ⟨b, hb⟩ := hI.1.2.1
  refine ⟨hI.1.comap hU.1.inclusion ⟨⟨b, hIU hb⟩, hb⟩, ?_⟩
  intro K hK hKabs x hx
  have hsub : (Subtype.val '' K : Set A) ⊆ I := by
    rintro _ ⟨y, hy, rfl⟩
    exact hK hy
  obtain ⟨y, hy, heq⟩ := hI.2 _ hsub (Absorbs.trans hU.1 hU hKabs) hx
  exact (Subtype.ext heq : y = x) ▸ hy

omit [Finite A] in
private theorem minimalAbsorber_map {B : Type v} {N : Algebra S B} {K : Set A}
    (hK : IsMinimalAbsorber M K) (f : Hom M N) (hf : Function.Surjective f) :
    IsMinimalAbsorber N (f '' K) := by
  refine ⟨hK.1.map f hf, ?_⟩
  intro V hV hVabs
  obtain ⟨b, hb⟩ := hVabs.2.1
  obtain ⟨a, ha, rfl⟩ := hV hb
  have habs := hK.1.inter (hVabs.comap f ⟨a, hb⟩) ⟨a, ha, hb⟩
  have hpre := hK.2 _ Set.inter_subset_left habs
  rintro _ ⟨x, hx, rfl⟩
  exact (hpre hx).2

-- Each forward or backward step changes this level by its contribution to algebraic length.
private def bipartiteLevel {B : Type u} {C : Type v} : B ⊕ C → ℤ
  | .inl _ => 0
  | .inr _ => 1

private theorem overlap_walk_of_bipartite_walk {B : Type u} {C : Type v} {V : Type*}
    {Q : Set (B × C)} {E : V → V → Prop} {f : B ⊕ C → V} {good : B ⊕ C → Prop}
    (mapEdge : ∀ b c, good (.inl b) → good (.inr c) → (b, c) ∈ Q → E (f (.inl b)) (f (.inr c)))
    {x y : B ⊕ C} (w : (bipartiteGraph Q).Walk x y) (hw : ∀ z ∈ w.support, good z) :
    ∃ q : Word, algebraicLength q = bipartiteLevel y - bipartiteLevel x ∧ wordWalk E q (f x) (f y) := by
  induction w with
  | nil => exact ⟨[], (sub_self _).symm, rfl⟩
  | @cons x z y hxz t ih =>
    have hx : good x := hw x (by simp)
    have hz : good z := hw z (by simp)
    obtain ⟨q, hq, hwalk⟩ := ih (fun a ha => hw a (by simp [ha]))
    cases x with
    | inl b =>
      cases z with
      | inl _ => exact False.elim hxz
      | inr c =>
        refine ⟨.forward :: q, ?_, f (.inr c), mapEdge b c hx hz hxz, hwalk⟩
        change algebraicLength q = bipartiteLevel y - 1 at hq
        change 1 + algebraicLength q = bipartiteLevel y - 0
        omega
    | inr c =>
      cases z with
      | inl b =>
        refine ⟨.backward :: q, ?_, f (.inl b), mapEdge b c hz hx hxz, hwalk⟩
        change algebraicLength q = bipartiteLevel y - 0 at hq
        change -1 + algebraicLength q = bipartiteLevel y - 1
        omega
      | inr _ => exact False.elim hxz

private theorem overlap_closed_walk [Nonempty A] (hR : IsCyclicObstruction M R)
    (hsimple : M.IsSimple) (ht : HasCommonTaylorTerm M M) (hn : 0 < n) {h : n + 1 ≤ p}
    {I : Set A} (hI : IsMinimalAbsorber M I)
    (hfull : ∀ a : Fin n → A, (∀ i, a i ∈ I) → a ∈ Prefix R h)
    (hrect : CyclicPrefixRectangleInvariant hR.subuniverse h)
    {b : A} (hb : b ∈ I) :
    let root : Prefix R h := ⟨fun _ => b, hfull _ (fun _ => hb)⟩
    ∃ q : Word, algebraicLength q = 1 ∧ wordWalk (overlap R h) q root root := by
  classical
  intro root
  let Q := cyclicRestrictedEndpointPairs R h I
  let L : Set A := Prod.fst '' Q
  let U : Set A := Prod.snd '' Q
  obtain ⟨_, hlink, hL, hU, hIL, hIU⟩ := hR.restrictedEndpointProperties hsimple hn h hI hfull
    (cyclicEndpointPairs_compatible hR.subuniverse h)
  let hQ := cyclicRestrictedEndpointPairs_compatible hR.subuniverse hI.1.1 h
  have hQproj : IsCompatibleRelation hL.1.algebra hU.1.algebra (relationOnProjections Q) := by
    intro σ a ha
    exact hQ σ (fun j => ((a j).1.val, (a j).2.val)) ha
  have hsub : IsSubdirect (relationOnProjections Q) := by
    apply (isSubdirect_iff _).2
    constructor
    · rintro ⟨_, ⟨c, hc, rfl⟩⟩
      exact ⟨⟨c.2, c, hc, rfl⟩, hc⟩
    · rintro ⟨_, ⟨c, hc, rfl⟩⟩
      exact ⟨⟨c.1, c, hc, rfl⟩, hc⟩
  let bL : L := ⟨b, hIL hb⟩
  let bU : U := ⟨b, hIU hb⟩
  obtain ⟨w, hw⟩ := exists_walk_through_minimalAbsorbers hQproj
    (idempotent_subuniverse hR.idempotent hL.1) (idempotent_subuniverse hR.idempotent hU.1)
    (commonTaylor_subuniverses ht hL.1 hU.1) hsub hlink (.inl bL) (.inr bU)
    ⟨_, minimalAbsorber_restrict hL hI hIL, hb⟩ ⟨_, minimalAbsorber_restrict hU hI hIU, hb⟩
  let good : L ⊕ U → Prop := Sum.elim
    (fun c => ∃ C : Set L, IsMinimalAbsorber hL.1.algebra C ∧ c ∈ C)
    (fun d => ∃ D : Set U, IsMinimalAbsorber hU.1.algebra D ∧ d ∈ D)
  let tuple : L ⊕ U → Fin n → A := Sum.elim
    (fun c i => if i.val = 0 then c.val else b)
    (fun d i => if i.val + 1 = n then d.val else b)
  let lift (z : L ⊕ U) : Prefix R h :=
    if hz : tuple z ∈ Prefix R h then ⟨tuple z, hz⟩ else root
  have lift_val {z : L ⊕ U} (hz : tuple z ∈ Prefix R h) : (lift z).val = tuple z := by
    simp [lift, hz]
  have lift_edge (c : L) (d : U) (hc : good (.inl c)) (hd : good (.inr d))
      (hcd : (c, d) ∈ relationOnProjections Q) : overlap R h (lift (.inl c)) (lift (.inr d)) := by
    obtain ⟨C, hC, hc⟩ := hc
    obtain ⟨D, hD, hd⟩ := hd
    obtain ⟨a, ha, hfirst, hlast, hinside⟩ := hcd
    -- The witnessed endpoint pair meets a rectangle with every interior factor equal to I.
    let factors (i : Fin (n + 1)) : Set A :=
      if i.val = 0 then Subtype.val '' C else if i.val = n then Subtype.val '' D else I
    let block (i : Fin (n + 1)) : A :=
      if i.val = 0 then c.val else if i.val = n then d.val else b
    have hC' := IsMinimalAbsorber.of_absorber hL.1 hL hC
    have hD' := IsMinimalAbsorber.of_absorber hU.1 hU hD
    have hfac (i : Fin (n + 1)) : IsMinimalAbsorber M (factors i) := by
      unfold factors
      split_ifs <;> assumption
    have hfactors (i : Fin (n + 1)) : a i ∈ factors i ∧ block i ∈ factors i := by
      unfold factors block
      split_ifs with hzero hlastIndex
      · have hi : i = 0 := Fin.ext hzero
        subst i
        exact ⟨⟨c, hc, hfirst.symm⟩, ⟨c, hc, rfl⟩⟩
      · have hi : i = Fin.last n := Fin.ext hlastIndex
        subst i
        exact ⟨⟨d, hd, hlast.symm⟩, ⟨d, hd, rfl⟩⟩
      · have hi := i.isLt
        exact ⟨hinside i (by omega) (by omega), hb⟩
    have hblock := (hrect factors hfac ⟨a, ha, fun i => (hfactors i).1⟩).1 block
      (fun i => (hfactors i).2)
    have hinit : Fin.init block = tuple (.inl c) := by
      funext i
      change (if i.val = 0 then c.val else if i.val = n then d.val else b) =
        (if i.val = 0 then c.val else b)
      simp [Nat.ne_of_lt i.isLt]
    have htail : Fin.tail block = tuple (.inr d) := by
      funext i
      change (if i.val + 1 = 0 then c.val else if i.val + 1 = n then d.val else b) =
        (if i.val + 1 = n then d.val else b)
      simp
    exact ⟨block, hblock, hinit.trans (lift_val (hinit ▸ init_mem hblock)).symm,
      htail.trans (lift_val (htail ▸ tail_mem hR hn hblock)).symm⟩
  have hleft : lift (.inl bL) = root := by
    have htuple : tuple (.inl bL) = root.val := by
      funext i
      change (if i.val = 0 then b else b) = b
      simp
    exact Subtype.ext ((lift_val (htuple.symm ▸ root.property)).trans htuple)
  have hright : lift (.inr bU) = root := by
    have htuple : tuple (.inr bU) = root.val := by
      funext i
      change (if i.val + 1 = n then b else b) = b
      simp
    exact Subtype.ext ((lift_val (htuple.symm ▸ root.property)).trans htuple)
  obtain ⟨q, hq, hqw⟩ := overlap_walk_of_bipartite_walk lift_edge w hw
  rw [hleft, hright] at hqw
  exact ⟨q, hq, hqw⟩

omit [Finite A] in
/-- The overlap digraph propagates the diagonal minimal-absorber invariant to the next prefix. -/
theorem IsCyclicObstruction.diagonalInvariant_next
    {S : Signature.{s}} {A : Type u} [Finite A] [Nonempty A] {p n : ℕ}
    {M : Algebra S A} {R : Set (Fin p → A)}
    (hR : IsCyclicObstruction M R) (hsimple : M.IsSimple)
    (ht : ∃ (k : ℕ) (t : Term S (Fin k)), Tame.IsTaylorTerm M t)
    (hn : 0 < n) (h : n + 1 ≤ p)
    (hdiag : CyclicPrefixDiagonalInvariant hR.subuniverse (Nat.le_trans (Nat.le_succ n) h))
    (hrect : CyclicPrefixRectangleInvariant hR.subuniverse (Nat.le_trans (Nat.le_succ n) h))
    (hrectNext : CyclicPrefixRectangleInvariant hR.subuniverse h) :
    CyclicPrefixDiagonalInvariant hR.subuniverse h := by
  obtain ⟨I, hI, hfull, hIn⟩ := hdiag
  obtain ⟨b, hb⟩ := hI.1.2.1
  have htCommon : HasCommonTaylorTerm M M := by
    obtain ⟨k, t, htidem, hw⟩ := ht
    refine ⟨k, t, htidem, htidem, fun i => ?_⟩
    obtain ⟨l, r, hne, he⟩ := hw i
    exact ⟨l, r, hne, he, he⟩
  obtain ⟨q, hq, hw⟩ := overlap_closed_walk hR hsimple htCommon hn hI hfull hrectNext hb
  have hcomponent : {x : Prefix R h | ∀ i, x.val i ∈ I} ⊆
      weakComponent (overlap R h) ⟨fun _ => b, hfull _ (fun _ => hb)⟩ :=
    fun _ hx => overlap_component hR hn hrect hrectNext (D := fun _ => I)
      (fun _ => hI) (fun _ => hb) hx
  let hP := cyclicPrefix_isSubuniverse hR.subuniverse (Nat.le_trans (Nat.le_succ n) h)
  have hPidem : IsIdempotentAlgebra hP.algebra :=
    idempotent_subuniverse (fun σ => ⟨(hR.idempotent σ).1,
      fun x => funext fun i => (hR.idempotent σ).2 (x i)⟩) hP
  have hPtaylor : ∃ (k : ℕ) (t : Term S (Fin k)), Tame.IsTaylorTerm hP.algebra t := by
    obtain ⟨k, t, htidem, hwords⟩ := ht
    have liftIdentity {X : Type} {l r : Term S X} (he : M.SatisfiesIdentity l r) :
        hP.algebra.SatisfiesIdentity l r :=
      satisfiesIdentity_subuniverse hP (Algebra.satisfiesIdentity_pi (fun _ : Fin n => M) (fun _ => he))
    refine ⟨k, t, ⟨htidem.1, liftIdentity htidem.2⟩, fun i => ?_⟩
    obtain ⟨l, r, hne, he⟩ := hwords i
    exact ⟨l, r, hne, liftIdentity he⟩
  obtain ⟨K, hK, _, x, hx, hxx⟩ := exists_loop_in_minimal_absorber hPidem hPtaylor
    (overlap_compatible hR h) (overlap_smooth hR hn h) hq hw hIn.1 hcomponent
  let first : Fin n := ⟨0, hn⟩
  let f : Hom hP.algebra M := (Hom.piProj (fun _ : Fin n => M) first).comp hP.inclusion
  have hf : Function.Surjective f := hR.prefix_coordinate_surjective _ first
  have hL := minimalAbsorber_map hK f hf
  obtain ⟨c, hc, hinit, htail⟩ := hxx
  have hstep : ∀ i : Fin n, c i.castSucc = c i.succ :=
    fun i => congrFun (hinit.trans htail.symm) i
  have hconstant (i : Fin (n + 1)) : c i = c 0 := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (hstep i).symm.trans ih
  have hcL : c 0 ∈ f '' K := ⟨x, hx, (congrFun hinit first).symm⟩
  exact ⟨f '' K, hL, hrectNext _ (fun _ => hL) ⟨c, hc, fun i => hconstant i ▸ hcL⟩⟩

end TopicsUA.CSP
