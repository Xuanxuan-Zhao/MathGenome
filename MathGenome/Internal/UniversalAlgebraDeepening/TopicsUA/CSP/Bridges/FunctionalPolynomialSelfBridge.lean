import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Bridges.FunctionalPolynomialSelfBridge
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.DiagonalWitnessFromLinkedFork
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.Steps

/-! The functional part of the PC self-bridge lemma (V215). -/

namespace TopicsUA.CSP.Bridges

open UniversalAlgebra
open DiagonalWitnessFromLinkedForkSpec (forkIncidence)

universe s u

variable {S : Signature.{s}} {A : Type u} {M : Algebra S A}

local notation "Alg" => oneOperationAlgebra

private abbrev Quad (A : Type u) := Set ((A × A) × (A × A))

/-- Two third entries occur over the same first pair. -/
private def fork (R : Quad A) (a b : A) : Prop :=
  ∃ (p : A × A) (d e : A), (p, (a, d)) ∈ R ∧ (p, (b, e)) ∈ R

private theorem fork_compatible {R : Quad A}
    (hR : IsCompatibleRelation (M.prod M) (M.prod M) R) :
    Compatible M (fork R) := by
  classical
  intro k a b hab
  choose p d e ha hb using hab
  exact ⟨(M.prod M).op k p, M.op k d, M.op k e,
    hR k (fun i => (p i, (a i, d i))) ha, hR k (fun i => (p i, (b i, e i))) hb⟩

/-- In a finitary algebra, taking the equivalence closure of a reflexive
compatible relation preserves compatibility. -/
private theorem eqvGen_compatible {r : A → A → Prop} (hr : ∀ x, r x x)
    (hcompat : Compatible M r) : Compatible M (Relation.EqvGen r) := by
  classical
  intro k a b hab
  have updateRelated (x : Fin (S.arity k) → A) (i : Fin (S.arity k)) {y z : A}
      (hyz : Relation.EqvGen r y z) :
      Relation.EqvGen r (M.op k (Function.update x i y)) (M.op k (Function.update x i z)) := by
    induction hyz with
    | rel y z hyz =>
      apply Relation.EqvGen.rel
      apply hcompat
      intro j
      by_cases hj : j = i
      · subst j
        simpa using hyz
      · simpa [Function.update_of_ne hj] using hr (x j)
    | refl y => exact .refl _
    | symm y z _ ih => exact .symm _ _ ih
    | trans y z t _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  let mixed (J : Finset (Fin (S.arity k))) (i : Fin (S.arity k)) :=
    if i ∈ J then b i else a i
  have partialWalk (J : Finset (Fin (S.arity k))) :
      Relation.EqvGen r (M.op k a) (M.op k (mixed J)) := by
    induction J using Finset.induction_on with
    | empty => simpa [mixed] using Relation.EqvGen.refl (r := r) (M.op k a)
    | @insert i J hi ih =>
      have hupdate : mixed (insert i J) = Function.update (mixed J) i (b i) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [mixed]
        · simp [mixed, hj]
      have hsame : Function.update (mixed J) i (a i) = mixed J := by
        have heq : mixed J i = a i := by simp [mixed, hi]
        rw [← heq, Function.update_eq_self]
      have hedge := updateRelated (mixed J) i (hab i)
      rw [hsame, ← hupdate] at hedge
      exact .trans _ _ _ ih hedge
  simpa [mixed] using partialWalk Finset.univ

private theorem mem_constant {R : Quad A} (hR : IsReflexive R) (a : A) :
    ((a, a), (a, a)) ∈ R :=
  hR (show (a, a) ∈ Set.diagonal A from rfl)

private theorem bot_strictExtension_of_compatible {U : Set (A × A)}
    (hc : IsCompatibleRelation M M U) (hrefl : Set.diagonal A ⊆ U)
    {a b : A} (hne : a ≠ b) (hab : (a, b) ∈ U) :
    U ∈ strictExtensions (⊥ : Congruence M) := by
  refine ⟨hc, ?_, ?_⟩
  · intro x x' y y' hx hy hxy
    cases (Congruence.bot_rel_iff _ _).1 hx
    cases (Congruence.bot_rel_iff _ _).1 hy
    exact hxy
  · change congruenceGraph (⊥ : Congruence M) ⊂ U
    rw [congruenceGraph_bot]
    refine Set.ssubset_iff_subset_ne.mpr ⟨hrefl, fun heq => hne ?_⟩
    have hmem : (a, b) ∈ Set.diagonal A := heq.symm ▸ hab
    exact hmem

private theorem leastExtension_swap {U : Set (A × A)}
    (hU : IsLeastExtension (⊥ : Congruence M) U) {p : A × A} (hp : p ∈ U) :
    p.swap ∈ U := by
  have hsub : U ⊆ Prod.swap ⁻¹' U := by
    have hstrict : congruenceGraph (⊥ : Congruence M) ⊂ U := hU.1.2.2
    rw [congruenceGraph_bot] at hstrict
    obtain ⟨⟨a, b⟩, hab, hne⟩ := Set.exists_of_ssubset hstrict
    refine hU.2 (bot_strictExtension_of_compatible ?_ ?_
      (fun (h : b = a) => hne h.symm) (show (b, a) ∈ Prod.swap ⁻¹' U from hab))
    · intro k q hq
      exact hU.1.1 k (fun i => (q i).swap) hq
    · rintro ⟨x, y⟩ hxy
      exact hstrict.subset (show (y, x) ∈ Set.diagonal A from (show x = y from hxy).symm)
  exact hsub hp

open private restrictQuad from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.DiagonalWitnessFromLinkedFork

/-- A pair-reflexive self-bridge with the least pair projections has no fork
on the third entry at a congruence of PC type. -/
private theorem no_third_fork [Finite A] {n : Nat} {w : (Fin n → A) → A}
    (hw : IsSpecialWNU w) {U : Set (A × A)} {R : Quad A}
    (hpc : Strong.IsPolynomialType (⊥ : Congruence (Alg w)))
    (hU : IsLeastExtension (⊥ : Congruence (Alg w)) U)
    (hR : IsBridge (⊥ : Congruence (Alg w)) (⊥ : Congruence (Alg w)) R)
    (hleft : leftProjection R = U) (hright : rightProjection R = U)
    (hconst : IsReflexive R)
    (hsymm : ∀ p q, (p, q) ∈ R → (q, p) ∈ R)
    (hpair : IsPairwiseReflexive R U) {a b : A} (hab : fork R a b) :
    a = b := by
  classical
  by_contra hne
  let θ : Congruence (Alg w) :=
    ⟨Relation.EqvGen.setoid (fork R),
      eqvGen_compatible (fun x => ⟨(x, x), x, x, mem_constant hconst x, mem_constant hconst x⟩)
        (fork_compatible hR.2.2.1)⟩
  have hedges : U ⊆ congruenceGraph θ :=
    hU.2 (bot_strictExtension_of_compatible (congruenceGraph_compatible θ)
      (fun ⟨x, y⟩ hxy => (show x = y from hxy) ▸ Relation.EqvGen.refl x)
      hne (show θ a b from .rel _ _ hab))
  let C : Set A := {x | θ a x}
  have hC : IsSubuniverse (Alg w) C := by
    intro k x hx
    change θ a ((Alg w).op k x)
    have h := θ.compatible k (fun _ => a) x hx
    change θ (w (fun _ => a)) (w x) at h
    rwa [hw.1.2.1.2 a] at h
  let wC (x : Fin n → C) : C := hC.algebra.op () x
  have hamb : Strong.IsStrongAmbient (Alg w) () := ⟨fun _ => hw.1.2.1, hw⟩
  have hwC : IsSpecialWNU wC := (hamb.subuniverse hC).2
  have tuple_in_class (p q : A × A) (hpq : (p, q) ∈ R) (hq : q.1 ∈ C) :
      p.1 ∈ C ∧ p.2 ∈ C ∧ q.2 ∈ C := by
    have hpU : p ∈ U := hleft ▸ mem_leftProjection.2 ⟨q, hpq⟩
    have hqU : q ∈ U := hright ▸ mem_rightProjection.2 ⟨p, hpq⟩
    have hlink : θ p.1 q.1 := .rel _ _ ⟨p, p.2, q.2, hpair p hpU, hpq⟩
    have hp₁ : θ a p.1 := θ.toSetoid.trans' hq (θ.toSetoid.symm' hlink)
    exact ⟨hp₁, θ.toSetoid.trans' hp₁ (hedges hpU), θ.toSetoid.trans' hq (hedges hqU)⟩
  let RC := restrictQuad R C
  have hRC : IsCompatibleRelation ((Alg wC).prod (Alg wC)) ((Alg wC).prod (Alg wC)) RC := by
    intro k q hq
    exact hR.2.2.1 k (fun i =>
      ((((q i).1.1 : A), ((q i).1.2 : A)), (((q i).2.1 : A), ((q i).2.2 : A)))) hq
  have hconstC : IsReflexive RC := by
    rintro ⟨x, y⟩ hxy
    cases (show x = y from hxy)
    exact mem_constant hconst x.val
  have heqC (p q : C × C) (hpq : (p, q) ∈ RC) :
      p.1 = p.2 ↔ q.1 = q.2 := by
    simpa only [Congruence.bot_rel_iff, Subtype.val_inj] using
      hR.2.2.2.2.2.2 (p.1.val, p.2.val) (q.1.val, q.2.val) hpq
  have hsymmC (p q : C × C) (hpq : (p, q) ∈ RC) : (q, p) ∈ RC :=
    hsymm (p.1.val, p.2.val) (q.1.val, q.2.val) hpq
  have hpairC (p : C × C) (hp : p ∈ leftProjection RC) :
      (p, p) ∈ RC ∧ (p.swap, p.swap) ∈ RC := by
    obtain ⟨q, hq⟩ := mem_leftProjection.1 hp
    have hpU : (p.1.val, p.2.val) ∈ U :=
      hleft ▸ mem_leftProjection.2 ⟨(q.1.val, q.2.val), hq⟩
    exact ⟨hpair _ hpU, hpair _ (leastExtension_swap hU hpU)⟩
  have linkC (x y : A) (hxy : Relation.EqvGen (fork R) x y) :
      ∀ (hx : x ∈ C) (hy : y ∈ C),
        (bipartiteGraph (forkIncidence RC)).Reachable (.inr ⟨x, hx⟩) (.inr ⟨y, hy⟩) := by
    induction hxy with
    | rel x y h =>
      intro hx hy
      obtain ⟨p, d, e, hd, he⟩ := h
      obtain ⟨hp₁, hp₂, hdC⟩ := tuple_in_class p (x, d) hd hx
      have heC := (tuple_in_class p (y, e) he hy).2.2
      let pC : C × C := (⟨p.1, hp₁⟩, ⟨p.2, hp₂⟩)
      have hdx : (pC, (⟨x, hx⟩, ⟨d, hdC⟩)) ∈ RC := hd
      have hey : (pC, (⟨y, hy⟩, ⟨e, heC⟩)) ∈ RC := he
      let P : leftProjection RC := ⟨pC, mem_leftProjection.2 ⟨_, hdx⟩⟩
      have hl : (bipartiteGraph (forkIncidence RC)).Adj (.inr ⟨x, hx⟩) (.inl P) :=
        ⟨_, hdx⟩
      have hr : (bipartiteGraph (forkIncidence RC)).Adj (.inl P) (.inr ⟨y, hy⟩) :=
        ⟨_, hey⟩
      exact hl.reachable.trans hr.reachable
    | refl x => intros; exact SimpleGraph.Reachable.refl _
    | symm x y _ ih => intro hy hx; exact (ih hx hy).symm
    | trans x y z hxy _ ih₁ ih₂ =>
      intro hx hz
      have hy : y ∈ C := θ.toSetoid.trans' hx hxy
      exact (ih₁ hx hy).trans (ih₂ hy hz)
  have hlinkC (x y : C) :
      (bipartiteGraph (forkIncidence RC)).Reachable (.inr x) (.inr y) :=
    linkC x.val y.val (θ.toSetoid.trans' (θ.toSetoid.symm' x.property) y.property)
      x.property y.property
  let : Nontrivial C := ⟨⟨a, .refl _⟩, ⟨b, .rel _ _ hab⟩,
    fun h => hne (congrArg Subtype.val h)⟩
  obtain ⟨x, y, hxy, hdiag⟩ :=
    exists_ne_mem_diagonal_of_linked_fork (R := RC) hwC hRC hconstC heqC hsymmC hpairC hlinkC
  apply hpc.2
  refine ⟨R, hR, ?_⟩
  rw [congruenceGraph_bot]
  refine Set.ssubset_iff_subset_ne.mpr ⟨hconst, fun heq => hxy (Subtype.ext ?_)⟩
  have hmem : (x.val, y.val) ∈ Set.diagonal A :=
    heq.symm ▸ (show (x.val, y.val) ∈ diagonal R from hdiag)
  exact hmem

private theorem normalized_mem_eq [Finite A] {n : Nat} {w : (Fin n → A) → A}
    (hw : IsSpecialWNU w) {U : Set (A × A)} {R : Quad A}
    (hpc : Strong.IsPolynomialType (⊥ : Congruence (Alg w)))
    (hU : IsLeastExtension (⊥ : Congruence (Alg w)) U)
    (hR : IsBridge (⊥ : Congruence (Alg w)) (⊥ : Congruence (Alg w)) R)
    (hleft : leftProjection R = U) (hright : rightProjection R = U)
    (hconst : IsReflexive R)
    (hsymm : ∀ p q, (p, q) ∈ R → (q, p) ∈ R)
    (hpair : IsPairwiseReflexive R U) {p q : A × A} (hpq : (p, q) ∈ R) :
    p = q := by
  have hp : p ∈ U := hleft ▸ mem_leftProjection.2 ⟨q, hpq⟩
  have h₁ : p.1 = q.1 :=
    no_third_fork hw hpc hU hR hleft hright hconst hsymm hpair
      ⟨p, p.2, q.2, hpair p hp, hpq⟩
  let T : Quad A := {z | (z.1.swap, z.2.swap) ∈ R}
  have hleftT : leftProjection T = U := by
    ext x
    rw [mem_leftProjection]
    constructor
    · rintro ⟨y, hy⟩
      exact leastExtension_swap hU
        (hleft ▸ mem_leftProjection.2 ⟨y.swap, show (x.swap, y.swap) ∈ R from hy⟩)
    · intro hx
      obtain ⟨y, hy⟩ := mem_leftProjection.1 (hleft.symm ▸ leastExtension_swap hU hx)
      exact ⟨y.swap, by simpa [T] using hy⟩
  have hrightT : rightProjection T = U := by
    ext y
    rw [mem_rightProjection]
    constructor
    · rintro ⟨x, hx⟩
      exact leastExtension_swap hU
        (hright ▸ mem_rightProjection.2 ⟨x.swap, show (x.swap, y.swap) ∈ R from hx⟩)
    · intro hy
      obtain ⟨x, hx⟩ := mem_rightProjection.1 (hright.symm ▸ leastExtension_swap hU hy)
      exact ⟨x.swap, by simpa [T] using hx⟩
  have hRT : IsBridge (⊥ : Congruence (Alg w)) (⊥ : Congruence (Alg w)) T := by
    refine ⟨hR.1, hR.2.1, ?_, ?_, ?_, ?_, ?_⟩
    · intro k x hx
      exact hR.2.2.1 k (fun i => ((x i).1.swap, (x i).2.swap)) hx
    · intro x x' y y' z z' t t' hx hy hz ht h
      cases (Congruence.bot_rel_iff _ _).1 hx
      cases (Congruence.bot_rel_iff _ _).1 hy
      cases (Congruence.bot_rel_iff _ _).1 hz
      cases (Congruence.bot_rel_iff _ _).1 ht
      exact h
    · change congruenceGraph (⊥ : Congruence (Alg w)) ⊂ leftProjection T
      rw [hleftT]
      exact hU.1.2.2
    · change congruenceGraph (⊥ : Congruence (Alg w)) ⊂ rightProjection T
      rw [hrightT]
      exact hU.1.2.2
    · intro x y hxy
      simpa only [Congruence.bot_rel_iff, Prod.fst_swap, Prod.snd_swap, eq_comm] using
        hR.2.2.2.2.2.2 x.swap y.swap hxy
  have hconstT : IsReflexive T := by
    rintro ⟨x, y⟩ hxy
    cases (show x = y from hxy)
    exact mem_constant hconst x
  have hsymmT (x y : A × A) (hxy : (x, y) ∈ T) : (y, x) ∈ T :=
    hsymm x.swap y.swap hxy
  have hpairT : IsPairwiseReflexive T U := fun x hx =>
    hpair x.swap (leastExtension_swap hU hx)
  have h₂ : p.2 = q.2 :=
    no_third_fork hw hpc hU hRT hleftT hrightT hconstT hsymmT hpairT
      ⟨p.swap, p.1, q.1, hpairT _ (leastExtension_swap hU hp),
        by simpa [T] using hpq⟩
  exact Prod.ext h₁ h₂

private theorem polynomialType_quotient {σ : Congruence M}
    (hpc : Strong.IsPolynomialType σ) :
    Strong.IsPolynomialType (⊥ : Congruence σ.quotientAlgebra) := by
  refine ⟨(isIrreducible_quotient_iff σ).2 hpc.1, ?_⟩
  rintro ⟨R, hR, hdiag⟩
  apply hpc.2
  refine ⟨quotientBridgeMap σ σ ⁻¹' R, (isBridge_quotient_preimage_iff σ σ R).1 hR, ?_⟩
  rw [diagonal_quotientBridge_preimage, congruenceGraph_eq_preimage]
  change congruenceGraph (⊥ : Congruence σ.quotientAlgebra) ⊂ diagonal R at hdiag
  rw [congruenceGraph_bot] at hdiag
  have hf := quotientPairMap_surjective σ σ
  refine Set.ssubset_iff_subset_ne.mpr
    ⟨Set.preimage_mono hdiag.subset, fun heq => ?_⟩
  exact hdiag.ne (hf.preimage_injective heq)

private theorem graph_of_unique_pairs {U : Set (A × A)}
    (hU : IsSubuniverse (M.prod M) U) {R : Quad A}
    (hR : IsCompatibleRelation (M.prod M) (M.prod M) R)
    (hl : leftProjection R = U) (hr : rightProjection R = U)
    (hsingle : ∀ {p q q'}, (p, q) ∈ R → (p, q') ∈ R → q = q')
    (hinj : ∀ {p p' q}, (p, q) ∈ R → (p', q) ∈ R → p = p') :
    ∃ e : AlgIso hU.algebra hU.algebra, R = {z | ∃ p : U, z = (p.val, (e p).val)} := by
  classical
  have total (p : U) : ∃ q : U, (p.val, q.val) ∈ R := by
    have hp : p.val ∈ leftProjection R := hl.symm ▸ p.property
    obtain ⟨q, hpq⟩ := mem_leftProjection.1 hp
    exact ⟨⟨q, hr ▸ mem_rightProjection.2 ⟨p.val, hpq⟩⟩, hpq⟩
  choose f hf using total
  have hbij : Function.Bijective f := by
    constructor
    · intro p p' hp
      apply Subtype.ext
      have hp' : (p'.val, (f p).val) ∈ R := by
        rw [hp]
        exact hf p'
      exact hinj (hf p) hp'
    · intro q
      have hq : q.val ∈ rightProjection R := hr.symm ▸ q.property
      obtain ⟨p, hpq⟩ := mem_rightProjection.1 hq
      let pU : U := ⟨p, hl ▸ mem_leftProjection.2 ⟨q.val, hpq⟩⟩
      exact ⟨pU, Subtype.ext (hsingle (hf pU) hpq)⟩
  let e : AlgIso hU.algebra hU.algebra :=
    { toEquiv := Equiv.ofBijective f hbij
      map_op' := by
        intro k p
        apply Subtype.ext
        exact hsingle (hf (hU.algebra.op k p))
          (hR k (fun i => ((p i).val, (f (p i)).val)) (fun i => hf (p i))) }
  refine ⟨e, ?_⟩
  ext ⟨p, q⟩
  constructor
  · intro h
    let pU : U := ⟨p, hl ▸ mem_leftProjection.2 ⟨q, h⟩⟩
    exact ⟨pU, Prod.ext rfl (hsingle h (hf pU))⟩
  · rintro ⟨p, hz⟩
    rw [hz]
    exact hf p

/-- The quotient of the given PC self-bridge is exactly the graph of an
automorphism of its least-extension pair algebra. -/
theorem quotient_selfBridge_is_graph :
    FunctionalPolynomialSelfBridgeSpec.quotient_selfBridge_is_graph := by
  intro A _ n w hw M σ ω R hpc hω hR hleft hright hconst
  let U := quotientPairMap σ σ '' ω
  let Rq := quotientBridgeMap σ σ '' R
  have hpcq := polynomialType_quotient hpc
  have hU : IsLeastExtension (⊥ : Congruence σ.quotientAlgebra) U := by
    apply (isLeastExtension_quotient_iff σ U).2
    change IsLeastExtension σ (quotientPairMap σ σ ⁻¹' (quotientPairMap σ σ '' ω))
    rwa [IsSaturated.preimage_image_eq hω.1.2.1]
  have hRq : IsBridge (⊥ : Congruence σ.quotientAlgebra) (⊥ : Congruence σ.quotientAlgebra) Rq :=
    (isBridge_quotient_image_iff hR.2.2.2.1).2 hR
  have hleftq : leftProjection Rq = U := by
    change leftProjection (quotientBridgeMap σ σ '' R) = U
    exact (leftProjection_quotientBridge_image σ σ R).trans
      (congrArg (fun V : Set (A × A) => quotientPairMap σ σ '' V) hleft)
  have hrightq : rightProjection Rq = U := by
    change rightProjection (quotientBridgeMap σ σ '' R) = U
    exact (rightProjection_quotientBridge_image σ σ R).trans
      (congrArg (fun V : Set (A × A) => quotientPairMap σ σ '' V) hright)
  have hconstq : IsReflexive Rq := by
    rintro ⟨x, y⟩ hxy
    cases (show x = y from hxy)
    obtain ⟨a, rfl⟩ := σ.quotientMap_surjective x
    exact ⟨((a, a), (a, a)), mem_constant hconst a, rfl⟩
  let wq := σ.quotientAlgebra.op ()
  have hamb : Strong.IsStrongAmbient (Alg w) () := ⟨fun _ => hw.1.2.1, hw⟩
  have hwq : IsSpecialWNU wq :=
    (hamb.of_surjective σ.quotientMap σ.quotientMap_surjective).2
  obtain ⟨hL, hlL, hrL, hpL, _, hsL⟩ := normalizeLeft hRq
  obtain ⟨hR', hlR, hrR, hpR, _, hsR⟩ := normalizeRight hRq
  have hcL : IsReflexive (commonLeft Rq) := fun ⟨x, y⟩ h =>
    ⟨(x, x), mem_constant hconstq x, (show x = y from h) ▸ mem_constant hconstq x⟩
  have hcR : IsReflexive (commonRight Rq) := fun ⟨x, y⟩ h =>
    ⟨(x, x), mem_constant hconstq x, (show x = y from h) ▸ mem_constant hconstq x⟩
  refine graph_of_unique_pairs hU.1.1 hRq.2.2.1 hleftq hrightq ?_ ?_
  · intro p q q' h h'
    exact normalized_mem_eq hwq hpcq hU hL (hlL.trans hrightq) (hrL.trans hrightq)
      hcL hsL (hrightq ▸ hpL) ⟨p, h, h'⟩
  · intro p p' q h h'
    exact normalized_mem_eq hwq hpcq hU hR' (hlR.trans hleftq) (hrR.trans hleftq)
      hcR hsR (hleftq ▸ hpR) ⟨q, h, h'⟩

end TopicsUA.CSP.Bridges
