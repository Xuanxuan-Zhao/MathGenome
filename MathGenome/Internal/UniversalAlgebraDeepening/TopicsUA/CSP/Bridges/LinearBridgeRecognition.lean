import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Bridges.LinearBridgeRecognition
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.CommonPrimeOnBridgeBlocks
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.NoRestrictionsInBridgeNeighborhood
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Restrictions.LinkedFullNeighbors

/-! V204: recognition of linear irreducible congruences by self-bridges. -/

namespace TopicsUA.CSP.Bridges

open UniversalAlgebra Relation

open private Neighborhood Neighborhood.mk Neighborhood.closed Neighborhood.loop
  Neighborhood.equalPairs Neighborhood.left_mem Neighborhood.right_mem Neighborhood.normalized
  Neighborhood.induced Neighborhood.pairs_closed
  inducedOperation inducedOperation_specialWNU inducedPairs inducedQuads
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.NoRestrictionsInBridgeNeighborhood
open private quotient_specialWNU commonPrime_of_normalized
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.CommonPrimeOnBridgeBlocks

universe u

variable {A : Type u} {m : ℕ} {w : (Fin m → A) → A}

local notation "Alg" => oneOperationAlgebra
private abbrev Quadruple (A : Type u) := (A × A) × (A × A)

/-- Restricting the first pair retains the original diagonal and keeps a strict
extension on the right by the bridge's congruence test. -/
private theorem restrictBridgeFirst
    {σ : Congruence (Alg w)} {ω : Set (A × A)} {R : Set (Quadruple A)}
    (hω : IsLeastExtension σ ω) (hR : IsBridge σ σ R)
    (hdiag : congruenceGraph σ ⊆ diagonal R) :
    let L := R ∩ Prod.fst ⁻¹' ω
    IsBridge σ σ L ∧ leftProjection L = ω ∧ diagonal L = diagonal R := by
  let L : Set (Quadruple A) := R ∩ Prod.fst ⁻¹' ω
  have hsub := hω.2 (IsBridge.leftProjection_mem_strictExtensions hR)
  obtain ⟨hcompat, hsat, hstrict⟩ := hω.1
  obtain ⟨hproper, _, hclosed, hstable, _, _, htest⟩ := hR
  have hleft : leftProjection L = ω := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq.2
    · intro hp
      obtain ⟨q, hq⟩ := mem_leftProjection.mp (hsub hp)
      exact mem_leftProjection.mpr ⟨q, hq, hp⟩
  have hloop (a : A) : ((a, a), (a, a)) ∈ L :=
    ⟨hdiag (show (a, a) ∈ congruenceGraph σ from σ.toSetoid.refl' a),
      hstrict.le (show (a, a) ∈ congruenceGraph σ from σ.toSetoid.refl' a)⟩
  have hstableL : IsBridgeSaturated σ σ L := by
    intro a b a' b' c d c' d' ha hb hc hd hp
    exact ⟨hstable ha hb hc hd hp.1, hsat ha hb hp.2⟩
  refine ⟨⟨hproper, hproper, ?_, hstableL, ?_, ?_,
    fun p q hp => htest p q hp.1⟩, hleft, ?_⟩
  · intro s xs hxs
    exact ⟨hclosed s xs (fun i => (hxs i).1),
      hcompat s (fun i => (xs i).1) (fun i => (hxs i).2)⟩
  · change congruenceGraph σ ⊂ leftProjection L
    rwa [hleft]
  · apply lt_iff_le_not_ge.mpr
    constructor
    · rintro ⟨a, b⟩ hab
      exact mem_rightProjection.mpr
        ⟨(a, a), hstableL (σ.toSetoid.refl' a) (σ.toSetoid.refl' a)
          (σ.toSetoid.refl' a) hab (hloop a)⟩
    · intro h
      have hreverse : ¬ ω ⊆ congruenceGraph σ := (lt_iff_le_not_ge.mp hstrict).2
      apply hreverse
      intro p hp
      obtain ⟨q, hq⟩ := mem_leftProjection.mp (hleft.symm ▸ hp)
      exact (htest p q hq.1).mpr (h (mem_rightProjection.mpr ⟨p, hq⟩))
  · ext ⟨a, b⟩
    exact ⟨fun h => h.1, fun h =>
      ⟨h, hstrict.le (show (a, a) ∈ congruenceGraph σ from σ.toSetoid.refl' a)⟩⟩

private abbrev PairPath (ω : Set (A × A)) :=
  ReflTransGen (SymmGen fun a b => (a, b) ∈ ω)

private theorem component_closed {ω : Set (A × A)}
    (hidem : ∀ a, w (fun _ => a) = a) (hrefl : ∀ a, (a, a) ∈ ω)
    (hω : IsCompatibleRelation (Alg w) (Alg w) ω) (a : A) :
    IsSubuniverse (Alg w) {b | PairPath ω a b} := by
  classical
  intro s xs hxs
  change PairPath ω a (w xs)
  have changeOne (i : Fin m) (f : Fin m → A) {b c : A} (hbc : PairPath ω b c) :
      PairPath ω (w (Function.update f i b)) (w (Function.update f i c)) := by
    apply ReflTransGen.lift (fun z => w (Function.update f i z)) _ _ _ hbc
    intro x y hxy
    have step {x y : A} (h : (x, y) ∈ ω) :
        (w (Function.update f i x), w (Function.update f i y)) ∈ ω := by
      have hall (j : Fin m) : (Function.update f i x j, Function.update f i y j) ∈ ω := by
        by_cases hj : j = i
        · subst j
          simpa using h
        · rw [Function.update_of_ne hj, Function.update_of_ne hj]
          exact hrefl (f j)
      exact hω () (fun j => (Function.update f i x j, Function.update f i y j)) hall
    exact hxy.elim (fun h => Or.inl (step h)) (fun h => Or.inr (step h))
  -- Starting with the constant tuple at a, insert each input along its path.
  let tuple (F : Finset (Fin m)) (i : Fin m) := if i ∈ F then xs i else a
  have htuple (F : Finset (Fin m)) : PairPath ω a (w (tuple F)) := by
    induction F using Finset.induction_on with
    | empty => simpa [tuple, hidem] using (ReflTransGen.refl : PairPath ω a a)
    | @insert i F hi ih =>
      have h₀ : Function.update (tuple F) i a = tuple F := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [tuple, hi]
        · simp [Function.update_of_ne hj]
      have h₁ : Function.update (tuple F) i (xs i) = tuple (insert i F) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [tuple]
        · simp [tuple, hj]
      exact ih.trans (h₀ ▸ h₁ ▸ changeOne i (tuple F) (hxs i))
  simpa [tuple] using htuple Finset.univ

private theorem component_connected (ω : Set (A × A)) (a : A) :
    Spec.NeighborhoodConnected (inducedPairs {b | PairPath ω a b} ω) := by
  let D : Set A := {b | PairPath ω a b}
  let aD : D := ⟨a, ReflTransGen.refl⟩
  have liftPath {b : A} (hb : PairPath ω a b) :
      PairPath (inducedPairs D ω) aD ⟨b, hb⟩ := by
    induction hb with
    | refl => exact ReflTransGen.refl
    | tail hp he ih => exact ih.tail he
  intro x y
  have hx : PairPath (inducedPairs D ω) x aD := symm (liftPath x.property)
  exact hx.trans (liftPath y.property)

private theorem linked_of_reflexive_connected {U : Set (A × A)} [Nonempty A]
    (hrefl : ∀ a, (a, a) ∈ U) (hconn : Spec.NeighborhoodConnected U) : IsLinked U := by
  let G := bipartiteGraph U
  have loop (x : A) : G.Adj (.inl x) (.inr x) := hrefl x
  have leftPath (a b : A) : G.Reachable (.inl a) (.inl b) := by
    induction hconn a b with
    | refl => exact SimpleGraph.Reachable.rfl
    | @tail x y _ hxy ih =>
      apply ih.trans
      rcases hxy with hxy | hyx
      · exact (show G.Adj (.inl x) (.inr y) from hxy).reachable.trans (loop y).symm.reachable
      · exact (loop x).reachable.trans
          (show G.Adj (.inl y) (.inr x) from hyx).symm.reachable
  obtain ⟨a⟩ := ‹Nonempty A›
  apply G.connected_iff_exists_forall_reachable.mpr
  refine ⟨Sum.inl a, ?_⟩
  rintro (b | b)
  · exact leftPath a b
  · exact (leftPath a b).trans (loop b).reachable

private theorem equivalence_of_bridgeNeighborhood [Finite A]
    {N : Set (Quadruple A)} {U : Set (A × A)}
    (hw : IsSpecialWNU w) (hN : Neighborhood w N U) (hrefl : ∀ a, (a, a) ∈ U) :
    Equivalence (fun a b => (a, b) ∈ U) := by
  have full {a b : A} (hab : PairPath U a b) : (a, b) ∈ U := by
    let D : Set A := {d | PairPath U a d}
    let aD : D := ⟨a, ReflTransGen.refl⟩
    let : Nonempty D := ⟨aD⟩
    have hD : IsSubuniverse (Alg w) D :=
      component_closed hw.1.2.1.2 hrefl (Neighborhood.pairs_closed hN) a
    let v := inducedOperation hD
    let V := inducedPairs D U
    let B := inducedQuads D N
    have hB : Neighborhood v B V := Neighborhood.induced hD hN
    have hv := inducedOperation_specialWNU hD hw
    have hconn : Spec.NeighborhoodConnected V := component_connected U a
    have hloop : ∀ d : D, (d, d) ∈ V := fun d => hrefl d.val
    have hleft : leftProjection B = V := by
      ext ⟨x, y⟩
      exact ⟨fun h => (mem_leftProjection.mp h).elim fun _ hq => Neighborhood.left_mem hB hq,
        fun h => mem_leftProjection.mpr ⟨(x, y), (Neighborhood.normalized hB h).1⟩⟩
    have hright : rightProjection B = V := by
      ext ⟨x, y⟩
      exact ⟨fun h => (mem_rightProjection.mp h).elim fun _ hq => Neighborhood.right_mem hB hq,
        fun h => mem_rightProjection.mpr ⟨(x, y), (Neighborhood.normalized hB h).1⟩⟩
    have hdiag : IsReflexive B := by
      rintro ⟨x, y⟩ (hxy : x = y)
      subst y
      exact Neighborhood.loop hB x
    obtain ⟨hba, hc⟩ := noRestrictionsInBridgeNeighborhood hv (Neighborhood.closed hB) hdiag
      (fun _ _ _ _ => Neighborhood.equalPairs hB) hleft hright
      (fun _ _ => Neighborhood.normalized hB) hconn
    have hidem (s : (oneOperationSignature m).Symbol) (d : D) :
        (Alg v).op s (fun _ => d) = d := hv.1.2.1.2 d
    have hsub : IsSubdirect V := (isSubdirect_iff V).mpr
      ⟨fun d => ⟨d, hloop d⟩, fun d => ⟨d, hloop d⟩⟩
    obtain ⟨hne, _, hcenter⟩ := linked_fullColumns hidem hidem (w := ()) hv hv hba hc
      (Neighborhood.pairs_closed hB) hsub (linked_of_reflexive_connected hloop hconn)
    have hcolumns := hc _ hcenter hne
    have hbD : (⟨b, hab⟩ : D) ∈ {d : D | ∀ x : D, (x, d) ∈ V} :=
      hcolumns.symm ▸ Set.mem_univ _
    exact hbD aD
  refine ⟨hrefl, ?_, ?_⟩
  · intro a b hab
    exact full (ReflTransGen.single (Or.inr hab))
  · intro a b c hab hbc
    have hp : PairPath U a b := ReflTransGen.single (Or.inl hab)
    exact full (hp.tail (Or.inl hbc))

/-- A diagonal enlargement in a self-bridge makes the least strict extension a
congruence, with a common prime field on the blocks in the quotient. -/
theorem linearBridgeRecognition : LinearBridgeRecognitionSpec.linearBridgeRecognition := by
  intro A _ m w σ ω R hw hω hR hdR
  change Congruence (Alg w) at σ
  let L : Set (Quadruple A) := R ∩ Prod.fst ⁻¹' ω
  have ⟨hL, hlL, hdL⟩ := restrictBridgeFirst hω hR hdR.le
  let T : Set (Quadruple A) := commonRight L
  obtain ⟨hT, hlT, hrT, hpT, hdT, hsT⟩ := normalizeRight hL
  rw [hlL] at hlT hrT hpT
  change IsBridge σ σ T at hT
  have horig : diagonal R ⊆ diagonal T := by
    rw [hdT, hdL]
    intro p hp
    exact ⟨p.2, hp, hdR.le (show (p.2, p.2) ∈ congruenceGraph σ from
      σ.toSetoid.refl' p.2)⟩
  have hωT : ω ⊆ diagonal T := by
    apply hω.2
    exact ⟨diagonal_compatible hT.2.2.1, diagonal_saturated hT.2.2.2.1,
      hdR.trans_le horig⟩
  let U := quotientPairMap σ σ '' ω
  let N := quotientBridgeMap σ σ '' T
  let v : (Fin m → Quotient σ.toSetoid) → Quotient σ.toSetoid := σ.quotientAlgebra.op ()
  have halg : Alg v = σ.quotientAlgebra := by
    change Algebra.ofOperations _ _ (fun _ => σ.quotientAlgebra.op ()) = _
    cases σ.quotientAlgebra
    congr
  have hv : IsSpecialWNU v := quotient_specialWNU σ hw
  have hUpre : quotientPairMap σ σ ⁻¹' U = ω :=
    IsSaturated.preimage_image_eq hω.1.2.1
  have hU : IsLeastExtension (⊥ : Congruence σ.quotientAlgebra) U :=
    (isLeastExtension_quotient_iff σ U).2 (hUpre.symm ▸ hω)
  have hN : IsBridge (⊥ : Congruence σ.quotientAlgebra) ⊥ N :=
    (isBridge_quotient_image_iff hT.2.2.2.1).2 hT
  have hleft : leftProjection N = U := by
    rw [leftProjection_quotientBridge_image, hlT]
  have hright : rightProjection N = U := by
    rw [rightProjection_quotientBridge_image, hrT]
  have hdiag : U ⊆ diagonal N := by
    change U ⊆ diagonal (quotientBridgeMap σ σ '' T)
    rw [diagonal_quotientBridge_image hT.2.2.2.1]
    exact Set.image_mono hωT
  have hpair : IsPairwiseReflexive N U := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨(p, p), hpT p hp, rfl⟩
  have hsym (p q) (hpq : (p, q) ∈ N) : (q, p) ∈ N := by
    obtain ⟨⟨x, y⟩, hxy, heq⟩ := hpq
    exact ⟨(y, x), hsT x y hxy, Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)⟩
  have hloop (a : Quotient σ.toSetoid) : (a, a) ∈ U := by
    apply hU.1.2.2.le
    exact (Congruence.bot_rel_iff a a).mpr rfl
  have hneigh : Neighborhood v N U := by
    refine Neighborhood.mk ?_ (fun a => hpair _ (hloop a)) ?_ ?_ ?_ ?_
    · rw [halg]
      exact hN.2.2.1
    · intro a b c d h
      exact (Congruence.bot_rel_iff a b).symm.trans
        ((hN.2.2.2.2.2.2 (a, b) (c, d) h).trans (Congruence.bot_rel_iff c d))
    · intro a b c d h
      exact hleft ▸ mem_leftProjection.mpr ⟨(c, d), h⟩
    · intro a b c d h
      exact hright ▸ mem_rightProjection.mpr ⟨(a, b), h⟩
    · intro a b h
      exact ⟨hpair _ h, hdiag h, hsym _ _ (hdiag h)⟩
  have heq := equivalence_of_bridgeNeighborhood hv hneigh hloop
  have hpull (a b : A) : (a, b) ∈ ω ↔ (σ.quotientMap a, σ.quotientMap b) ∈ U := by
    exact (Set.ext_iff.mp hUpre (a, b)).symm
  have heqω : Equivalence (fun a b => (a, b) ∈ ω) :=
    ⟨fun a => (hpull a a).mpr (heq.refl _),
      fun {a b} h => (hpull b a).mpr (heq.symm ((hpull a b).mp h)),
      fun {a b c} h₁ h₂ => (hpull a c).mpr (heq.trans ((hpull a b).mp h₁) ((hpull b c).mp h₂))⟩
  let θ : Congruence (Alg w) := Congruence.ofSetoid ⟨_, heqω⟩
    (fun s a b h => hω.1.1 s (fun i => (a i, b i)) h)
  refine ⟨⟨θ, rfl⟩, T, hT, hlT, hrT, hpT, hsT, hωT, ?_⟩
  apply commonPrime_of_normalized (v := v) hv (U := U) (N := N) _ heq _ hpair hdiag
  · rwa [halg]
  · rwa [halg]

end TopicsUA.CSP.Bridges
