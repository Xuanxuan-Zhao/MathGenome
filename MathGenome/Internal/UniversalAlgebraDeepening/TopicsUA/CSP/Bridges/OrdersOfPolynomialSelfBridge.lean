import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Bridges.OrdersOfPolynomialSelfBridge
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.FunctionalPolynomialSelfBridge
import Batteries.Tactic.OpenPrivate

/-! The two possible coordinate orders of a PC self-bridge (V215). -/

namespace TopicsUA.CSP.Bridges

open UniversalAlgebra

universe s u

variable {S : Signature.{s}} {A : Type u} {M : Algebra S A}

private abbrev QuadrupleRelation (A : Type u) := Set ((A × A) × (A × A))

open private polynomialType_quotient from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.FunctionalPolynomialSelfBridge

private theorem diagonal_subset_projection {R : QuadrupleRelation A}
    (hconst : ∀ a, ((a, a), (a, a)) ∈ R) (projection : ((A × A) × (A × A)) → A × A)
    (hfix : ∀ a, projection ((a, a), (a, a)) = (a, a)) :
    Set.diagonal A ⊆ projection '' R := by
  rintro ⟨a, b⟩ hab
  cases (show a = b from hab)
  exact ⟨_, hconst a, hfix a⟩

/-- At the equality congruence, a compatible relation with all constant
quadruples, the bridge equality test, and an unequal first pair has diagonal
relation equal to equality when the congruence is PC. -/
private theorem diagonal_eq_of_polynomialType {R : QuadrupleRelation A}
    (hpc : Strong.IsPolynomialType (⊥ : Congruence M))
    (hR : IsCompatibleRelation (M.prod M) (M.prod M) R)
    (hconst : ∀ a, ((a, a), (a, a)) ∈ R)
    (htest : ∀ p q, (p, q) ∈ R → (p.1 = p.2 ↔ q.1 = q.2))
    {p q : A × A} (hwitness : (p, q) ∈ R) (hne : p.1 ≠ p.2) :
    diagonal R = Set.diagonal A := by
  have hproper := hpc.1.1
  have hbridge : IsBridge (⊥ : Congruence M) (⊥ : Congruence M) R := by
    refine ⟨hproper, hproper, hR, ?_, ?_, ?_, ?_⟩
    · intro a b a' b' c d c' d' ha hb hc hd hab
      cases (Congruence.bot_rel_iff _ _).1 ha
      cases (Congruence.bot_rel_iff _ _).1 hb
      cases (Congruence.bot_rel_iff _ _).1 hc
      cases (Congruence.bot_rel_iff _ _).1 hd
      exact hab
    · change congruenceGraph (⊥ : Congruence M) ⊂ leftProjection R
      rw [congruenceGraph_bot]
      exact (Set.ssubset_iff_of_subset
        (diagonal_subset_projection hconst Prod.fst fun _ => rfl)).2
        ⟨p, mem_leftProjection.2 ⟨q, hwitness⟩, hne⟩
    · change congruenceGraph (⊥ : Congruence M) ⊂ rightProjection R
      rw [congruenceGraph_bot]
      exact (Set.ssubset_iff_of_subset
        (diagonal_subset_projection hconst Prod.snd fun _ => rfl)).2
        ⟨q, mem_rightProjection.2 ⟨p, hwitness⟩, fun h => hne ((htest p q hwitness).2 h)⟩
    · simpa only [Congruence.bot_rel_iff] using htest
  have hsub : Set.diagonal A ⊆ diagonal R := by
    rintro ⟨a, b⟩ hab
    cases (show a = b from hab)
    exact hconst a
  classical
  by_contra hne'
  apply hpc.2
  refine ⟨R, hbridge, ?_⟩
  rw [congruenceGraph_bot]
  exact Set.ssubset_iff_subset_ne.2 ⟨hsub, Ne.symm hne'⟩

/-- The four copies share second coordinates along rows and third coordinates
along columns. The exposed entries are their first coordinates in row order. -/
private def rectangleRelation (R : QuadrupleRelation A) : QuadrupleRelation A :=
  {p | ∃ y y' z z' d₁ d₂ d₃ d₄,
    ((p.1.1, y), (z, d₁)) ∈ R ∧ ((p.1.2, y), (z', d₂)) ∈ R ∧
    ((p.2.1, y'), (z, d₃)) ∈ R ∧ ((p.2.2, y'), (z', d₄)) ∈ R}

private theorem rectangleRelation_compatible {R : QuadrupleRelation A}
    (hR : IsCompatibleRelation (M.prod M) (M.prod M) R) :
    IsCompatibleRelation (M.prod M) (M.prod M) (rectangleRelation R) := by
  classical
  intro k v hv
  simp only [rectangleRelation, Set.mem_ofPred_eq] at hv ⊢
  choose y y' z z' d₁ d₂ d₃ d₄ h₁ h₂ h₃ h₄ using hv
  exact ⟨M.op k y, M.op k y', M.op k z, M.op k z',
    M.op k d₁, M.op k d₂, M.op k d₃, M.op k d₄,
    hR k (fun i => (((v i).1.1, y i), (z i, d₁ i))) h₁,
    hR k (fun i => (((v i).1.2, y i), (z' i, d₂ i))) h₂,
    hR k (fun i => (((v i).2.1, y' i), (z i, d₃ i))) h₃,
    hR k (fun i => (((v i).2.2, y' i), (z' i, d₄ i))) h₄⟩

private theorem rectangleRelation_swap_rows {R : QuadrupleRelation A} {p q : A × A}
    (h : (p, q) ∈ rectangleRelation R) : (q, p) ∈ rectangleRelation R := by
  obtain ⟨y, y', z, z', d₁, d₂, d₃, d₄, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨y', y, z, z', d₃, d₄, d₁, d₂, h₃, h₄, h₁, h₂⟩

/-- Two copies share their second and third coordinates. The first and
fourth coordinates form the two exposed pairs. -/
private def sharedMiddleRelation (R : QuadrupleRelation A) : QuadrupleRelation A :=
  {p | ∃ y z, ((p.1.1, y), (z, p.2.1)) ∈ R ∧ ((p.1.2, y), (z, p.2.2)) ∈ R}

private theorem sharedMiddleRelation_compatible {R : QuadrupleRelation A}
    (hR : IsCompatibleRelation (M.prod M) (M.prod M) R) :
    IsCompatibleRelation (M.prod M) (M.prod M) (sharedMiddleRelation R) := by
  classical
  intro k v hv
  simp only [sharedMiddleRelation, Set.mem_ofPred_eq] at hv ⊢
  choose y z h₁ h₂ using hv
  exact ⟨M.op k y, M.op k z,
    hR k (fun i => (((v i).1.1, y i), (z i, (v i).2.1))) h₁,
    hR k (fun i => (((v i).1.2, y i), (z i, (v i).2.2))) h₂⟩

/-- The first input coordinate is one fixed output coordinate throughout
a compatible bijective relation with all constant quadruples. -/
private theorem firstCoordinate_order {R : QuadrupleRelation A}
    (hpc : Strong.IsPolynomialType (⊥ : Congruence M))
    (hR : IsCompatibleRelation (M.prod M) (M.prod M) R)
    (hconst : ∀ a, ((a, a), (a, a)) ∈ R)
    (hsingle : ∀ {p q q'}, (p, q) ∈ R → (p, q') ∈ R → q = q')
    (hinjective : ∀ {p p' q}, (p, q) ∈ R → (p', q) ∈ R → p = p')
    {a b c d : A} (hab : a ≠ b) (hwitness : ((a, b), (c, d)) ∈ R) :
    (∀ p q, (p, q) ∈ R → p.1 = q.1) ∨ (∀ p q, (p, q) ∈ R → p.1 = q.2) := by
  classical
  by_cases htest : ∀ p q, (p, q) ∈ rectangleRelation R → (p.1 = p.2 ↔ q.1 = q.2)
  · left
    have hw : ((a, b), (a, b)) ∈ rectangleRelation R :=
      ⟨b, b, c, b, d, b, d, b, hwitness, hconst b, hwitness, hconst b⟩
    have hdiag := diagonal_eq_of_polynomialType hpc (rectangleRelation_compatible hR)
      (fun x => ⟨x, x, x, x, x, x, x, x, hconst x, hconst x, hconst x, hconst x⟩)
      htest hw hab
    rintro ⟨x, y⟩ ⟨z, t⟩ h
    have hxz : (x, z) ∈ diagonal (rectangleRelation R) :=
      ⟨y, z, z, z, t, t, z, z, h, h, hconst z, hconst z⟩
    rw [hdiag] at hxz
    exact hxz
  · right
    simp only [not_forall] at htest
    obtain ⟨⟨x, x'⟩, ⟨u, u'⟩, hmem, hbad⟩ := htest
    have hfailing : ∃ x u u' : A, u ≠ u' ∧ ((x, x), (u, u')) ∈ rectangleRelation R := by
      by_cases hx : x = x'
      · subst x'
        exact ⟨x, u, u', fun hu => hbad ⟨fun _ => hu, fun _ => rfl⟩, hmem⟩
      · have hu : u = u' := by
          by_contra hne
          exact hbad (iff_of_false hx hne)
        subst u'
        exact ⟨u, x, x', hx, rectangleRelation_swap_rows hmem⟩
    obtain ⟨x, u, u', hne, y, y', z, z', d₁, d₂, d₃, d₄, h₁, h₂, h₃, h₄⟩ := hfailing
    have hz : z = z' := congrArg Prod.fst (hsingle h₁ h₂)
    subst z'
    have htestMiddle : ∀ p q, (p, q) ∈ sharedMiddleRelation R →
        (p.1 = p.2 ↔ q.1 = q.2) := by
      rintro ⟨x, x'⟩ ⟨t, t'⟩ ⟨y, z, h₁, h₂⟩
      change ((x, y), (z, t)) ∈ R at h₁
      change ((x', y), (z, t')) ∈ R at h₂
      change x = x' ↔ t = t'
      constructor
      · rintro rfl
        exact congrArg Prod.snd (hsingle h₁ h₂)
      · rintro rfl
        exact congrArg Prod.fst (hinjective h₁ h₂)
    have hw : ((u, u'), (d₃, d₄)) ∈ sharedMiddleRelation R := ⟨y', z, h₃, h₄⟩
    have hdiag := diagonal_eq_of_polynomialType hpc (sharedMiddleRelation_compatible hR)
      (fun x => ⟨x, x, hconst x, hconst x⟩) htestMiddle hw hne
    rintro ⟨x, y⟩ ⟨z, t⟩ h
    have hxt : (x, t) ∈ diagonal (sharedMiddleRelation R) := ⟨y, z, h, h⟩
    rw [hdiag] at hxt
    exact hxt

private theorem pairCoordinate_order {R : QuadrupleRelation A}
    (hpc : Strong.IsPolynomialType (⊥ : Congruence M))
    (hR : IsCompatibleRelation (M.prod M) (M.prod M) R)
    (hconst : ∀ a, ((a, a), (a, a)) ∈ R)
    (hsingle : ∀ {p q q'}, (p, q) ∈ R → (p, q') ∈ R → q = q')
    (hinjective : ∀ {p p' q}, (p, q) ∈ R → (p', q) ∈ R → p = p')
    {a b c d : A} (hab : a ≠ b) (hwitness : ((a, b), (c, d)) ∈ R) :
    (∀ p q, (p, q) ∈ R → q = p) ∨ (∀ p q, (p, q) ∈ R → q = p.swap) := by
  let R' : QuadrupleRelation A := {z | (z.1.swap, z.2) ∈ R}
  have hR' : IsCompatibleRelation (M.prod M) (M.prod M) R' := by
    intro k v hv
    exact hR k (fun i => ((v i).1.swap, (v i).2)) hv
  have secondOrder :
      (∀ p q, (p, q) ∈ R → p.2 = q.1) ∨ (∀ p q, (p, q) ∈ R → p.2 = q.2) := by
    have hswap : ((b, a), (c, d)) ∈ R' := hwitness
    have hsingle' : ∀ {p q q'}, (p, q) ∈ R' → (p, q') ∈ R' → q = q' :=
      fun h h' => hsingle h h'
    have hinjective' : ∀ {p p' q}, (p, q) ∈ R' → (p', q) ∈ R' → p = p' :=
      fun h h' => congrArg Prod.swap (hinjective h h')
    rcases firstCoordinate_order hpc hR' hconst hsingle' hinjective' hab.symm hswap with h | h
    · exact Or.inl fun p q hpq => h p.swap q (show (p.swap, q) ∈ R' from hpq)
    · exact Or.inr fun p q hpq => h p.swap q (show (p.swap, q) ∈ R' from hpq)
  rcases firstCoordinate_order hpc hR hconst hsingle hinjective hab hwitness with h₁ | h₁
  · rcases secondOrder with h₂ | h₂
    · exact (hab ((h₁ _ _ hwitness).trans (h₂ _ _ hwitness).symm)).elim
    · exact Or.inl fun p q h => (Prod.ext (h₁ p q h) (h₂ p q h)).symm
  · rcases secondOrder with h₂ | h₂
    · exact Or.inr fun p q h => (Prod.ext (h₂ p q h) (h₁ p q h)).symm
    · exact (hab ((h₁ _ _ hwitness).trans (h₂ _ _ hwitness).symm)).elim

private theorem eq_graph_of_projection {R : QuadrupleRelation A}
    {U : Set (A × A)} (hleft : leftProjection R = U) (f : A × A → A × A)
    (horder : ∀ p q, (p, q) ∈ R → q = f p) :
    R = {z | z.1 ∈ U ∧ z.2 = f z.1} := by
  ext ⟨p, q⟩
  constructor
  · intro h
    exact ⟨hleft ▸ mem_leftProjection.2 ⟨q, h⟩, horder p q h⟩
  · rintro ⟨hp, heq⟩
    change q = f p at heq
    obtain ⟨q, hq⟩ := mem_leftProjection.1 (hleft.symm ▸ hp)
    rwa [heq, ← horder p q hq]

/-- A PC self-bridge on the least extension has, on the quotient, the
identity graph or the transposition graph on the entire quotient pair set. -/
theorem quotient_selfBridge_eq_identity_or_swap :
    OrdersOfPolynomialSelfBridgeSpec.quotient_selfBridge_eq_identity_or_swap := by
  intro A _ n w hw M σ ω R hpc hω hR hleft hright hconst
  let U := quotientPairMap σ σ '' ω
  let Rq := quotientBridgeMap σ σ '' R
  change Rq = {z | z.1 ∈ U ∧ z.2 = z.1} ∨ Rq = {z | z.1 ∈ U ∧ z.2 = z.1.swap}
  have hpcq := polynomialType_quotient hpc
  have hRq : IsBridge (⊥ : Congruence σ.quotientAlgebra) (⊥ : Congruence σ.quotientAlgebra) Rq :=
    (isBridge_quotient_image_iff hR.2.2.2.1).2 hR
  have hleftq : leftProjection Rq = U := by
    exact (leftProjection_quotientBridge_image σ σ R).trans
      (congrArg (fun V : Set (A × A) => quotientPairMap σ σ '' V) hleft)
  have hconstq (x : Quotient σ.toSetoid) : ((x, x), (x, x)) ∈ Rq := by
    obtain ⟨a, rfl⟩ := σ.quotientMap_surjective x
    exact ⟨((a, a), (a, a)), hconst (show (a, a) ∈ Set.diagonal A from rfl), rfl⟩
  obtain ⟨e, hgraph⟩ := quotient_selfBridge_is_graph hw hpc hω hR hleft hright hconst
  have hsingle {p q q'} (h : (p, q) ∈ Rq) (h' : (p, q') ∈ Rq) : q = q' := by
    change (p, q) ∈ quotientBridgeMap σ σ '' R at h
    change (p, q') ∈ quotientBridgeMap σ σ '' R at h'
    rw [hgraph] at h h'
    obtain ⟨x, hx⟩ := h
    obtain ⟨x', hx'⟩ := h'
    have heq : x = x' := Subtype.ext ((congrArg Prod.fst hx).symm.trans (congrArg Prod.fst hx'))
    subst x'
    exact (congrArg Prod.snd hx).trans (congrArg Prod.snd hx').symm
  have hinjective {p p' q} (h : (p, q) ∈ Rq) (h' : (p', q) ∈ Rq) : p = p' := by
    change (p, q) ∈ quotientBridgeMap σ σ '' R at h
    change (p', q) ∈ quotientBridgeMap σ σ '' R at h'
    rw [hgraph] at h h'
    obtain ⟨x, hx⟩ := h
    obtain ⟨x', hx'⟩ := h'
    have heq : x = x' := e.toEquiv.injective
      (Subtype.ext ((congrArg Prod.snd hx).symm.trans (congrArg Prod.snd hx')))
    subst x'
    exact (congrArg Prod.fst hx).trans (congrArg Prod.fst hx').symm
  have hstrict : congruenceGraph (⊥ : Congruence σ.quotientAlgebra) ⊂ leftProjection Rq :=
    hRq.2.2.2.2.1
  rw [congruenceGraph_bot] at hstrict
  obtain ⟨⟨a, b⟩, hp, hab⟩ := Set.exists_of_ssubset hstrict
  obtain ⟨⟨c, d⟩, hwitness⟩ := mem_leftProjection.1 hp
  rcases pairCoordinate_order hpcq hRq.2.2.1 hconstq hsingle hinjective hab hwitness with h | h
  · exact Or.inl (eq_graph_of_projection hleftq id h)
  · exact Or.inr (eq_graph_of_projection hleftq Prod.swap h)

end TopicsUA.CSP.Bridges
