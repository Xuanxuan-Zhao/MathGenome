import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Bridges.BridgeTypeTransport
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.ExcludeMixedBridgeTypes
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.OrdersOfPolynomialSelfBridge

/-! Type and quotient isomorphism transport along a bridge (V216). -/

namespace TopicsUA.CSP.Bridges

open UniversalAlgebra
open ExcludeMixedBridgeTypesSpec (restrictPairs)

open private preimage_ssubset_iff from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.Basic
open private bridgeEqualityTest commonLeft_identity leastExtension_image reverseBridge
  rightProjection_reverse from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.ExcludeMixedBridgeTypes

universe s u v

section Transport

variable {S : Signature.{s}} {A : Type u} {B : Type v}
variable {M : Algebra S A} {N : Algebra S B}

private theorem strictExtension_pairPreimage (e : AlgIso M N) {V : Set (B × B)}
    (hV : V ∈ strictExtensions (⊥ : Congruence N)) :
    productHom e.toHom e.toHom ⁻¹' V ∈ strictExtensions (⊥ : Congruence M) := by
  let E := productHom e.toHom e.toHom
  refine ⟨E.isSubuniverse_preimage hV.1, ?_, ?_⟩
  · intro a a' b b' ha hb hab
    cases (Congruence.bot_rel_iff _ _).1 ha
    cases (Congruence.bot_rel_iff _ _).1 hb
    exact hab
  · have hdiag : E ⁻¹' congruenceGraph (⊥ : Congruence N) =
        congruenceGraph (⊥ : Congruence M) := by
      rw [congruenceGraph_bot, congruenceGraph_bot]
      ext ⟨a, b⟩
      change e a = e b ↔ a = b
      exact e.toEquiv.injective.eq_iff
    change congruenceGraph (⊥ : Congruence M) ⊂ E ⁻¹' V
    rw [← hdiag]
    exact (preimage_ssubset_iff
      (productHom_surjective (f := e.toHom) (g := e.toHom)
        e.toEquiv.surjective e.toEquiv.surjective) _ _).2 hV.2.2

private theorem leastExtension_pairPreimage (e : AlgIso M N)
    {U : Set (A × A)} {V : Set (B × B)}
    (hU : IsLeastExtension (⊥ : Congruence M) U)
    (hV : IsLeastExtension (⊥ : Congruence N) V) :
    productHom e.toHom e.toHom ⁻¹' V = U := by
  apply Set.Subset.antisymm
  · intro p hp
    have hle : V ⊆ productHom e.symm.toHom e.symm.toHom ⁻¹' U :=
      hV.2 (strictExtension_pairPreimage e.symm hU.1)
    have h := hle hp
    change (e.toEquiv.symm (e p.1), e.toEquiv.symm (e p.2)) ∈ U at h
    simpa only [Equiv.symm_apply_apply] using h
  · exact hU.2 (strictExtension_pairPreimage e hV.1)

/-- Transport the right pair through an isomorphism, with the left pair fixed. -/
private theorem pullbackBridge (e : AlgIso M N) {R : Set ((A × A) × (B × B))}
    (hR : IsBridge (⊥ : Congruence M) (⊥ : Congruence N) R) :
    let E := productHom e.toHom e.toHom
    let F := productHom (Hom.id (M.prod M)) E
    let D := F ⁻¹' R
    IsBridge (⊥ : Congruence M) (⊥ : Congruence M) D ∧
      leftProjection D = leftProjection R ∧ rightProjection D = E ⁻¹' rightProjection R := by
  intro E F D
  have hs : Function.Surjective E :=
    productHom_surjective e.toEquiv.surjective e.toEquiv.surjective
  have hl : leftProjection D = leftProjection R := by
    ext p
    simp only [mem_leftProjection]
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨E q, hq⟩
    · rintro ⟨q, hq⟩
      obtain ⟨q', rfl⟩ := hs q
      exact ⟨q', hq⟩
  have hr : rightProjection D = E ⁻¹' rightProjection R := by
    ext q
    simp only [mem_rightProjection, Set.mem_preimage]
    rfl
  refine ⟨⟨hR.1, hR.1, F.isSubuniverse_preimage hR.2.2.1, ?_, ?_, ?_, ?_⟩, hl, hr⟩
  · intro a b a' b' c d c' d' ha hb hc hd h
    cases (Congruence.bot_rel_iff _ _).1 ha
    cases (Congruence.bot_rel_iff _ _).1 hb
    cases (Congruence.bot_rel_iff _ _).1 hc
    cases (Congruence.bot_rel_iff _ _).1 hd
    exact h
  · change congruenceGraph (⊥ : Congruence M) ⊂ leftProjection D
    rw [hl]
    exact hR.2.2.2.2.1
  · change congruenceGraph (⊥ : Congruence M) ⊂ rightProjection D
    rw [hr]
    exact (strictExtension_pairPreimage e (IsBridge.rightProjection_mem_strictExtensions hR)).2.2
  · intro p q hpq
    have h := (bridgeEqualityTest hR (p := p) (q := E q) hpq).trans e.toEquiv.injective.eq_iff
    simpa only [Congruence.bot_rel_iff] using h

end Transport

/-- The linear and PC bridge types are invariant under a bridge. -/
theorem bridge_preserves_type : BridgeTypeTransportSpec.bridge_preserves_type := by
  intro A B _ _ m w v σ τ R hw hv hσ hτ hR
  have hlin := bridge_linear_iff hw hv hσ hτ hR
  have hstrict : Strong.HasStrictDiagonalSelfBridge σ ↔ Strong.HasStrictDiagonalSelfBridge τ :=
    ⟨fun h => (hlin.1 ⟨hσ, h⟩).2, fun h => (hlin.2 ⟨hτ, h⟩).2⟩
  exact ⟨hlin, ⟨fun h => ⟨hτ, (not_congr hstrict).1 h.2⟩,
    fun h => ⟨hσ, (not_congr hstrict).2 h.2⟩⟩⟩

local notation "Alg" => oneOperationAlgebra

private theorem polynomialQuotientBridge_orders {A : Type u} {B : Type v} [Finite A]
    {m : ℕ} {w : (Fin m → A) → A} {v : (Fin m → B) → B}
    {σ : Congruence (Alg w)} {τ : Congruence (Alg v)}
    {U : Set (A × A)} {V : Set (B × B)}
    (hw : IsSpecialWNU w) (hσ : Strong.IsPolynomialType σ)
    (hU : IsLeastExtension σ U) (hV : IsLeastExtension τ V)
    (e : AlgIso σ.quotientAlgebra τ.quotientAlgebra)
    {T : Set ((Quotient σ.toSetoid × Quotient σ.toSetoid) ×
      (Quotient τ.toSetoid × Quotient τ.toSetoid))}
    (hT : IsBridge (⊥ : Congruence σ.quotientAlgebra) (⊥ : Congruence τ.quotientAlgebra) T)
    (hl : leftProjection T = quotientPairMap σ σ '' U)
    (hr : rightProjection T = quotientPairMap τ τ '' V)
    (he : diagonal T = {z | z.2 = e z.1}) :
    let α := quotientPairMap σ σ '' U
    T = {z | z.1 ∈ α ∧ z.2 = (e z.1.1, e z.1.2)} ∨
      T = {z | z.1 ∈ α ∧ z.2 = (e z.1.2, e z.1.1)} := by
  intro α
  let E := productHom e.toHom e.toHom
  let F := productHom (Hom.id (σ.quotientAlgebra.prod σ.quotientAlgebra)) E
  let D := F ⁻¹' T
  obtain ⟨hD, hlD, hrD⟩ := pullbackBridge e hT
  change IsBridge (⊥ : Congruence σ.quotientAlgebra) (⊥ : Congruence σ.quotientAlgebra) D at hD
  change leftProjection D = leftProjection T at hlD
  change rightProjection D = E ⁻¹' rightProjection T at hrD
  rw [hl] at hlD
  rw [hr, leastExtension_pairPreimage e (leastExtension_image hU) (leastExtension_image hV)] at hrD
  let P := quotientBridgeMap σ σ ⁻¹' D
  have hP : IsBridge σ σ P := (isBridge_quotient_preimage_iff σ σ D).1 hD
  have hlP : leftProjection P = U := by
    change leftProjection (quotientBridgeMap σ σ ⁻¹' D) = U
    rw [leftProjection_quotientBridge_preimage, hlD, IsSaturated.preimage_image_eq hU.1.2.1]
  have hrP : rightProjection P = U := by
    change rightProjection (quotientBridgeMap σ σ ⁻¹' D) = U
    rw [rightProjection_quotientBridge_preimage, hrD, IsSaturated.preimage_image_eq hU.1.2.1]
  have href : IsReflexive P := by
    rintro ⟨a, b⟩ hab
    cases (show a = b from hab)
    let x := σ.quotientMap a
    change (x, e x) ∈ diagonal T
    rw [he]
    rfl
  have hDimage : quotientBridgeMap σ σ '' P = D :=
    (quotientBridgeMap_surjective σ σ).image_preimage D
  have h := quotient_selfBridge_eq_identity_or_swap hw hσ hU hP hlP hrP href
  change quotientBridgeMap σ σ '' P = {z | z.1 ∈ α ∧ z.2 = z.1} ∨
    quotientBridgeMap σ σ '' P = {z | z.1 ∈ α ∧ z.2 = z.1.swap} at h
  rw [hDimage] at h
  have hFsurj : Function.Surjective F :=
    productHom_surjective Function.surjective_id
      (productHom_surjective e.toEquiv.surjective e.toEquiv.surjective)
  have push (k : (Quotient σ.toSetoid × Quotient σ.toSetoid) →
      (Quotient σ.toSetoid × Quotient σ.toSetoid))
      (hk : D = {z | z.1 ∈ α ∧ z.2 = k z.1}) :
      T = {z | z.1 ∈ α ∧ z.2 = E (k z.1)} := by
    calc
      T = F '' D := (hFsurj.image_preimage _).symm
      _ = _ := by
        rw [hk]
        ext ⟨p, q⟩
        constructor
        · rintro ⟨⟨p', q'⟩, ⟨hp', hq'⟩, hEq⟩
          change (p', E q') = (p, q) at hEq
          cases (congrArg Prod.fst hEq : p' = p)
          exact ⟨hp', (congrArg Prod.snd hEq : E q' = q).symm.trans (congrArg E hq')⟩
        · rintro ⟨hp, hq⟩
          exact ⟨(p, k p), ⟨hp, rfl⟩, Prod.ext rfl hq.symm⟩
  rcases h with h | h
  · exact Or.inl (push id h)
  · exact Or.inr (push Prod.swap h)

/-- The quotient diagonal of a PC bridge is an isomorphism graph, and on the
least extensions the bridge is its coordinatewise graph in one of two orders. -/
theorem bridge_polynomial_quotient_iso : BridgeTypeTransportSpec.bridge_polynomial_quotient_iso := by
  intro A B _ _ m w v σ τ R hw hv hσ hτ hR Rq U V α
  have hσpc : Strong.IsPolynomialType σ := ((bridge_preserves_type hw hv hσ hτ.1 hR).2).2 hτ
  have hU : IsLeastExtension σ U := Strong.leastExtension_isLeast hσ
  have hV : IsLeastExtension τ V := Strong.leastExtension_isLeast hτ.1
  let T := restrictPairs Rq α (quotientPairMap τ τ '' V)
  have hn := normalizeQuotientBridge hU hV hR
  change IsBridge (⊥ : Congruence σ.quotientAlgebra) (⊥ : Congruence τ.quotientAlgebra) T ∧
    leftProjection T = α ∧ rightProjection T = quotientPairMap τ τ '' V ∧
    diagonal T = diagonal Rq at hn
  obtain ⟨hT, hl, hr, hdiag⟩ := hn
  obtain ⟨_, _, f, _, hfsurj, _, _, hf⟩ := normalizedBridgeMap hv hU hV hR hτ
  change diagonal T = {z | z.2 = f z.1} at hf
  have hRev : rightProjection (Prod.swap ⁻¹' T) = α :=
    rightProjection_reverse.trans hl
  have hcommon : commonRight T = {z | z.1 ∈ α ∧ z.2 = z.1} :=
    commonLeft_identity hw hU hσpc (reverseBridge hT) hRev
  have hfinj : Function.Injective f := by
    intro a b hab
    have ha : (a, f a) ∈ diagonal T := by rw [hf]; rfl
    have hb : (b, f a) ∈ diagonal T := by rw [hf]; exact hab
    have h : ((a, a), (b, b)) ∈ commonRight T := ⟨(f a, f a), ha, hb⟩
    rw [hcommon] at h
    exact (congrArg Prod.fst h.2 : b = a).symm
  let e := f.toAlgIso ⟨hfinj, hfsurj⟩
  refine ⟨e, hdiag.symm.trans hf, ?_⟩
  intro hlR hrR
  have hTq : T = Rq := by
    refine Set.inter_eq_left.mpr ?_
    intro p hp
    refine ⟨?_, ?_⟩
    · change p.1 ∈ quotientPairMap σ σ '' U
      rw [← hlR, ← leftProjection_quotientBridge_image]
      exact mem_leftProjection.2 ⟨p.2, hp⟩
    · rw [← hrR, ← rightProjection_quotientBridge_image]
      exact mem_rightProjection.2 ⟨p.1, hp⟩
  rw [← hTq]
  exact polynomialQuotientBridge_orders hw hσpc hU hV e hT hl hr hf

end TopicsUA.CSP.Bridges
