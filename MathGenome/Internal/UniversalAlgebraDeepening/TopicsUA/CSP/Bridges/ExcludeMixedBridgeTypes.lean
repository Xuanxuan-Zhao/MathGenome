import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Bridges.ExcludeMixedBridgeTypes
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.LinearBridgeRecognition
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.OrdersOfPolynomialSelfBridge

/-! Restricting to the least extensions and ruling out a linear-to-PC bridge. -/

namespace TopicsUA.CSP.Bridges

open UniversalAlgebra
open ExcludeMixedBridgeTypesSpec (restrictPairs)

universe s u v

section Restriction

variable {S : Signature.{s}} {A : Type u} {B : Type v}
variable {M : Algebra S A} {N : Algebra S B}
variable {R : Set ((A × A) × (B × B))}

private theorem leftProjection_reverse :
    leftProjection (Prod.swap ⁻¹' R) = rightProjection R := by
  ext
  simp only [mem_leftProjection, mem_rightProjection]
  rfl

private theorem rightProjection_reverse :
    rightProjection (Prod.swap ⁻¹' R) = leftProjection R := by
  ext
  simp only [mem_rightProjection, mem_leftProjection]
  rfl

private theorem reverseBridge {σ : Congruence M} {τ : Congruence N}
    (h : IsBridge σ τ R) : IsBridge τ σ (Prod.swap ⁻¹' R) := by
  obtain ⟨hp, hq, hc, hs, hl, hr, ht⟩ := h
  refine ⟨hq, hp, ?_, ?_, ?_, ?_, fun p q h => (ht q p h).symm⟩
  · intro k x hx
    exact hc k (fun i => (x i).swap) hx
  · intro a b a' b' c d c' d' ha hb hc hd h
    exact hs hc hd ha hb h
  · change congruenceGraph τ ⊂ leftProjection (Prod.swap ⁻¹' R)
    rwa [leftProjection_reverse]
  · change congruenceGraph σ ⊂ rightProjection (Prod.swap ⁻¹' R)
    rwa [rightProjection_reverse]

private theorem diagonal_mem_extension {U : Set (A × A)}
    (h : IsLeastExtension (⊥ : Congruence M) U) (a : A) : (a, a) ∈ U :=
  h.1.2.2.le ((Congruence.bot_rel_iff a a).2 rfl)

private theorem bridgeEqualityTest
    (h : IsBridge (⊥ : Congruence M) (⊥ : Congruence N) R)
    {p : A × A} {q : B × B} (hpq : (p, q) ∈ R) :
    p.1 = p.2 ↔ q.1 = q.2 := by
  simpa only [Congruence.bot_rel_iff] using h.2.2.2.2.2.2 p q hpq

private theorem restrictFirst {U : Set (A × A)}
    (hU : IsLeastExtension (⊥ : Congruence M) U)
    (hR : IsBridge (⊥ : Congruence M) (⊥ : Congruence N) R) :
    let L := R ∩ Prod.fst ⁻¹' U
    IsBridge (⊥ : Congruence M) (⊥ : Congruence N) L ∧
      leftProjection L = U ∧ diagonal L = diagonal R := by
  let L := R ∩ Prod.fst ⁻¹' U
  have hleft : leftProjection L = U := by
    ext p
    constructor
    · intro hp
      obtain ⟨q, hq⟩ := mem_leftProjection.1 hp
      exact hq.2
    · intro hp
      obtain ⟨q, hq⟩ := mem_leftProjection.1
        (hU.2 (IsBridge.leftProjection_mem_strictExtensions hR) hp)
      exact mem_leftProjection.2 ⟨q, hq, hp⟩
  have hdiag : diagonal L = diagonal R := by
    ext ⟨a, b⟩
    exact ⟨fun h => h.1, fun h => ⟨h, diagonal_mem_extension hU a⟩⟩
  refine ⟨⟨hR.1, hR.2.1, ?_, ?_, ?_, ?_, ?_⟩, hleft, hdiag⟩
  · intro k x hx
    exact ⟨hR.2.2.1 k x (fun i => (hx i).1),
      hU.1.1 k (fun i => (x i).1) (fun i => (hx i).2)⟩
  · intro a b a' b' c d c' d' ha hb hc hd h
    simp only [Congruence.bot_rel_iff] at ha hb hc hd
    subst a' b' c' d'
    exact h
  · change congruenceGraph (⊥ : Congruence M) ⊂ leftProjection L
    rw [hleft]
    exact hU.1.2.2
  · change congruenceGraph (⊥ : Congruence N) ⊂ rightProjection L
    apply lt_iff_le_not_ge.mpr
    refine ⟨?_, ?_⟩
    · rintro ⟨b, b'⟩ hb
      have hbb' := (Congruence.bot_rel_iff b b').1 hb
      subst b'
      obtain ⟨a, ha⟩ := ((isSubdirect_iff _).mp (IsBridge.diagonal_subdirect hR)).2 b
      have hL : (a, b) ∈ diagonal L := hdiag.symm ▸ ha
      exact mem_rightProjection.2 ⟨(a, a), hL⟩
    · intro h
      apply (lt_iff_le_not_ge.mp hU.1.2.2).2
      intro p hp
      obtain ⟨q, hq⟩ := mem_leftProjection.1 (hleft.symm ▸ hp)
      exact (hR.2.2.2.2.2.2 p q hq.1).2 (h (mem_rightProjection.2 ⟨p, hq⟩))
  · intro p q h
    exact hR.2.2.2.2.2.2 p q h.1

private theorem restrictBoth {U : Set (A × A)} {V : Set (B × B)}
    (hU : IsLeastExtension (⊥ : Congruence M) U)
    (hV : IsLeastExtension (⊥ : Congruence N) V)
    (hR : IsBridge (⊥ : Congruence M) (⊥ : Congruence N) R) :
    let T := restrictPairs R U V
    IsBridge (⊥ : Congruence M) (⊥ : Congruence N) T ∧
      leftProjection T = U ∧ rightProjection T = V ∧ diagonal T = diagonal R := by
  let L := R ∩ Prod.fst ⁻¹' U
  obtain ⟨hL, _, _⟩ := restrictFirst hU hR
  obtain ⟨hK, hk, _⟩ := restrictFirst hV (reverseBridge hL)
  let K := (Prod.swap ⁻¹' L) ∩ Prod.fst ⁻¹' V
  let T := restrictPairs R U V
  have hT_eq : T = Prod.swap ⁻¹' K := by
    ext ⟨p, q⟩
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  have hT : IsBridge (⊥ : Congruence M) (⊥ : Congruence N) T :=
    hT_eq ▸ reverseBridge hK
  refine ⟨hT, Set.Subset.antisymm ?_ (hU.2 (IsBridge.leftProjection_mem_strictExtensions hT)),
    ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq⟩ := mem_leftProjection.1 hp
    exact hq.2.1
  · change rightProjection T = V
    rw [hT_eq, rightProjection_reverse]
    exact hk
  · ext ⟨a, b⟩
    exact ⟨fun h => h.1,
      fun h => ⟨h, diagonal_mem_extension hU a, diagonal_mem_extension hV b⟩⟩

private theorem leastExtension_image {σ : Congruence M} {U : Set (A × A)}
    (hU : IsLeastExtension σ U) :
    IsLeastExtension (⊥ : Congruence σ.quotientAlgebra) (quotientPairMap σ σ '' U) := by
  apply (isLeastExtension_quotient_iff σ _).2
  rwa [IsSaturated.preimage_image_eq hU.1.2.1]

/-- The two least extensions can be imposed simultaneously on the quotient bridge
while retaining every diagonal tuple. -/
theorem normalizeQuotientBridge : ExcludeMixedBridgeTypesSpec.normalizeQuotientBridge := by
  intro S A B M N σ τ U V R hU hV hR
  exact restrictBoth (leastExtension_image hU) (leastExtension_image hV)
    ((isBridge_quotient_image_iff hR.2.2.2.1).2 hR)

end Restriction


section Maps

variable {S : Signature.{s}} {A : Type u} {B : Type v}
variable {M : Algebra S A} {N : Algebra S B}
variable {R : Set ((A × A) × (B × B))}

private theorem graphOfBridge {U : Set (A × A)} {V : Set (B × B)}
    (hU : IsSubuniverse (M.prod M) U) (hV : IsSubuniverse (N.prod N) V)
    (hR : IsBridge (⊥ : Congruence M) (⊥ : Congruence N) R)
    (hleft : leftProjection R = U) (hright : rightProjection R = V)
    (hsingle : ∀ {p q q'}, (p, q) ∈ R → (p, q') ∈ R → q = q') :
    ∃ (g : Hom hU.algebra hV.algebra) (f : Hom M N),
      Function.Surjective g ∧ Function.Surjective f ∧
      R = {z | ∃ p : U, z = (p.val, (g p).val)} ∧
      (∀ a (ha : (a, a) ∈ U), (g ⟨(a, a), ha⟩).val = (f a, f a)) ∧
      diagonal R = {z | z.2 = f z.1} := by
  classical
  have total (p : U) : ∃ q : V, (p.val, q.val) ∈ R := by
    have hp : p.val ∈ leftProjection R := hleft.symm ▸ p.property
    obtain ⟨q, hpq⟩ := mem_leftProjection.1 hp
    have hq : q ∈ rightProjection R := mem_rightProjection.2 ⟨p.val, hpq⟩
    exact ⟨⟨q, hright ▸ hq⟩, hpq⟩
  choose g hg using total
  have diagTotal (a : A) : ∃ b, (a, b) ∈ diagonal R :=
    ((isSubdirect_iff _).mp (IsBridge.diagonal_subdirect hR)).1 a
  choose f hf using diagTotal
  let gmap : Hom hU.algebra hV.algebra :=
    { toFun := g
      map_op' := by
        intro k p
        apply Subtype.ext
        exact hsingle (hg (hU.algebra.op k p))
          (hR.2.2.1 k (fun i => ((p i).val, (g (p i)).val)) (fun i => hg (p i))) }
  have diagSingle {a : A} {b b' : B}
      (h : (a, b) ∈ diagonal R) (h' : (a, b') ∈ diagonal R) : b = b' :=
    congrArg Prod.fst (hsingle h h' : (b, b) = (b', b'))
  let fmap : Hom M N :=
    { toFun := f
      map_op' := by
        intro k a
        exact diagSingle (hf (M.op k a))
          (diagonal_compatible hR.2.2.1 k (fun i => (a i, f (a i))) (fun i => hf (a i))) }
  refine ⟨gmap, fmap, ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    have hq : q.val ∈ rightProjection R := hright.symm ▸ q.property
    obtain ⟨p, hpq⟩ := mem_rightProjection.1 hq
    let pU : U := ⟨p, hleft ▸ mem_leftProjection.2 ⟨q.val, hpq⟩⟩
    exact ⟨pU, Subtype.ext (hsingle (hg pU) hpq)⟩
  · intro b
    obtain ⟨a, ha⟩ := ((isSubdirect_iff _).mp (IsBridge.diagonal_subdirect hR)).2 b
    exact ⟨a, diagSingle (hf a) ha⟩
  · ext ⟨p, q⟩
    constructor
    · intro hpq
      let pU : U := ⟨p, hleft ▸ mem_leftProjection.2 ⟨q, hpq⟩⟩
      exact ⟨pU, Prod.ext rfl (hsingle hpq (hg pU))⟩
    · rintro ⟨pU, heq⟩
      rw [heq]
      exact hg pU
  · intro a ha
    exact hsingle (hg ⟨(a, a), ha⟩) (hf a)
  · ext ⟨a, b⟩
    exact ⟨fun h => diagSingle h (hf a), fun h => (show b = f a from h) ▸ hf a⟩

end Maps

local notation "Alg" => oneOperationAlgebra

private theorem commonLeft_identity {A : Type u} {B : Type v} [Finite B]
    {m : ℕ} {v : (Fin m → B) → B} {τ : Congruence (Alg v)}
    {V : Set (B × B)} (hv : IsSpecialWNU v) (hV : IsLeastExtension τ V)
    (hpc : Strong.IsPolynomialType τ)
    {M : Algebra (oneOperationSignature m) A}
    {T : Set ((A × A) × (Quotient τ.toSetoid × Quotient τ.toSetoid))}
    (hT : IsBridge (⊥ : Congruence M) (⊥ : Congruence τ.quotientAlgebra) T)
    (ht : rightProjection T = quotientPairMap τ τ '' V) :
    commonLeft T = {z | z.1 ∈ quotientPairMap τ τ '' V ∧ z.2 = z.1} := by
  let β := quotientPairMap τ τ '' V
  let C := commonLeft T
  let P := quotientBridgeMap τ τ ⁻¹' C
  obtain ⟨hC, hl, hr, href, _, _⟩ := normalizeLeft hT
  rw [ht] at hl hr href
  have hp : IsBridge τ τ P := (isBridge_quotient_preimage_iff τ τ C).1 hC
  have hlP : leftProjection P = V := by
    change leftProjection (quotientBridgeMap τ τ ⁻¹' C) = V
    rw [leftProjection_quotientBridge_preimage, hl, IsSaturated.preimage_image_eq hV.1.2.1]
  have hrP : rightProjection P = V := by
    change rightProjection (quotientBridgeMap τ τ ⁻¹' C) = V
    rw [rightProjection_quotientBridge_preimage, hr, IsSaturated.preimage_image_eq hV.1.2.1]
  have hrefP : IsReflexive P := by
    rintro ⟨b, c⟩ hbc
    cases (show b = c from hbc)
    exact href _ (diagonal_mem_extension (leastExtension_image hV) (τ.quotientMap b))
  have himage : quotientBridgeMap τ τ '' P = C :=
    (quotientBridgeMap_surjective τ τ).image_preimage C
  have h := quotient_selfBridge_eq_identity_or_swap hv hpc hV hp hlP hrP hrefP
  change quotientBridgeMap τ τ '' P = {z | z.1 ∈ β ∧ z.2 = z.1} ∨
    quotientBridgeMap τ τ '' P = {z | z.1 ∈ β ∧ z.2 = z.1.swap} at h
  rw [himage] at h
  rcases h with h | h
  · exact h
  · exfalso
    have hstrict : congruenceGraph (⊥ : Congruence τ.quotientAlgebra) ⊂ β :=
      (leastExtension_image hV).1.2.2
    rw [congruenceGraph_bot] at hstrict
    obtain ⟨⟨b, c⟩, hb, hbc⟩ := Set.exists_of_ssubset hstrict
    have hh : ((b, c), (b, c)) ∈ C := href _ hb
    rw [h] at hh
    exact hbc (congrArg Prod.fst hh.2)

/-- When the right end is PC, the restricted quotient bridge is the graph of
a surjective homomorphism, with a surjective diagonal homomorphism. -/
theorem normalizedBridgeMap : ExcludeMixedBridgeTypesSpec.normalizedBridgeMap := by
  intro A B _ m w v σ τ U V R hv hU hV hR hpc
  obtain ⟨hT, hl, hr, _⟩ := normalizeQuotientBridge hU hV hR
  have hC := commonLeft_identity hv hV hpc hT hr
  refine ⟨hC, graphOfBridge _ _ hT hl hr ?_⟩
  intro p q q' h h'
  have hh : (q, q') ∈ commonLeft (restrictPairs (quotientBridgeMap σ τ '' R)
      (quotientPairMap σ σ '' U) (quotientPairMap τ τ '' V)) := ⟨p, h, h'⟩
  rw [hC] at hh
  exact hh.2.symm


section DifferenceImages

open scoped BigOperators

/-- A kernel of a map preserving the block sum is invariant under translation.
Two slots realize addition by filling the remaining slots with zero. -/
private theorem equalValues_iff_of_sub_eq {X : Type u} {Y : Type v} [AddCommGroup X]
    {m : ℕ} (hm : 2 ≤ m) {v : (Fin m → Y) → Y} (f : X → Y)
    (hf : ∀ x : Fin m → X, f (∑ i, x i) = v (fun i => f (x i)))
    {a b c d : X} (hdiff : a - b = c - d) :
    f a = f b ↔ f c = f d := by
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  have hij : i ≠ j := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  let atSlot (r : Fin m) (z : X) (k : Fin m) : X := if k = r then z else 0
  have add_const (x y t : X) (h : f x = f y) : f (x + t) = f (y + t) := by
    have hsum (z : X) : (∑ k, (atSlot i z k + atSlot j t k)) = z + t := by
      simp [atSlot, Finset.sum_add_distrib]
    have heq : (fun k => f (atSlot i x k + atSlot j t k)) =
        fun k => f (atSlot i y k + atSlot j t k) := by
      funext k
      by_cases hk : k = i
      · subst k
        simp [atSlot, hij, h]
      · simp [atSlot, hk]
    calc
      f (x + t) = v (fun k => f (atSlot i x k + atSlot j t k)) :=
        (congrArg f (hsum x).symm).trans (hf _)
      _ = v (fun k => f (atSlot i y k + atSlot j t k)) := congrArg v heq
      _ = f (y + t) := (hf _).symm.trans (congrArg f (hsum y))
  have normalize (x y : X) : f x = f y ↔ f (x - y) = f 0 := by
    constructor
    · intro h
      simpa only [← sub_eq_add_neg, sub_self] using add_const x y (-y) h
    · intro h
      simpa only [sub_add_cancel, zero_add] using add_const (x - y) 0 y h
  rw [normalize a b, normalize c d, hdiff]

private def slot {X : Type u} (j : Bool) (q : X × X) : X :=
  if j then q.2 else q.1

private def quadOf {X : Type u} (x : Fin 4 → X) : (X × X) × (X × X) :=
  ((x 0, x 1), (x 2, x 3))

/-- The slot image uses one shared second input, and all four first inputs
belong to the block of that shared input. -/
private def slotImage {X : Type u} {Y : Type v} (j : Bool)
    (U : Set (X × X)) (L : Set ((X × X) × (X × X)))
    (T : Set ((X × X) × (Y × Y))) : Set ((Y × Y) × (Y × Y)) :=
  {z | ∃ (b : X) (a : Fin 4 → X) (q : Fin 4 → Y × Y),
    (∀ i, (b, a i) ∈ U) ∧ quadOf a ∈ L ∧
    (∀ i, ((a i, b), q i) ∈ T) ∧ z = quadOf (fun i => slot j (q i))}

private theorem slotImage_compatible {S : Signature.{s}} {X : Type u} {Y : Type v}
    {M : Algebra S X} {N : Algebra S Y} {j : Bool}
    {U : Set (X × X)} {L : Set ((X × X) × (X × X))}
    {T : Set ((X × X) × (Y × Y))}
    (hU : IsCompatibleRelation M M U)
    (hL : IsCompatibleRelation (M.prod M) (M.prod M) L)
    (hT : IsCompatibleRelation (M.prod M) (N.prod N) T) :
    IsCompatibleRelation (N.prod N) (N.prod N) (slotImage j U L T) := by
  classical
  intro k z hz
  simp only [slotImage, Set.mem_ofPred_eq] at hz
  choose b a q ha hab hq heq using hz
  refine ⟨M.op k b, fun i => M.op k (fun r => a r i),
    fun i => (N.prod N).op k (fun r => q r i),
    fun i => hU k (fun r => (b r, a r i)) (fun r => ha r i),
    hL k (fun r => quadOf (a r)) hab,
    fun i => hT k (fun r => ((a r i, b r), q r i)) (fun r => hq r i), ?_⟩
  rw [funext heq]
  cases j <;> rfl

private theorem selfBridge_of_slotImage {S : Signature.{s}} {X : Type u}
    {M : Algebra S X} {Q : Set ((X × X) × (X × X))} {x y : X}
    (hproper : ProperCongruence (⊥ : Congruence M))
    (hQ : IsCompatibleRelation (M.prod M) (M.prod M) Q)
    (htest : ∀ p q, (p, q) ∈ Q → (p.1 = p.2 ↔ q.1 = q.2))
    (hloop : ∀ a, ((a, a), (a, a)) ∈ Q)
    (hxy : x ≠ y) (hpair : ((x, y), (x, y)) ∈ Q)
    (hdiag : ((x, x), (y, y)) ∈ Q) :
    Strong.StepsSpec.hasStrictDiagonalSelfBridge (⊥ : Congruence M) := by
  have strict (D : Set (X × X)) (hD : ∀ a, (a, a) ∈ D) (hDxy : (x, y) ∈ D) :
      congruenceGraph (⊥ : Congruence M) ⊂ D := by
    rw [congruenceGraph_bot]
    apply lt_iff_le_not_ge.mpr
    refine ⟨?_, fun h => hxy (h hDxy)⟩
    rintro ⟨a, b⟩ h
    change a = b at h
    subst b
    exact hD a
  refine ⟨Q, ⟨hproper, hproper, hQ, ?_, ?_, ?_, ?_⟩,
    strict (diagonal Q) hloop hdiag⟩
  · intro a b a' b' c d c' d' ha hb hc hd h
    simp only [Congruence.bot_rel_iff] at ha hb hc hd
    subst a' b' c' d'
    exact h
  · exact strict (leftProjection Q)
      (fun a => mem_leftProjection.2 ⟨(a, a), hloop a⟩)
      (mem_leftProjection.2 ⟨(x, y), hpair⟩)
  · exact strict (rightProjection Q)
      (fun a => mem_rightProjection.2 ⟨(a, a), hloop a⟩)
      (mem_rightProjection.2 ⟨(x, y), hpair⟩)
  · intro p q h
    simpa only [Congruence.bot_rel_iff] using htest p q h


open CommonPrimeOnBridgeBlocksSpec (Block BlockEquations)
open private quotient_equivalence quotient_specialWNU
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.CommonPrimeOnBridgeBlocks
open private polynomialType_quotient from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.FunctionalPolynomialSelfBridge

private theorem linear_to_not_pc {A : Type u} {B : Type v} [Finite A] [Finite B] {m : ℕ}
    {w : (Fin m → A) → A} {v : (Fin m → B) → B}
    {σ : Congruence (Alg w)} {τ : Congruence (Alg v)}
    {R : Set ((A × A) × (B × B))}
    (hw : IsSpecialWNU w) (hv : IsSpecialWNU v) (hR : IsBridge σ τ R)
    (hlinear : Strong.IsLinear σ) (hpc : Strong.IsPolynomialType τ) : False := by
  classical
  obtain ⟨U, hU⟩ := hlinear.1.2
  obtain ⟨V, hV⟩ := hpc.1.2
  obtain ⟨L, hL, hdiagL⟩ := hlinear.2
  obtain ⟨⟨θ, hθ⟩, D, hD, _, _, _, _, _, p, _, _, hblocks⟩ :=
    linearBridgeRecognition σ U L hw hU hL hdiagL
  let α := quotientPairMap σ σ '' U
  let β := quotientPairMap τ τ '' V
  let Dq := quotientBridgeMap σ σ '' D
  let T := restrictPairs (quotientBridgeMap σ τ '' R) α β
  have hEqU : Equivalence (fun a b => (a, b) ∈ U) := by
    rw [← hθ]
    exact θ.toSetoid.iseqv
  have hEqα : Equivalence (fun a b => (a, b) ∈ α) :=
    quotient_equivalence σ hU.1.2.1 hEqU
  have hα := leastExtension_image hU
  obtain ⟨hT, _, _, _⟩ := normalizeQuotientBridge hU hV hR
  change IsBridge (⊥ : Congruence σ.quotientAlgebra) (⊥ : Congruence τ.quotientAlgebra) T at hT
  obtain ⟨_, g, f, _, hf, hgraph, hgdiag, _⟩ := normalizedBridgeMap hv hU hV hR hpc
  change T = {z | ∃ a : α, z = (a.val, (g a).val)} at hgraph
  have graph_mem (a : α) : (a.val, (g a).val) ∈ T := by
    rw [hgraph]
    exact ⟨a, rfl⟩
  have graph_val (a : α) {q} (h : (a.val, q) ∈ T) : q = (g a).val := by
    rw [hgraph] at h
    obtain ⟨a', heq⟩ := h
    have haa' : a = a' := Subtype.ext (congrArg Prod.fst heq)
    subst a'
    exact congrArg Prod.snd heq
  let blockPair (b : Quotient σ.toSetoid) (x : Block α b) : α :=
    ⟨(x.val, b), hEqα.symm x.property⟩
  have image_mem (j : Bool) (b : Quotient σ.toSetoid) (a : Fin 4 → Block α b)
      (ha : quadOf (fun i => (a i).val) ∈ Dq) :
      quadOf (fun i => slot j (g (blockPair b (a i))).val) ∈ slotImage j α Dq T :=
    ⟨b, fun i => (a i).val, fun i => (g (blockPair b (a i))).val,
      fun i => (a i).property, ha, fun i => graph_mem (blockPair b (a i)), rfl⟩
  have test (j : Bool) (p q : Quotient τ.toSetoid × Quotient τ.toSetoid)
      (h : (p, q) ∈ slotImage j α Dq T) : p.1 = p.2 ↔ q.1 = q.2 := by
    obtain ⟨b, a, z, ha, hDq, hz, hout⟩ := h
    obtain ⟨G, _, hblock⟩ := hblocks b
    let _ : AddCommGroup (Block α b) := G
    change BlockEquations (σ.quotientAlgebra.op ()) α Dq b at hblock
    let a' (i : Fin 4) : Block α b := ⟨a i, ha i⟩
    let F (x : Block α b) := slot j (g (blockPair b x)).val
    have hid : σ.quotientAlgebra.op () (fun _ => b) = b :=
      (quotient_specialWNU σ hw).1.2.1.2 b
    have hadd (x : Fin m → Block α b) :
        F (∑ i, x i) = τ.quotientAlgebra.op () (fun i => F (x i)) := by
      have heq : blockPair b (∑ i, x i) =
          ((quotientPairMap σ σ).isSubuniverse_image hU.1.1).algebra.op ()
            (fun i => blockPair b (x i)) := by
        apply Subtype.ext
        exact Prod.ext (hblock.1 x).symm hid.symm
      change slot j (g (blockPair b (∑ i, x i))).val = _
      rw [heq]
      cases j <;>
        exact congrArg (fun p : β => slot _ p.val) (g.map_op () (fun i => blockPair b (x i)))
    have hz' : z = fun i => (g (blockPair b (a' i))).val :=
      funext fun i => graph_val (blockPair b (a' i)) (hz i)
    have hmem : ((a 0, a 1), (a 2, a 3)) ∈ Dq := hDq
    have hdiff : a' 0 - a' 1 = a' 2 - a' 3 := (hblock.2 _ _ _ _).1 hmem
    rw [hz'] at hout
    have hp : p = (F (a' 0), F (a' 1)) := congrArg Prod.fst hout
    have hq : q = (F (a' 2), F (a' 3)) := congrArg Prod.snd hout
    rw [hp, hq]
    exact equalValues_iff_of_sub_eq hw.1.1 F hadd hdiff
  have hloop (j : Bool) (c : Quotient τ.toSetoid) : ((c, c), (c, c)) ∈ slotImage j α Dq T := by
    obtain ⟨b, rfl⟩ := hf c
    let x : Block α b := ⟨b, hEqα.refl b⟩
    obtain ⟨G, _, hblock⟩ := hblocks b
    let _ : AddCommGroup (Block α b) := G
    change BlockEquations (σ.quotientAlgebra.op ()) α Dq b at hblock
    have hm : quadOf (fun _ => x.val) ∈ Dq := (hblock.2 x x x x).2 rfl
    have hval : (g (blockPair b x)).val = (f b, f b) := hgdiag b _
    simpa only [quadOf, hval, slot, Prod.snd, Prod.fst, ite_self] using
      image_mem j b (fun _ => x) hm
  have hconst (j : Bool) (b : Quotient σ.toSetoid) (x y : Block α b) :
      slot j (g (blockPair b x)).val = slot j (g (blockPair b y)).val := by
    by_contra hxy
    obtain ⟨G, _, hblock⟩ := hblocks b
    let _ : AddCommGroup (Block α b) := G
    change BlockEquations (σ.quotientAlgebra.op ()) α Dq b at hblock
    have hpair : quadOf (fun i => (![x, y, x, y] i).val) ∈ Dq := by
      simpa [quadOf] using (hblock.2 x y x y).2 rfl
    have hdiag : quadOf (fun i => (![x, x, y, y] i).val) ∈ Dq := by
      simpa [quadOf] using (hblock.2 x x y y).2 ((sub_self x).trans (sub_self y).symm)
    have hcompat : IsCompatibleRelation (τ.quotientAlgebra.prod τ.quotientAlgebra)
        (τ.quotientAlgebra.prod τ.quotientAlgebra) (slotImage j α Dq T) :=
      slotImage_compatible hα.1.1
        ((isBridge_quotient_image_iff hD.2.2.2.1).2 hD).2.2.1 hT.2.2.1
    exact (polynomialType_quotient hpc).2 (selfBridge_of_slotImage hT.2.1 hcompat
      (test j) (hloop j) hxy
      (by simpa [quadOf] using image_mem j b ![x, y, x, y] hpair)
      (by simpa [quadOf] using image_mem j b ![x, x, y, y] hdiag))
  have hstrict : congruenceGraph (⊥ : Congruence σ.quotientAlgebra) ⊂ α := hα.1.2.2
  rw [congruenceGraph_bot] at hstrict
  obtain ⟨⟨a, b⟩, hab, hne⟩ := Set.exists_of_ssubset hstrict
  let x : Block α b := ⟨a, hEqα.symm hab⟩
  let y : Block α b := ⟨b, hEqα.refl b⟩
  have heq : (g (blockPair b x)).val = (g (blockPair b y)).val :=
    Prod.ext (hconst false b x y) (hconst true b x y)
  have hy : (g (blockPair b y)).val = (f b, f b) := hgdiag b _
  have hout := heq.trans hy
  apply hne
  exact (bridgeEqualityTest hT (graph_mem (blockPair b x))).2
    ((congrArg Prod.fst hout).trans (congrArg Prod.snd hout).symm)

end DifferenceImages

/-- A bridge between irreducible congruences preserves linear type. -/
theorem bridge_linear_iff : ExcludeMixedBridgeTypesSpec.bridge_linear_iff := by
  intro A B _ _ m w v σ τ R hw hv hσ hτ hR
  constructor
  · intro h
    by_contra hn
    have hpc : Strong.IsPolynomialType τ := ⟨hτ, fun hd => hn ⟨hτ, hd⟩⟩
    exact linear_to_not_pc hw hv hR h hpc
  · intro h
    by_contra hn
    have hpc : Strong.IsPolynomialType σ := ⟨hσ, fun hd => hn ⟨hσ, hd⟩⟩
    exact linear_to_not_pc hv hw (reverseBridge hR) h hpc

end TopicsUA.CSP.Bridges
