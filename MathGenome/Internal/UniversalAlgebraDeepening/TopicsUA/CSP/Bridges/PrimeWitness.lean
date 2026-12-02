import Mathlib.Data.Set.Card
import Mathlib.Order.Preorder.Finite
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Bridges.PrimeWitness
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.PrimeTerminal

namespace TopicsUA.CSP.Bridges

open UniversalAlgebra

universe u v s

private theorem map_oneException {A : Type u} {B : Type v} {m : ℕ}
    (f : A → B) (i : Fin m) (x y : A) :
    (fun j => f (oneException i x y j)) = oneException i (f x) (f y) := by
  funext j
  by_cases h : j = i <;> simp [oneException, h]

private theorem specialWNU_of_surjective {A : Type u} {B : Type v} {m : ℕ}
    {w : (Fin m → A) → A} {v : (Fin m → B) → B} {f : A → B}
    (hw : IsSpecialWNU w) (hf : Function.Surjective f)
    (hop : ∀ x, f (w x) = v (fun i => f (x i))) : IsSpecialWNU v := by
  have hex (i : Fin m) (x y : A) :
      v (oneException i (f x) (f y)) = f (w (oneException i x y)) := by
    rw [hop, map_oneException]
  refine ⟨⟨hw.1.1, ⟨hw.1.2.1.1, ?_⟩, ?_⟩, ?_⟩
  · intro x
    obtain ⟨a, rfl⟩ := hf x
    rw [← hop, hw.1.2.1.2]
  · intro x y i j
    obtain ⟨a, rfl⟩ := hf x
    obtain ⟨b, rfl⟩ := hf y
    rw [hex, hex, hw.1.2.2 a b i j]
  · intro i x y
    obtain ⟨a, rfl⟩ := hf x
    obtain ⟨b, rfl⟩ := hf y
    rw [hex, hex, hw.2 i a b]

private theorem specialWNU_of_injective {A : Type u} {B : Type v} {m : ℕ}
    {w : (Fin m → A) → A} {v : (Fin m → B) → B} {f : A → B}
    (hv : IsSpecialWNU v) (hf : Function.Injective f)
    (hop : ∀ x, f (w x) = v (fun i => f (x i))) : IsSpecialWNU w := by
  have hex (i : Fin m) (x y : A) :
      f (w (oneException i x y)) = v (oneException i (f x) (f y)) := by
    rw [hop, map_oneException]
  refine ⟨⟨hv.1.1, ⟨hv.1.2.1.1, ?_⟩, ?_⟩, ?_⟩
  · intro x
    apply hf
    rw [hop, hv.1.2.1.2]
  · intro x y i j
    apply hf
    rw [hex, hex, hv.1.2.2 (f x) (f y) i j]
  · intro i x y
    apply hf
    rw [hex, hex, hv.2 i (f x) (f y)]

private theorem strictExtensions_bot_iff {S : Signature.{s}} {A : Type u}
    {M : Algebra S A} {ω : Set (A × A)} :
    ω ∈ strictExtensions (⊥ : Congruence M) ↔
      IsCompatibleRelation M M ω ∧ Set.diagonal A ⊂ ω := by
  change (_ ∧ _ ∧ congruenceGraph (⊥ : Congruence M) ⊂ ω) ↔ _
  rw [congruenceGraph_bot]
  refine ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ?_, h.2⟩⟩
  intro a a' b b' ha hb hab
  cases (Congruence.bot_rel_iff a a').1 ha
  cases (Congruence.bot_rel_iff b b').1 hb
  exact hab

private theorem fullDiagonal_mem {A : Type u} {R : Set ((A × A) × (A × A))}
    (h : HasFullDiagonal R) (a b : A) : ((a, a), (b, b)) ∈ R := by
  change (a, b) ∈ Spec.diagonal R
  rw [h]
  exact Set.mem_univ _

private theorem primeWitness_normalized {m : ℕ} (hm : 3 ≤ m) (n : ℕ)
    {A : Type u} [Finite A] (hcard : Nat.card A = n)
    (w : (Fin m → A) → A) (ω : Set (A × A)) (R : Set ((A × A) × (A × A)))
    (hw : IsSpecialWNU w)
    (hmin : IsMinimalExtension (⊥ : Congruence (oneOperationAlgebra w)) ω)
    (hR : IsBridge (⊥ : Congruence (oneOperationAlgebra w))
      (⊥ : Congruence (oneOperationAlgebra w)) R)
    (hleft : leftProjection R = ω) (hright : rightProjection R = ω)
    (hdiag : HasFullDiagonal R) (hrefl : IsPairwiseReflexive R ω) :
    ∃ p : ℕ, p.Prime ∧ m ≡ 1 [MOD p] ∧
      let F := oneOperationAlgebra (fun x : Fin m → ZMod p => ∑ i, x i)
      ∃ Z : Set ((A × A) × ZMod p),
        IsCompatibleRelation ((oneOperationAlgebra w).prod (oneOperationAlgebra w)) F Z ∧
        leftProjection Z = ω ∧ ∀ a b z, ((a, b), z) ∈ Z → (a = b ↔ z = 0) := by
  classical
  induction n using Nat.strong_induction_on generalizing A with
  | h n ih =>
    by_cases hterminal : ∀ U : Set A, IsSubuniverse (oneOperationAlgebra w) U →
        ∀ a b : A, a ∈ U → b ∈ U → (a, b) ∈ ω → a ≠ b → U = Set.univ
    · obtain ⟨_, p, hp, hdvd, _, Z, hZ, hproj, hzero⟩ :=
        primeTerminal w ω R hm hw hmin hR hleft hright hdiag hrefl hterminal
      have hm1 : 1 ≤ m := le_trans (by decide : 1 ≤ 3) hm
      exact ⟨p, hp, ((Nat.modEq_iff_dvd' hm1).2 hdvd).symm, Z, hZ, hproj, hzero⟩
    push Not at hterminal
    obtain ⟨U, hU, a, b, ha, hb, hab, hne, hproper⟩ := hterminal
    let wU : (Fin m → U) → U := hU.algebra.op ()
    let incl : Hom (oneOperationAlgebra wU) (oneOperationAlgebra w) := hU.inclusion
    let inclPair := productHom incl incl
    have hUsmall : Nat.card U < n := by
      rw [← hcard, Nat.card_coe_set_eq, ← Set.ncard_univ]
      exact Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ U, hproper⟩)
    have hwU : IsSpecialWNU wU :=
      specialWNU_of_injective hw Subtype.val_injective (fun _ => rfl)
    let ωU : Set (U × U) := inclPair ⁻¹' ω
    have hωU : ωU ∈ strictExtensions (⊥ : Congruence (oneOperationAlgebra wU)) := by
      have ⟨hclosed, hstrict⟩ := strictExtensions_bot_iff.mp hmin.1
      apply strictExtensions_bot_iff.mpr
      refine ⟨inclPair.isSubuniverse_preimage hclosed, ?_, ?_⟩
      · rintro ⟨x, y⟩ (hxy : x = y)
        subst y
        exact hstrict.le (show (x.val, x.val) ∈ Set.diagonal A from rfl)
      · intro h
        have hxy : (⟨a, ha⟩, ⟨b, hb⟩) ∈ ωU := hab
        exact hne (congrArg Subtype.val (h hxy : (⟨a, ha⟩ : U) = ⟨b, hb⟩))
    -- Choose a minimal strict extension inside the restricted first projection.
    let C : Set (Set (U × U)) :=
      {V | V ∈ strictExtensions (⊥ : Congruence (oneOperationAlgebra wU)) ∧ V ⊆ ωU}
    obtain ⟨V, hV⟩ := C.toFinite.exists_minimal ⟨ωU, hωU, fun _ h => h⟩
    have hVstrict := hV.1.1
    have hVmin : IsMinimalExtension (⊥ : Congruence (oneOperationAlgebra wU)) V :=
      ⟨hVstrict, fun W hW hWV => hV.2 ⟨hW, hWV.trans hV.1.2⟩ hWV⟩
    let RU : Set ((U × U) × (U × U)) :=
      {q | (inclPair q.1, inclPair q.2) ∈ R ∧ q.1 ∈ V ∧ q.2 ∈ V}
    have hRUrefl : IsPairwiseReflexive RU V :=
      fun q hq => ⟨hrefl _ (hV.1.2 hq), hq, hq⟩
    have hRUleft : leftProjection RU = V := by
      ext q
      exact mem_leftProjection.trans ⟨fun ⟨_, h⟩ => h.2.1, fun h => ⟨q, hRUrefl q h⟩⟩
    have hRUright : rightProjection RU = V := by
      ext q
      exact mem_rightProjection.trans ⟨fun ⟨_, h⟩ => h.2.2, fun h => ⟨q, hRUrefl q h⟩⟩
    have hRUdiag : HasFullDiagonal RU := by
      apply Set.eq_univ_of_forall
      rintro ⟨x, y⟩
      have h : Set.diagonal U ⊆ V := (strictExtensions_bot_iff.mp hVstrict).2.le
      exact ⟨fullDiagonal_mem hdiag x.val y.val, h rfl, h rfl⟩
    have hRU : IsBridge (⊥ : Congruence (oneOperationAlgebra wU))
        (⊥ : Congruence (oneOperationAlgebra wU)) RU := by
      have hstrict := hVstrict.2.2
      have hproper : ProperCongruence (⊥ : Congruence (oneOperationAlgebra wU)) :=
        fun heq => hstrict.not_ge (heq.symm ▸ Set.subset_univ V)
      refine ⟨hproper, hproper, ?_, ?_, ?_, ?_, ?_⟩
      · have hpull := (productHom inclPair inclPair).isSubuniverse_preimage hR.2.2.1
        intro s xs hxs
        exact ⟨hpull s xs (fun i => (hxs i).1),
          hVstrict.1 s (fun i => (xs i).1) (fun i => (hxs i).2.1),
          hVstrict.1 s (fun i => (xs i).2) (fun i => (hxs i).2.2)⟩
      · intro a b a' b' c d c' d' ha hb hc hd h
        cases (Congruence.bot_rel_iff a a').1 ha
        cases (Congruence.bot_rel_iff b b').1 hb
        cases (Congruence.bot_rel_iff c c').1 hc
        cases (Congruence.bot_rel_iff d d').1 hd
        exact h
      · change congruenceGraph (⊥ : Congruence (oneOperationAlgebra wU)) ⊂ leftProjection RU
        rwa [hRUleft]
      · change congruenceGraph (⊥ : Congruence (oneOperationAlgebra wU)) ⊂ rightProjection RU
        rwa [hRUright]
      · rintro ⟨a, b⟩ ⟨c, d⟩ h
        rw [Congruence.bot_rel_iff, Congruence.bot_rel_iff]
        exact Subtype.val_injective.eq_iff.symm.trans <|
          ((Congruence.bot_rel_iff a.val b.val).symm.trans <|
            (hR.2.2.2.2.2.2 _ _ h.1).trans (Congruence.bot_rel_iff c.val d.val)).trans
            Subtype.val_injective.eq_iff
    obtain ⟨p, hp, hm1, ZU, hZU, hZUproj, hZUzero⟩ :=
      ih (Nat.card U) hUsmall rfl wU V RU hwU hVmin hRU hRUleft hRUright hRUdiag hRUrefl
    -- Compose the smaller witness with the bridge on the ambient carrier.
    let Z : Set ((A × A) × ZMod p) :=
      {q | ∃ b : U × U, (q.1, inclPair b) ∈ R ∧ (b, q.2) ∈ ZU}
    have hZ : IsCompatibleRelation ((oneOperationAlgebra w).prod (oneOperationAlgebra w))
        (oneOperationAlgebra (fun x : Fin m → ZMod p => ∑ i, x i)) Z := by
      intro s xs hxs
      choose ys hRs hZUs using hxs
      exact ⟨((oneOperationAlgebra wU).prod (oneOperationAlgebra wU)).op s ys,
        hR.2.2.1 s (fun i => ((xs i).1, inclPair (ys i))) hRs,
        hZU s (fun i => (ys i, (xs i).2)) hZUs⟩
    have hle : leftProjection Z ⊆ ω := by
      intro q hq
      obtain ⟨z, b, hb, _⟩ := mem_leftProjection.mp hq
      rw [← hleft]
      exact mem_leftProjection.mpr ⟨inclPair b, hb⟩
    have hstrict : leftProjection Z ∈ strictExtensions (⊥ : Congruence (oneOperationAlgebra w)) := by
      obtain ⟨⟨x, y⟩, hxy, hne'⟩ := Set.exists_of_ssubset (strictExtensions_bot_iff.mp hVstrict).2
      obtain ⟨z, hz⟩ := mem_leftProjection.mp (hZUproj.symm ▸ hxy)
      have hxyω : (x.val, y.val) ∈ ω := hV.1.2 hxy
      apply strictExtensions_bot_iff.mpr
      refine ⟨leftProjection_compatible hZ, ?_, ?_⟩
      · rintro ⟨c, d⟩ (hcd : c = d)
        subst d
        have hx : (x, x) ∈ V := (strictExtensions_bot_iff.mp hVstrict).2.le rfl
        obtain ⟨z', hz'⟩ := mem_leftProjection.mp (hZUproj.symm ▸ hx)
        exact mem_leftProjection.mpr ⟨z', (x, x), fullDiagonal_mem hdiag c x.val, hz'⟩
      · intro h
        have hz' : (x.val, y.val) ∈ leftProjection Z :=
          mem_leftProjection.mpr ⟨z, (x, y), hrefl _ hxyω, hz⟩
        exact hne' (Subtype.val_injective (h hz'))
    refine ⟨p, hp, hm1, Z, hZ, hle.antisymm (hmin.2 _ hstrict hle), ?_⟩
    intro a b z hz
    obtain ⟨⟨x, y⟩, hxy, hZxy⟩ := hz
    exact (Congruence.bot_rel_iff a b).symm.trans <|
      (hR.2.2.2.2.2.2 _ _ hxy).trans <|
        (Congruence.bot_rel_iff x.val y.val).trans <|
          Subtype.val_injective.eq_iff.trans (hZUzero x y z hZxy)

/-- A full-diagonal self-bridge with a minimal first projection yields a
compatible prime-field witness for its congruence. -/
theorem primeWitness {A : Type u} [Finite A] {m : ℕ} (w : (Fin m → A) → A)
    (σ : Congruence (oneOperationAlgebra w)) (R : Set ((A × A) × (A × A)))
    (hm : 3 ≤ m) (hw : IsSpecialWNU w) (hR : IsBridge σ σ R)
    (hdiag : HasFullDiagonal R) (hmin : IsMinimalExtension σ (leftProjection R)) :
    ∃ p : ℕ, p.Prime ∧ m ≡ 1 [MOD p] ∧
      let F := oneOperationAlgebra (fun x : Fin m → ZMod p => ∑ i, x i)
      ∃ Z : Set ((A × A) × ZMod p),
        IsCompatibleRelation ((oneOperationAlgebra w).prod (oneOperationAlgebra w)) F Z ∧
        leftProjection Z = leftProjection R ∧
        ∀ a b z, ((a, b), z) ∈ Z → (σ a b ↔ z = 0) := by
  let wQ := σ.quotientAlgebra.op ()
  have hwQ : IsSpecialWNU wQ :=
    specialWNU_of_surjective hw σ.quotientMap_surjective (σ.quotientMap.map_op ())
  let RQ := quotientBridgeMap σ σ '' R
  let ωQ := leftProjection RQ
  have hsat := hR.2.2.2.1
  have hRQ : IsBridge (⊥ : Congruence σ.quotientAlgebra)
      (⊥ : Congruence σ.quotientAlgebra) RQ :=
    (isBridge_quotient_image_iff hsat).2 hR
  have hQdiag : HasFullDiagonal RQ := (hasFullDiagonal_quotient_image_iff hsat).2 hdiag
  have hωQpre : quotientPairMap σ σ ⁻¹' ωQ = leftProjection R := by
    change quotientPairMap σ σ ⁻¹' leftProjection (quotientBridgeMap σ σ '' R) = _
    rw [leftProjection_quotientBridge_image]
    exact IsSaturated.preimage_image_eq hR.leftProjection_mem_strictExtensions.2.1
  have hQmin : IsMinimalExtension (⊥ : Congruence σ.quotientAlgebra) ωQ :=
    (isMinimalExtension_quotient_iff σ ωQ).2 (hωQpre.symm ▸ hmin)
  obtain ⟨hN, hNleft, hNright, hNrefl, _, _⟩ := normalizeRight hRQ
  obtain ⟨p, hp, hm1, ZQ, hZQ, hZQproj, hZQzero⟩ :=
    primeWitness_normalized hm _ rfl wQ ωQ (commonRight RQ) hwQ hQmin hN
      hNleft hNright hQdiag.commonRight hNrefl
  let F := oneOperationAlgebra (fun x : Fin m → ZMod p => ∑ i, x i)
  let f := productHom (quotientPairMap σ σ) (Hom.id F)
  let Z := f ⁻¹' ZQ
  refine ⟨p, hp, hm1, Z, f.isSubuniverse_preimage hZQ, ?_, ?_⟩
  · ext q
    rw [mem_leftProjection]
    change (∃ z, (quotientPairMap σ σ q, z) ∈ ZQ) ↔ q ∈ leftProjection R
    rw [← mem_leftProjection, hZQproj]
    exact Set.ext_iff.mp hωQpre q
  · intro a b z hz
    exact (σ.quotientMap_eq_iff a b).symm.trans (hZQzero _ _ z hz)

end TopicsUA.CSP.Bridges
