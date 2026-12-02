import Batteries.Tactic.OpenPrivate
import Mathlib.Order.Preorder.Finite
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.ExistenceOfDividingStep
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.RetainedLinking

/-! Existence of dividing congruences and of proper strong steps (SA06). -/

namespace TopicsUA.CSP.Strong

open UniversalAlgebra
open OperationIdentitiesSpec (signature)

open private commonNeighbors commonNeighbors_symm compatible_commonNeighbors
  iteratedCommonNeighbors iteratedCommonNeighbors_refl
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Restrictions.LinkedFullNeighbors

open private quotientSquareRelation compatible_quotientSquareRelation
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.RetainedLinking

universe u

variable {n : ℕ} {A : Type u} {M : Algebra (signature n) A} {B : Set A}

private theorem noProperRestrictions_of_surjective [Finite A] {Y : Type u} [Finite Y]
    {N : Algebra (signature n) Y} (f : Hom M N) (hf : Function.Surjective f)
    (hM : IsStrongAmbient M ())
    (hBA : HasNoProperBinaryAbsorber M) (hCenter : HasNoProperCenter M ()) :
    HasNoProperBinaryAbsorber N ∧ HasNoProperCenter N () := by
  constructor
  · rintro K ⟨hK, hne, t, ht⟩
    obtain ⟨hpre, hprene, hpret⟩ :=
      binaryAbsorption_preimage_of_surjective f hf hK hne ht
    exact hf.preimage_injective ((hBA _ ⟨hpre, hprene, t, hpret⟩).trans Set.preimage_univ.symm)
  · intro K hK hne
    have hpre := isCenter_preimage f (fun s => (hM.1 s).2) hM.2 hK (Or.inr hf)
    obtain ⟨b, hb⟩ := hne
    obtain ⟨a, rfl⟩ := hf b
    exact hf.preimage_injective ((hCenter _ hpre ⟨a, hb⟩).trans Set.preimage_univ.symm)

private def quotientImageTo (α η : Congruence M) (h : α ≤ η)
    (hB : IsSubuniverse M B) : Hom (quotientImageAlgebra α hB) (quotientImageAlgebra η hB) where
  toFun q := ⟨α.quotientTo η h q.val, by
    obtain ⟨a, ha, heq⟩ := q.property
    exact ⟨a, ha, (α.quotientTo_apply η h a).symm.trans (congrArg (α.quotientTo η h) heq)⟩⟩
  map_op' s a := Subtype.ext ((α.quotientTo η h).map_op s (fun i => (a i).val))

private theorem quotientImageTo_surjective (α η : Congruence M) (h : α ≤ η)
    (hB : IsSubuniverse M B) : Function.Surjective (quotientImageTo α η h hB) := by
  rintro ⟨_, a, ha, rfl⟩
  exact ⟨quotientImageMap α hB ⟨a, ha⟩, Subtype.ext (α.quotientTo_apply η h a)⟩

private theorem quotientImage_nontrivial_iff (σ : Congruence M) :
    Nontrivial (quotientImage σ B) ↔ ∃ a ∈ B, ∃ b ∈ B, ¬σ a b := by
  constructor
  · intro h
    obtain ⟨⟨_, a, ha, rfl⟩, ⟨_, b, hb, rfl⟩, hne⟩ := h.exists_pair_ne
    exact ⟨a, ha, b, hb, fun hab => hne (Subtype.ext ((σ.quotientMap_eq_iff a b).2 hab))⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    exact ⟨⟨⟨σ.quotientMap a, a, ha, rfl⟩, ⟨σ.quotientMap b, b, hb, rfl⟩,
      fun heq => hab ((σ.quotientMap_eq_iff a b).1 (congrArg Subtype.val heq))⟩⟩

/-- In a reflexive compatible relation the left linking equivalence is an
ambient congruence. Finite arity lets each operation use a common walk bound. -/
private def leftLinkingCongruence {Q : Set (A × A)} (hQ : IsCompatibleRelation M M Q)
    (hdiag : ∀ a : A, (a, a) ∈ Q) : Congruence M := by
  classical
  let P := commonNeighbors Q
  let T := iteratedCommonNeighbors P
  have hrefl (k : ℕ) (a : A) : (a, a) ∈ T k :=
    iteratedCommonNeighbors_refl (fun x => ⟨x, hdiag x⟩) k a
  have hsymm (k : ℕ) (a b : A) : (a, b) ∈ T k → (b, a) ∈ T k := by
    cases k <;> exact commonNeighbors_symm a b
  have hmono : Monotone T :=
    monotone_nat_of_le_succ (fun k p hp => ⟨p.2, hp, hrefl k p.2⟩)
  have hstage {a b : A} (hab : leftLinking Q a b) : ∃ k, (a, b) ∈ T k := by
    induction hab with
    | single h => exact ⟨0, h⟩
    | @tail b c _ hbc ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, b, hk, hsymm k b c (hmono (Nat.zero_le k) hbc)⟩
  have hlink (k : ℕ) {a b : A} (hab : (a, b) ∈ T k) : leftLinking Q a b := by
    induction k generalizing a b with
    | zero => exact .single hab
    | succ k ih =>
      obtain ⟨c, hac, hbc⟩ := hab
      exact (ih hac).trans (ih (hsymm k b c hbc))
  have hcompat (k : ℕ) : IsCompatibleRelation M M (T k) := by
    induction k with
    | zero => exact compatible_commonNeighbors hQ
    | succ k ih => exact compatible_commonNeighbors ih
  refine Congruence.ofSetoid ⟨leftLinking Q, ⟨?_, ?_, fun h₁ h₂ => h₁.trans h₂⟩⟩ ?_
  · exact fun a => .single ⟨a, hdiag a, hdiag a⟩
  · intro a b hab
    obtain ⟨k, hk⟩ := hstage hab
    exact hlink k (hsymm k a b hk)
  · intro s a b hab
    choose k hk using fun i => hstage (hab i)
    exact hlink (Finset.univ.sup k)
      (hcompat _ s (fun i => (a i, b i))
        (fun i => hmono (Finset.le_sup (Finset.mem_univ i)) (hk i)))

private theorem le_leftLinkingCongruence {Q : Set (A × A)}
    (hQ : IsCompatibleRelation M M Q) (hdiag : ∀ a : A, (a, a) ∈ Q) :
    Q ⊆ Bridges.congruenceGraph (leftLinkingCongruence hQ hdiag) := by
  rintro ⟨a, b⟩ hab
  change leftLinking Q a b
  exact .single ⟨b, hab, hdiag b⟩

private theorem restrictedLinking_reachable (σ : Congruence M) (hB : IsSubuniverse M B)
    {Q : Set (A × A)} {a b : A} (h : leftLinking (Q ∩ (B ×ˢ B)) a b) :
    ∀ (ha : a ∈ B) (hb : b ∈ B),
      (bipartiteGraph (quotientSquareRelation σ hB Q)).Reachable
        (.inl (quotientImageMap σ hB ⟨a, ha⟩)) (.inl (quotientImageMap σ hB ⟨b, hb⟩)) := by
  have step {x y : A} (hx : x ∈ B) (hy : y ∈ B)
      (hxy : ∃ c, (x, c) ∈ Q ∩ (B ×ˢ B) ∧ (y, c) ∈ Q ∩ (B ×ˢ B)) :
      (bipartiteGraph (quotientSquareRelation σ hB Q)).Reachable
        (.inl (quotientImageMap σ hB ⟨x, hx⟩)) (.inl (quotientImageMap σ hB ⟨y, hy⟩)) := by
    obtain ⟨c, hxc, hyc⟩ := hxy
    let q := quotientImageMap σ hB ⟨c, hxc.2.2⟩
    have hxq : (bipartiteGraph (quotientSquareRelation σ hB Q)).Adj
        (.inl (quotientImageMap σ hB ⟨x, hx⟩)) (.inr q) :=
      ⟨⟨x, hx⟩, ⟨c, hxc.2.2⟩, rfl, rfl, hxc.1⟩
    have hqy : (bipartiteGraph (quotientSquareRelation σ hB Q)).Adj
        (.inr q) (.inl (quotientImageMap σ hB ⟨y, hy⟩)) :=
      ⟨⟨y, hy⟩, ⟨c, hyc.2.2⟩, rfl, rfl, hyc.1⟩
    exact hxq.reachable.trans hqy.reachable
  induction h with
  | single h => exact fun ha hb => step ha hb h
  | @tail b c _ hbc ih =>
    intro ha hc
    obtain ⟨d, hbd, hcd⟩ := hbc
    exact (ih ha hbd.2.1).trans (step hbd.2.1 hc ⟨d, hbd, hcd⟩)

/-- A reflexive saturated extension with full ambient linking on the quotient
image contains the entire restricted square. -/
private theorem square_subset_of_full_linking [Finite A] {Q : Set (A × A)}
    (hB : IsSubuniverse M B) (hStrong : IsStrong M () B) (σ : Congruence M)
    (hQ : IsCompatibleRelation M M Q) (hSat : Bridges.IsSaturated σ σ Q)
    (hDiag : ∀ a : A, (a, a) ∈ Q)
    (hBA : HasNoProperBinaryAbsorber (quotientImageAlgebra σ hB))
    (hCenter : HasNoProperCenter (quotientImageAlgebra σ hB) ())
    (hLink : ∀ a ∈ B, ∀ b ∈ B, leftLinking Q a b) :
    B ×ˢ B ⊆ Q := by
  obtain ⟨chain⟩ := hStrong
  have hBne : B.Nonempty := chain.last ▸ (chain.subalgebra (Fin.last chain.length)).2
  obtain ⟨a₀, ha₀⟩ := hBne
  let U := quotientImage σ B
  let T := quotientSquareRelation σ hB Q
  let f := quotientImageMap σ hB
  let q₀ : U := f ⟨a₀, ha₀⟩
  let : Nonempty U := ⟨q₀⟩
  have hf := quotientImageMap_surjective σ hB
  have hSub : IsSubdirect Q :=
    (isSubdirect_iff Q).2 ⟨fun a => ⟨a, hDiag a⟩, fun a => ⟨a, hDiag a⟩⟩
  have hNe : (Q ∩ (B ×ˢ B)).Nonempty :=
    ⟨(a₀, a₀), hDiag a₀, ha₀, ha₀⟩
  have hLink' := retainedLinking σ hB hQ hSub ⟨chain⟩ ⟨chain⟩ hNe hBA hCenter (by
    intro q q'
    obtain ⟨a, rfl⟩ := hf q
    obtain ⟨b, rfl⟩ := hf q'
    exact ⟨a.val, a.property, b.val, b.property, rfl, rfl, hLink _ a.property _ b.property⟩)
  have hTdiag (q : U) : (q, q) ∈ T := by
    obtain ⟨a, rfl⟩ := hf q
    exact ⟨a, a, rfl, rfl, hDiag a.val⟩
  have hTsub : IsSubdirect T :=
    (isSubdirect_iff T).2 ⟨fun q => ⟨q, hTdiag q⟩, fun q => ⟨q, hTdiag q⟩⟩
  have hReach (q q' : U) : (bipartiteGraph T).Reachable (.inl q) (.inl q') := by
    obtain ⟨a, ha, b, hb, hea, heb, hab⟩ := hLink' q q'
    have hqa : f ⟨a, ha⟩ = q := Subtype.ext hea
    have hqb : f ⟨b, hb⟩ = q' := Subtype.ext heb
    rw [← hqa, ← hqb]
    exact restrictedLinking_reachable σ hB hab ha hb
  have hTlinked : IsLinked T := by
    apply (bipartiteGraph T).connected_iff_exists_forall_reachable.2
    refine ⟨.inl q₀, ?_⟩
    rintro (q | q)
    · exact hReach q₀ q
    · have hAdj : (bipartiteGraph T).Adj (.inl q) (.inr q) := hTdiag q
      exact (hReach q₀ q).trans hAdj.reachable
  have hU := (show IsStrongAmbient M () from chain.ambient).quotientImage σ hB
  have hIdem (s : (signature n).Symbol) := (hU.1 s).2
  obtain ⟨hne, -, hC⟩ := linked_fullColumns hIdem hIdem hU.2 hU.2 hBA hCenter
    (compatible_quotientSquareRelation σ hB hQ) hTsub hTlinked
  have hFull := hCenter _ hC hne
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  have hbFull : f ⟨b, hb⟩ ∈ ({q : U | ∀ p, (p, q) ∈ T} : Set U) :=
    hFull ▸ Set.mem_univ _
  obtain ⟨a', b', hea, heb, hab⟩ := hbFull (f ⟨a, ha⟩)
  exact hSat ((σ.quotientMap_eq_iff _ _).1 (congrArg Subtype.val hea))
    ((σ.quotientMap_eq_iff _ _).1 (congrArg Subtype.val heb)) hab

theorem exists_dividingCongruence : ExistenceOfDividingStepSpec.existsDividingCongruence := by
  classical
  intro n A _ M B hB α hStrong hαnt hαBA hαCenter
  obtain ⟨chain⟩ := hStrong
  have hM : IsStrongAmbient M () := chain.ambient
  let Eligible : Set (Congruence M) := {θ | α ≤ θ ∧ Nontrivial (quotientImage θ B)}
  have hinj : Function.Injective (Bridges.congruenceGraph (M := M)) := by
    intro θ φ h
    exact Congruence.ext (fun a b => Set.ext_iff.mp h (a, b))
  let : Finite (Congruence M) := Finite.of_injective _ hinj
  obtain ⟨η, hηmax⟩ := Eligible.toFinite.exists_maximal ⟨α, le_rfl, hαnt⟩
  obtain ⟨hαη, hηnt⟩ := hηmax.1
  obtain ⟨hηBA, hηCenter⟩ := noProperRestrictions_of_surjective
    (quotientImageTo α η hαη hB) (quotientImageTo_surjective α η hαη hB)
    (hM.quotientImage α hB) hαBA hαCenter
  have hFull {Q : Set (A × A)} (hQ : Q ∈ Bridges.strictExtensions η) : B ×ˢ B ⊆ Q := by
    have hDiag (a : A) : (a, a) ∈ Q := hQ.2.2.le (η.toSetoid.refl a)
    let θ := leftLinkingCongruence hQ.1 hDiag
    have hQθ := le_leftLinkingCongruence hQ.1 hDiag
    have hηθ : η < θ := lt_of_le_not_ge
      (by
        intro a b hab
        exact hQθ (hQ.2.2.le (show (a, b) ∈ Bridges.congruenceGraph η from hab))) (by
        intro h
        exact hQ.2.2.not_ge (fun _ hp => h (hQθ hp)))
    have hlink (a : A) (ha : a ∈ B) (b : A) (hb : b ∈ B) : leftLinking Q a b := by
      change θ a b
      by_contra hab
      have hnt := (quotientImage_nontrivial_iff (B := B) θ).2 ⟨a, ha, b, hb, hab⟩
      exact hηθ.not_ge (hηmax.2 ⟨hαη.trans hηθ.le, hnt⟩ hηθ.le)
    exact square_subset_of_full_linking hB ⟨chain⟩ η hQ.1 hQ.2.1 hDiag hηBA hηCenter hlink
  have hSquare : B ×ˢ B ⊆ leastExtension η := Set.subset_sInter (fun _ hQ => hFull hQ)
  obtain ⟨a, ha, b, hb, hab⟩ := (quotientImage_nontrivial_iff η).1 hηnt
  have hirr : Bridges.IsIrreducible η := by
    apply (Bridges.isIrreducible_iff_sInter η).2
    refine ⟨?_, lt_of_le_not_ge (Set.subset_sInter (fun _ hQ => hQ.2.2.le)) ?_⟩
    · intro h
      exact hab ((Set.ext_iff.mp h (a, b)).2 (Set.mem_univ _))
    · intro h
      exact hab (h (hSquare (show (a, b) ∈ B ×ˢ B from ⟨ha, hb⟩)))
  exact ⟨η, hαη, hM, hirr, hSquare, hB, hηnt, hηBA, hηCenter⟩

private theorem subtype_image_proper {K : Set B} (hB : IsSubuniverse M B)
    (hK : IsSubuniverse hB.algebra K) (hne : K.Nonempty) (hproper : K ≠ Set.univ) :
    IsProperSubalgebraOf M (Subtype.val '' K) B := by
  have hsub : Subtype.val '' K ⊆ B := by
    rintro _ ⟨b, _, rfl⟩
    exact b.property
  refine ⟨⟨hB.inclusion.isSubuniverse_image hK, hne.image _⟩, lt_of_le_not_ge hsub ?_⟩
  intro hrev
  apply hproper
  apply Set.eq_univ_of_forall
  intro b
  obtain ⟨a, ha, heq⟩ := hrev b.property
  exact (Subtype.ext heq : a = b) ▸ ha

theorem exists_properStrongStep : ExistenceOfDividingStepSpec.existsProperStrongStep := by
  classical
  intro n A _ M B hStrong hnt
  obtain ⟨chain⟩ := hStrong
  have hB : IsSubuniverse M B := chain.last ▸ (chain.subalgebra (Fin.last chain.length)).1
  have hBne : B.Nonempty := chain.last ▸ (chain.subalgebra (Fin.last chain.length)).2
  have hM : IsStrongAmbient M () := chain.ambient
  by_cases hBA : HasNoProperBinaryAbsorber hB.algebra
  · by_cases hCenter : HasNoProperCenter hB.algebra ()
    · have hbot : Nontrivial (quotientImage (⊥ : Congruence M) B) := by
        obtain ⟨a, b, hab⟩ := hnt.exists_pair_ne
        apply (quotientImage_nontrivial_iff (⊥ : Congruence M)).2
        exact ⟨a.val, a.property, b.val, b.property,
          fun h => hab (Subtype.ext ((Congruence.bot_rel_iff _ _).1 h))⟩
      obtain ⟨hBotBA, hBotCenter⟩ := noProperRestrictions_of_surjective
        (quotientImageMap (⊥ : Congruence M) hB) (quotientImageMap_surjective _ hB)
        (hM.subuniverse hB) hBA hCenter
      obtain ⟨σ, -, hσ⟩ :=
        exists_dividingCongruence hB (⊥ : Congruence M) ⟨chain⟩ hbot hBotBA hBotCenter
      obtain ⟨b, hb⟩ := hBne
      let C : Set A := B ∩ σ.quotientMap ⁻¹' {σ.quotientMap b}
      have hCne : C.Nonempty := ⟨b, hb, rfl⟩
      have hCclass : IsDividingClass σ C B := ⟨σ.quotientMap b, rfl⟩
      refine ⟨C, Or.inr (Or.inr ⟨σ, ?_⟩)⟩
      rcases isLinear_or_isPolynomialType hσ.2.1 with hL | hPC
      · exact Or.inr (show IsDividingStep () .L σ C B from ⟨hσ, hL, hCne, hCclass⟩)
      · exact Or.inl (show IsDividingStep () .PC σ C B from ⟨hσ, hPC, hCne, hCclass⟩)
    · unfold HasNoProperCenter at hCenter
      push Not at hCenter
      obtain ⟨K, hK, hne, hproper⟩ := hCenter
      have hKclosed : IsSubuniverse hB.algebra K := by
        obtain ⟨_, _, _, _, _, N, R, hw, _, hR, _, rfl⟩ := hK
        apply fullRows_isSubuniverse (N := N) _ hR
        intro s
        cases s
        exact hw.1.2.1
      let C : Set A := Subtype.val '' K
      have hC := subtype_image_proper hB hKclosed hne hproper
      have hCin : CenterIn () hB C := by
        refine ⟨hC.2.le, ?_⟩
        change IsCenter hB.algebra () (Subtype.val ⁻¹' Subtype.val '' K)
        rw [Set.preimage_image_eq K Subtype.val_injective]
        exact hK
      exact ⟨C, Or.inr (Or.inl (show IsCenterStep M () C B from ⟨hM, hC, hB, hCin⟩))⟩
  · unfold HasNoProperBinaryAbsorber at hBA
    push Not at hBA
    obtain ⟨K, hK, hproper⟩ := hBA
    let C : Set A := Subtype.val '' K
    have hC := subtype_image_proper hB hK.1 hK.2.1 hproper
    have hCin : BinaryAbsorbsIn hB C := by
      refine ⟨hC.2.le, ?_⟩
      change IsBinaryAbsorber hB.algebra (Subtype.val ⁻¹' Subtype.val '' K)
      rw [Set.preimage_image_eq K Subtype.val_injective]
      exact hK
    exact ⟨C, Or.inl (show IsBAStep M () C B from ⟨hM, hC, hB, hCin⟩)⟩

end TopicsUA.CSP.Strong
