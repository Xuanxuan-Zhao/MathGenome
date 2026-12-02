import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Preorder.Finite
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.AbsorberRules
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.LinkedAbsorber
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.LinkedProduct

/-! Minimal absorbers in linked relations. -/

namespace TopicsUA.CSP

open UniversalAlgebra

universe s u v

variable {S : Signature.{s}} {A : Type u} {B : Type v}
  {M : Algebra S A} {N : Algebra S B} {R : Set (A × B)} {C U : Set A} {D V : Set B}

/-- An absorber that meets a minimal absorber contains it. -/
theorem IsMinimalAbsorber.subset_of_inter_nonempty
    (hC : IsMinimalAbsorber M C) (hU : Absorbs M U) (hne : (C ∩ U).Nonempty) : C ⊆ U :=
  Set.Subset.trans
    (hC.2 _ Set.inter_subset_left (hC.1.inter hU hne)) Set.inter_subset_right

theorem IsMinimalAbsorber.disjoint_or_eq {E : Set A}
    (hC : IsMinimalAbsorber M C) (hE : IsMinimalAbsorber M E) : Disjoint C E ∨ C = E := by
  by_cases h : Disjoint C E
  · exact Or.inl h
  · have hne : (C ∩ E).Nonempty := Set.not_disjoint_iff_nonempty_inter.mp h
    exact Or.inr (Set.Subset.antisymm (hC.subset_of_inter_nonempty hE.1 hne)
      (hE.subset_of_inter_nonempty hC.1 (by rwa [Set.inter_comm])))

theorem IsMinimalAbsorber.of_absorber (hC : IsSubuniverse M C) {E : Set C}
    (houter : Absorbs M C) (hE : IsMinimalAbsorber hC.algebra E) :
    IsMinimalAbsorber M (Subtype.val '' E) := by
  refine ⟨Absorbs.trans hC houter hE.1, ?_⟩
  intro F hFE hF
  have hpre : (Subtype.val ⁻¹' F : Set C).Nonempty := by
    obtain ⟨x, hx⟩ := hF.2.1
    obtain ⟨c, _, rfl⟩ := hFE hx
    exact ⟨c, hx⟩
  have hsub : (Subtype.val ⁻¹' F : Set C) ⊆ E := by
    intro c hc
    obtain ⟨d, hd, heq⟩ := hFE hc
    rwa [← Subtype.ext heq]
  rintro x ⟨c, hc, rfl⟩
  exact hE.2 _ hsub (hF.restrict hC hpre) hc

theorem Absorbs.exists_minimalAbsorber_subset [Finite A] (hU : Absorbs M U) :
    ∃ C ⊆ U, IsMinimalAbsorber M C := by
  classical
  let admissible : Set (Set A) := {C | C ⊆ U ∧ Absorbs M C}
  have hne : admissible.Nonempty := ⟨U, Set.Subset.rfl, hU⟩
  obtain ⟨C, hC⟩ := (Set.toFinite admissible).exists_minimal hne
  refine ⟨C, hC.1.1, hC.1.2, ?_⟩
  exact fun E hEC hE => hC.2 ⟨hEC.trans hC.1.1, hE⟩ hEC

/-- An intersection with a minimal rectangle, when nonempty, projects onto both factors. -/
theorem isSubdirect_restrict_minimalAbsorbers
    (hR : IsCompatibleRelation M N R) (hsub : IsSubdirect R)
    (hC : IsMinimalAbsorber M C) (hD : IsMinimalAbsorber N D)
    (hne : (R ∩ (C ×ˢ D)).Nonempty) :
    IsSubdirect {p : C × D | (p.1.val, p.2.val) ∈ R} := by
  obtain ⟨⟨a, b⟩, hab, ha, hb⟩ := hne
  have hleft := hC.subset_of_inter_nonempty (hD.1.leftNeighbors hR hsub)
    ⟨a, ha, b, hb, hab⟩
  have hright := hD.subset_of_inter_nonempty (hC.1.rightNeighbors hR hsub)
    ⟨b, hb, a, ha, hab⟩
  apply (isSubdirect_iff _).mpr
  constructor
  · intro c
    obtain ⟨b', hb', hcb'⟩ := hleft c.property
    exact ⟨⟨b', hb'⟩, hcb'⟩
  · intro d
    obtain ⟨a', ha', ha'd⟩ := hright d.property
    exact ⟨⟨a', ha'⟩, ha'd⟩

private theorem absorber_eq_univ (hC : IsMinimalAbsorber M C)
    {E : Set C} (hE : Absorbs hC.1.1.algebra E) : E = Set.univ := by
  have hsub : (Subtype.val '' E : Set A) ⊆ C := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hfull := hC.2 _ hsub (Absorbs.trans hC.1.1 hC.1 hE)
  apply Set.eq_univ_of_forall
  intro c
  obtain ⟨d, hd, heq⟩ := hfull c.property
  rwa [← Subtype.ext heq]

private theorem idempotent_subuniverse (hM : IsIdempotentAlgebra M)
    (hC : IsSubuniverse M C) : IsIdempotentAlgebra hC.algebra :=
  fun σ => ⟨(hM σ).1, fun c => Subtype.ext ((hM σ).2 c.val)⟩

private theorem commonTaylor_subuniverses (ht : HasCommonTaylorTerm M N)
    (hC : IsSubuniverse M C) (hD : IsSubuniverse N D) :
    HasCommonTaylorTerm hC.algebra hD.algebra := by
  obtain ⟨n, t, hM, hN, hwords⟩ := ht
  refine ⟨n, t, ⟨hM.1, satisfiesIdentity_subuniverse hC hM.2⟩,
    ⟨hN.1, satisfiesIdentity_subuniverse hD hN.2⟩, ?_⟩
  intro i
  obtain ⟨l, r, hd, hl, hr⟩ := hwords i
  exact ⟨l, r, hd, satisfiesIdentity_subuniverse hC hl, satisfiesIdentity_subuniverse hD hr⟩

/-- An absorber of the original relation lying inside a minimal rectangle fills that rectangle. -/
private theorem rectangle_eq_image_of_absorbs [Finite A] [Finite B]
    (hR : IsCompatibleRelation M N R) (hM : IsIdempotentAlgebra M) (hN : IsIdempotentAlgebra N)
    (ht : HasCommonTaylorTerm M N) (hsub : IsSubdirect R) (hlink : IsLinked R)
    (hC : IsMinimalAbsorber M C) (hD : IsMinimalAbsorber N D)
    {L : Set R} (hL : Absorbs hR.algebra L) (hinside : L ⊆ {p : R | p.val ∈ C ×ˢ D}) :
    C ×ˢ D ⊆ (Subtype.val '' L : Set (A × B)) := by
  let Q : Set (A × B) := Subtype.val '' L
  have hQ : Q ⊆ C ×ˢ D := by
    rintro _ ⟨z, hz, rfl⟩
    exact hinside hz
  have hfst : Prod.fst '' Q = C := by
    let f := (Hom.prodFst M N).comp hR.inclusion
    have hproj : f '' L = Prod.fst '' Q := (Set.image_image Prod.fst Subtype.val L).symm
    have habs := hL.map f hsub.1
    rw [hproj] at habs
    have hle : Prod.fst '' Q ⊆ C := by
      rintro _ ⟨p, hp, rfl⟩
      exact (hQ hp).1
    exact hle.antisymm (hC.2 _ hle habs)
  have hsnd : Prod.snd '' Q = D := by
    let f := (Hom.prodSnd M N).comp hR.inclusion
    have hproj : f '' L = Prod.snd '' Q := (Set.image_image Prod.snd Subtype.val L).symm
    have habs := hL.map f hsub.2
    rw [hproj] at habs
    have hle : Prod.snd '' Q ⊆ D := by
      rintro _ ⟨p, hp, rfl⟩
      exact (hQ hp).2
    exact hle.antisymm (hD.2 _ hle habs)
  let left (a : (Prod.fst '' Q : Set A)) : C := ⟨a.val, hfst ▸ a.property⟩
  let right (b : (Prod.snd '' Q : Set B)) : D := ⟨b.val, hsnd ▸ b.property⟩
  let T : Set (C × D) := {p | (p.1.val, p.2.val) ∈ Q}
  let i := ((hC.1.1.inclusion).comp (Hom.prodFst hC.1.1.algebra hD.1.1.algebra)).prodLift
    ((hD.1.1.inclusion).comp (Hom.prodSnd hC.1.1.algebra hD.1.1.algebra))
  have hclosed : IsCompatibleRelation hC.1.1.algebra hD.1.1.algebra T :=
    i.isSubuniverse_preimage (hR.inclusion.isSubuniverse_image hL.1)
  have honto : IsSubdirect T := by
    apply (isSubdirect_iff T).mpr
    constructor
    · intro c
      obtain ⟨p, hp, heq⟩ : c.val ∈ Prod.fst '' Q := hfst.symm ▸ c.property
      refine ⟨⟨p.2, (hQ hp).2⟩, ?_⟩
      change (c.val, p.2) ∈ Q
      rwa [← heq, Prod.eta]
    · intro d
      obtain ⟨p, hp, heq⟩ : d.val ∈ Prod.snd '' Q := hsnd.symm ▸ d.property
      refine ⟨⟨p.1, (hQ hp).1⟩, ?_⟩
      change (p.1, d.val) ∈ Q
      rwa [← heq, Prod.eta]
  let g : bipartiteGraph (relationOnProjections Q) →g bipartiteGraph T :=
    ⟨Sum.map left right, by
      intro a b hab
      cases a <;> cases b <;> exact hab⟩
  have hg : Function.Surjective g :=
    Sum.map_surjective.mpr
      ⟨fun c => ⟨⟨c.val, hfst.symm ▸ c.property⟩, Subtype.ext rfl⟩,
        fun d => ⟨⟨d.val, hsnd.symm ▸ d.property⟩, Subtype.ext rfl⟩⟩
  have hlinkQ : IsLinked (relationOnProjections Q) :=
    isLinked_absorber hR hM hN ((isLinked_relationOnProjections_iff R hsub).mpr hlink) hL
  have hlinkT : IsLinked T := hlinkQ.map g hg
  let _ : Nonempty C := hC.1.2.1.to_subtype
  let _ : Nonempty D := hD.1.2.1.to_subtype
  have hfull := eq_univ_of_linked_subdirect _ _ T
    (idempotent_subuniverse hM hC.1.1) (idempotent_subuniverse hN hD.1.1)
    (commonTaylor_subuniverses ht hC.1.1 hD.1.1) (fun _ => absorber_eq_univ hC)
    (fun _ => absorber_eq_univ hD) hclosed honto hlinkT
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  change (⟨a, ha⟩, ⟨b, hb⟩) ∈ T
  rw [hfull]
  exact Set.mem_univ _

theorem minimalAbsorber_rectangle {S : Signature.{s}} {A : Type u} {B : Type v}
    [Finite A] [Finite B] {M : Algebra S A} {N : Algebra S B} {R : Set (A × B)}
    {C : Set A} {D : Set B}
    (hR : IsCompatibleRelation M N R) (hM : IsIdempotentAlgebra M) (hN : IsIdempotentAlgebra N)
    (ht : HasCommonTaylorTerm M N) (hsub : IsSubdirect R) (hlink : IsLinked R)
    (hC : IsMinimalAbsorber M C) (hD : IsMinimalAbsorber N D)
    (hne : (R ∩ (C ×ˢ D)).Nonempty) :
    C ×ˢ D ⊆ R ∧ IsMinimalAbsorber hR.algebra {p : R | p.val ∈ C ×ˢ D} := by
  let L : Set R := {p | p.val ∈ C ×ˢ D}
  have hL : Absorbs hR.algebra L :=
    absorbs_binary_restrict hR hC.1 hD.1 (by
      obtain ⟨p, hp, hCD⟩ := hne
      exact ⟨⟨p, hp⟩, hCD⟩)
  have hfill := rectangle_eq_image_of_absorbs hR hM hN ht hsub hlink hC hD hL
  refine ⟨?_, hL, ?_⟩
  · intro p hp
    obtain ⟨z, _, rfl⟩ := hfill Set.Subset.rfl hp
    exact z.property
  · intro K hKL hK z hz
    obtain ⟨w, hw, heq⟩ := rectangle_eq_image_of_absorbs hR hM hN ht hsub hlink hC hD hK hKL
      (show z.val ∈ C ×ˢ D from hz)
    rwa [← Subtype.ext heq]

theorem exists_neighboring_minimalAbsorbers {S : Signature.{s}} {A : Type u} {B : Type v}
    [Finite A] [Finite B] {M : Algebra S A} {N : Algebra S B} {R : Set (A × B)}
    (hR : IsCompatibleRelation M N R) (hM : IsIdempotentAlgebra M) (hN : IsIdempotentAlgebra N)
    (ht : HasCommonTaylorTerm M N) (hsub : IsSubdirect R) (hlink : IsLinked R) :
    (∀ C : Set A, IsMinimalAbsorber M C →
      ∃ D : Set B, IsMinimalAbsorber N D ∧ C ×ˢ D ⊆ R) ∧
    (∀ D : Set B, IsMinimalAbsorber N D →
      ∃ C : Set A, IsMinimalAbsorber M C ∧ C ×ˢ D ⊆ R) := by
  constructor
  · intro C hC
    obtain ⟨D, hDsub, hD⟩ := (hC.1.rightNeighbors hR hsub).exists_minimalAbsorber_subset
    obtain ⟨b, hb⟩ := hD.1.2.1
    obtain ⟨a, ha, hab⟩ := hDsub hb
    exact ⟨D, hD, (minimalAbsorber_rectangle hR hM hN ht hsub hlink hC hD
      ⟨(a, b), hab, ha, hb⟩).1⟩
  · intro D hD
    obtain ⟨C, hCsub, hC⟩ := (hD.1.leftNeighbors hR hsub).exists_minimalAbsorber_subset
    obtain ⟨a, ha⟩ := hC.1.2.1
    obtain ⟨b, hb, hab⟩ := hCsub ha
    exact ⟨C, hC, (minimalAbsorber_rectangle hR hM hN ht hsub hlink hC hD
      ⟨(a, b), hab, ha, hb⟩).1⟩

/-- Any two vertices in minimal absorbers can be joined using only such vertices. -/
theorem exists_walk_through_minimalAbsorbers {S : Signature.{s}} {A : Type u} {B : Type v}
    [Finite A] [Finite B] {M : Algebra S A} {N : Algebra S B} {R : Set (A × B)}
    (hR : IsCompatibleRelation M N R) (hM : IsIdempotentAlgebra M) (hN : IsIdempotentAlgebra N)
    (ht : HasCommonTaylorTerm M N) (hsub : IsSubdirect R) (hlink : IsLinked R) :
    let inMinimal : A ⊕ B → Prop :=
      Sum.elim (fun a => ∃ C : Set A, IsMinimalAbsorber M C ∧ a ∈ C)
        (fun b => ∃ D : Set B, IsMinimalAbsorber N D ∧ b ∈ D)
    ∀ a b : A ⊕ B, inMinimal a → inMinimal b →
      ∃ p : (bipartiteGraph R).Walk a b, ∀ z ∈ p.support, inMinimal z := by
  intro inMinimal
  let G := bipartiteGraph R
  let staysInMinimal (x y : A ⊕ B) : Prop :=
    ∃ p : G.Walk x y, ∀ z ∈ p.support, inMinimal z
  have prepend {x y z : A ⊕ B} (hxy : G.Adj x y) (hx : inMinimal x)
      (h : staysInMinimal y z) : staysInMinimal x z := by
    obtain ⟨p, hp⟩ := h
    refine ⟨.cons hxy p, ?_⟩
    intro w hw
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    exact hw.elim (fun heq => heq ▸ hx) (hp w)
  have nilWalk {x : A ⊕ B} (hx : inMinimal x) : staysInMinimal x x :=
    ⟨.nil, fun _ hw => (List.mem_singleton.mp hw) ▸ hx⟩
  have hneighbor := exists_neighboring_minimalAbsorbers hR hM hN ht hsub hlink
  have hrect {C : Set A} {D : Set B} (hC : IsMinimalAbsorber M C)
      (hD : IsMinimalAbsorber N D) (hne : (R ∩ (C ×ˢ D)).Nonempty) : C ×ˢ D ⊆ R :=
    (minimalAbsorber_rectangle hR hM hN ht hsub hlink hC hD hne).1
  -- Propagate the starting absorber along the original walk.
  -- On return, choose a minimal absorber inside its intersection with the reverse neighbor image.
  let liftFrom (x y : A ⊕ B) : Prop :=
    x.elim
      (fun a => ∀ U : Set A, Absorbs M U → a ∈ U →
        ∃ C ⊆ U, IsMinimalAbsorber M C ∧ ∀ c ∈ C, staysInMinimal (.inl c) y)
      (fun b => ∀ V : Set B, Absorbs N V → b ∈ V →
        ∃ D ⊆ V, IsMinimalAbsorber N D ∧ ∀ d ∈ D, staysInMinimal (.inr d) y)
  have liftWalk {x y : A ⊕ B} (p : G.Walk x y) (hy : inMinimal y) : liftFrom x y := by
    induction p with
    | nil =>
      rename_i x
      cases x with
      | inl a =>
        obtain ⟨C, hC, ha⟩ := hy
        intro U hU haU
        obtain ⟨D, hD, hCD⟩ := hneighbor.1 C hC
        obtain ⟨d, hd⟩ := hD.1.2.1
        refine ⟨C, hC.subset_of_inter_nonempty hU ⟨a, ha, haU⟩, hC, fun c hc => ?_⟩
        exact prepend (show G.Adj (.inl c) (.inr d) from hCD ⟨hc, hd⟩) ⟨C, hC, hc⟩
          (prepend (show G.Adj (.inr d) (.inl a) from hCD ⟨ha, hd⟩) ⟨D, hD, hd⟩ (nilWalk ⟨C, hC, ha⟩))
      | inr b =>
        obtain ⟨D, hD, hb⟩ := hy
        intro V hV hbV
        obtain ⟨C, hC, hCD⟩ := hneighbor.2 D hD
        obtain ⟨c, hc⟩ := hC.1.2.1
        refine ⟨D, hD.subset_of_inter_nonempty hV ⟨b, hb, hbV⟩, hD, fun d hd => ?_⟩
        exact prepend (show G.Adj (.inr d) (.inl c) from hCD ⟨hc, hd⟩) ⟨D, hD, hd⟩
          (prepend (show G.Adj (.inl c) (.inr b) from hCD ⟨hc, hb⟩) ⟨C, hC, hc⟩ (nilWalk ⟨D, hD, hb⟩))
    | @cons x z y hxz _ ih =>
      cases x with
      | inl a =>
        cases z with
        | inl _ => exact False.elim hxz
        | inr b =>
          intro U hU ha
          obtain ⟨D, hDU, hD, hw⟩ := ih hy (rightNeighbors R U) (hU.rightNeighbors hR hsub) ⟨a, ha, hxz⟩
          have hne : (U ∩ leftNeighbors R D).Nonempty := by
            obtain ⟨d, hd⟩ := hD.1.2.1
            obtain ⟨c, hc, hcd⟩ := hDU hd
            exact ⟨c, hc, d, hd, hcd⟩
          obtain ⟨C, hCU, hC⟩ :=
            (hU.inter (hD.1.leftNeighbors hR hsub) hne).exists_minimalAbsorber_subset
          obtain ⟨c, hc⟩ := hC.1.2.1
          obtain ⟨d, hd, hcd⟩ := (hCU hc).2
          have hCD := hrect hC hD ⟨(c, d), hcd, hc, hd⟩
          refine ⟨C, hCU.trans Set.inter_subset_left, hC, fun c' hc' => ?_⟩
          exact prepend (show G.Adj (.inl c') (.inr d) from hCD ⟨hc', hd⟩) ⟨C, hC, hc'⟩ (hw d hd)
      | inr b =>
        cases z with
        | inr _ => exact False.elim hxz
        | inl a =>
          intro V hV hb
          obtain ⟨C, hCV, hC, hw⟩ := ih hy (leftNeighbors R V) (hV.leftNeighbors hR hsub) ⟨b, hb, hxz⟩
          have hne : (V ∩ rightNeighbors R C).Nonempty := by
            obtain ⟨c, hc⟩ := hC.1.2.1
            obtain ⟨d, hd, hcd⟩ := hCV hc
            exact ⟨d, hd, c, hc, hcd⟩
          obtain ⟨D, hDV, hD⟩ :=
            (hV.inter (hC.1.rightNeighbors hR hsub) hne).exists_minimalAbsorber_subset
          obtain ⟨d, hd⟩ := hD.1.2.1
          obtain ⟨c, hc, hcd⟩ := (hDV hd).2
          have hCD := hrect hC hD ⟨(c, d), hcd, hc, hd⟩
          refine ⟨D, hDV.trans Set.inter_subset_left, hD, fun d' hd' => ?_⟩
          exact prepend (show G.Adj (.inr d') (.inl c) from hCD ⟨hc, hd'⟩) ⟨D, hD, hd'⟩ (hw c hc)
  intro a b ha hb
  have hconnected : G.Connected := hlink
  obtain ⟨p⟩ := hconnected.preconnected a b
  have hlift := liftWalk p hb
  cases a with
  | inl a =>
    obtain ⟨C, hC, ha⟩ := ha
    obtain ⟨E, hEC, hE, hw⟩ := hlift C hC.1 ha
    exact hw a (hC.2 E hEC hE.1 ha)
  | inr a =>
    obtain ⟨D, hD, ha⟩ := ha
    obtain ⟨E, hED, hE, hw⟩ := hlift D hD.1 ha
    exact hw a (hD.2 E hED hE.1 ha)

end TopicsUA.CSP
