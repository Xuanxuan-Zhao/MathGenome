import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Bridges.Basic
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Absorption

/-! The common bridge interface works for algebras in any shared signature.
For the CSP algebras the signature has just the designated WNU symbol. -/

namespace TopicsUA.CSP.Bridges

open UniversalAlgebra

universe s u v w x t

variable {S : Signature.{s}} {A : Type u} {B : Type v} {C : Type w} {D : Type x}
variable {M : Algebra S A} {N : Algebra S B} {P : Algebra S C} {Q : Algebra S D}

abbrev congruenceGraph := @Spec.congruenceGraph
abbrev ProperCongruence := @Spec.ProperCongruence
abbrev IsSaturated := @Spec.IsSaturated
abbrev IsBridgeSaturated := @Spec.IsBridgeSaturated
abbrev strictExtensions := @Spec.strictExtensions
abbrev IsMinimalExtension := @Spec.IsMinimalExtension
abbrev IsLeastExtension := @Spec.IsLeastExtension
abbrev IsIrreducible := @Spec.IsIrreducible
abbrev leftProjection := @Spec.leftProjection
abbrev rightProjection := @Spec.rightProjection
abbrev diagonal := @Spec.diagonal
abbrev IsBridge := @Spec.IsBridge
abbrev IsReflexive := @Spec.IsReflexive
abbrev HasFullDiagonal := @Spec.HasFullDiagonal
abbrev IsPairwiseReflexive := @Spec.IsPairwiseReflexive
abbrev commonRight := @Spec.commonRight
abbrev commonLeft := @Spec.commonLeft
abbrev productHom := @Spec.productHom
abbrev quotientPairMap := @Spec.quotientPairMap
abbrev quotientBridgeMap := @Spec.quotientBridgeMap

@[simp]
theorem mem_congruenceGraph (σ : Congruence M) (a b : A) :
    (a, b) ∈ congruenceGraph σ ↔ σ a b :=
  Iff.rfl

theorem congruenceGraph_compatible (σ : Congruence M) :
    IsCompatibleRelation M M (congruenceGraph σ) := by
  intro f p hp
  exact σ.compatible f (fun i => (p i).1) (fun i => (p i).2) hp

theorem congruenceGraph_saturated (σ : Congruence M) :
    IsSaturated σ σ (congruenceGraph σ) := by
  intro a a' b b' ha hb hab
  exact σ.toSetoid.trans' (σ.toSetoid.symm' ha) (σ.toSetoid.trans' hab hb)

@[simp]
theorem congruenceGraph_bot (M : Algebra S A) :
    congruenceGraph (⊥ : Congruence M) = Set.diagonal A := by
  ext ⟨a, b⟩
  exact Congruence.bot_rel_iff a b

theorem productHom_surjective {f : Hom M N} {g : Hom P Q}
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Function.Surjective (productHom f g) := by
  rintro ⟨b, d⟩
  obtain ⟨a, rfl⟩ := hf b
  obtain ⟨c, rfl⟩ := hg d
  exact ⟨(a, c), rfl⟩

theorem quotientPairMap_surjective (σ : Congruence M) (τ : Congruence N) :
    Function.Surjective (quotientPairMap σ τ) :=
  productHom_surjective σ.quotientMap_surjective τ.quotientMap_surjective

theorem quotientBridgeMap_surjective (σ : Congruence M) (τ : Congruence N) :
    Function.Surjective (quotientBridgeMap σ τ) :=
  productHom_surjective (quotientPairMap_surjective σ σ) (quotientPairMap_surjective τ τ)

theorem congruenceGraph_eq_preimage (σ : Congruence M) :
    congruenceGraph σ = quotientPairMap σ σ ⁻¹' Set.diagonal _ := by
  ext ⟨a, b⟩
  exact (σ.quotientMap_eq_iff a b).symm

theorem quotientImage_congruenceGraph (σ : Congruence M) :
    quotientPairMap σ σ '' congruenceGraph σ = Set.diagonal _ := by
  rw [congruenceGraph_eq_preimage, (quotientPairMap_surjective σ σ).image_preimage]

theorem properCongruence_quotient_iff (σ : Congruence M) :
    ProperCongruence (⊥ : Congruence σ.quotientAlgebra) ↔ ProperCongruence σ := by
  change (congruenceGraph (⊥ : Congruence σ.quotientAlgebra) ≠ Set.univ) ↔
    congruenceGraph σ ≠ Set.univ
  rw [congruenceGraph_bot, congruenceGraph_eq_preimage]
  have hinj := (quotientPairMap_surjective σ σ).preimage_injective
  exact ⟨fun h heq => h (hinj heq), fun h heq => h (congrArg (Set.preimage (quotientPairMap σ σ)) heq)⟩

private theorem preimage_image_of_saturated {X : Type w} {Y : Type x} (f : X → Y) (R : Set X)
    (h : ∀ ⦃a b⦄, f a = f b → a ∈ R → b ∈ R) : f ⁻¹' (f '' R) = R := by
  apply Set.Subset.antisymm
  · rintro p ⟨q, hq, hp⟩
    exact h hp hq
  · exact Set.subset_preimage_image f R

theorem IsSaturated.preimage_image_eq {σ : Congruence M} {τ : Congruence N}
    {U : Set (A × B)} (hU : IsSaturated σ τ U) :
    quotientPairMap σ τ ⁻¹' (quotientPairMap σ τ '' U) = U := by
  apply preimage_image_of_saturated
  rintro ⟨a, b⟩ ⟨a', b'⟩ h hp
  exact hU ((σ.quotientMap_eq_iff a a').1 (congrArg Prod.fst h))
    ((τ.quotientMap_eq_iff b b').1 (congrArg Prod.snd h)) hp

theorem isSaturated_preimage (σ : Congruence M) (τ : Congruence N)
    (U : Set (Quotient σ.toSetoid × Quotient τ.toSetoid)) :
    IsSaturated σ τ (quotientPairMap σ τ ⁻¹' U) := by
  intro a a' b b' ha hb hab
  change (σ.quotientMap a', τ.quotientMap b') ∈ U
  rw [← (σ.quotientMap_eq_iff a a').2 ha, ← (τ.quotientMap_eq_iff b b').2 hb]
  exact hab

theorem IsBridgeSaturated.preimage_image_eq {σ : Congruence M} {τ : Congruence N}
    {R : Set ((A × A) × (B × B))} (hR : IsBridgeSaturated σ τ R) :
    quotientBridgeMap σ τ ⁻¹' (quotientBridgeMap σ τ '' R) = R := by
  apply preimage_image_of_saturated
  rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩ h hp
  exact hR
    ((σ.quotientMap_eq_iff a₁ a₁').1 (congrArg (fun z => z.1.1) h))
    ((σ.quotientMap_eq_iff a₂ a₂').1 (congrArg (fun z => z.1.2) h))
    ((τ.quotientMap_eq_iff b₁ b₁').1 (congrArg (fun z => z.2.1) h))
    ((τ.quotientMap_eq_iff b₂ b₂').1 (congrArg (fun z => z.2.2) h)) hp

theorem isBridgeSaturated_preimage (σ : Congruence M) (τ : Congruence N)
    (R : Set ((Quotient σ.toSetoid × Quotient σ.toSetoid) ×
        (Quotient τ.toSetoid × Quotient τ.toSetoid))) :
    IsBridgeSaturated σ τ (quotientBridgeMap σ τ ⁻¹' R) := by
  intro a₁ a₂ a₁' a₂' b₁ b₂ b₁' b₂' ha₁ ha₂ hb₁ hb₂ hab
  change ((σ.quotientMap a₁', σ.quotientMap a₂'),
    (τ.quotientMap b₁', τ.quotientMap b₂')) ∈ R
  rw [← (σ.quotientMap_eq_iff a₁ a₁').2 ha₁, ← (σ.quotientMap_eq_iff a₂ a₂').2 ha₂,
    ← (τ.quotientMap_eq_iff b₁ b₁').2 hb₁, ← (τ.quotientMap_eq_iff b₂ b₂').2 hb₂]
  exact hab

theorem compatible_quotientPair_image_iff {σ : Congruence M} {τ : Congruence N}
    {U : Set (A × B)} (hU : IsSaturated σ τ U) :
    IsCompatibleRelation σ.quotientAlgebra τ.quotientAlgebra (quotientPairMap σ τ '' U) ↔
      IsCompatibleRelation M N U := by
  refine ⟨fun h => ?_, (quotientPairMap σ τ).isSubuniverse_image⟩
  change IsSubuniverse (M.prod N) U
  rw [← hU.preimage_image_eq]
  exact (quotientPairMap σ τ).isSubuniverse_preimage h

theorem compatible_quotientBridge_image_iff {σ : Congruence M} {τ : Congruence N}
    {R : Set ((A × A) × (B × B))} (hR : IsBridgeSaturated σ τ R) :
    IsCompatibleRelation (σ.quotientAlgebra.prod σ.quotientAlgebra)
      (τ.quotientAlgebra.prod τ.quotientAlgebra) (quotientBridgeMap σ τ '' R) ↔
      IsCompatibleRelation (M.prod M) (N.prod N) R := by
  refine ⟨fun h => ?_, (quotientBridgeMap σ τ).isSubuniverse_image⟩
  change IsSubuniverse ((M.prod M).prod (N.prod N)) R
  rw [← hR.preimage_image_eq]
  exact (quotientBridgeMap σ τ).isSubuniverse_preimage h

private theorem preimage_ssubset_iff {X : Type w} {Y : Type x} {f : X → Y}
    (hf : Function.Surjective f) (U V : Set Y) : f ⁻¹' U ⊂ f ⁻¹' V ↔ U ⊂ V := by
  simp only [lt_iff_le_not_ge]
  exact and_congr hf.preimage_subset_preimage_iff (not_congr hf.preimage_subset_preimage_iff)

theorem mem_strictExtensions_quotient_iff (σ : Congruence M)
    (U : Set (Quotient σ.toSetoid × Quotient σ.toSetoid)) :
    U ∈ strictExtensions (⊥ : Congruence σ.quotientAlgebra) ↔
      quotientPairMap σ σ ⁻¹' U ∈ strictExtensions σ := by
  let f := quotientPairMap σ σ
  have hss : congruenceGraph (⊥ : Congruence σ.quotientAlgebra) ⊂ U ↔
      congruenceGraph σ ⊂ f ⁻¹' U := by
    rw [congruenceGraph_bot, congruenceGraph_eq_preimage]
    exact (preimage_ssubset_iff (quotientPairMap_surjective σ σ) _ _).symm
  constructor
  · rintro ⟨hcompat, _, hstrict⟩
    exact ⟨f.isSubuniverse_preimage hcompat, isSaturated_preimage σ σ U, hss.1 hstrict⟩
  · rintro ⟨hcompat, _, hstrict⟩
    refine ⟨?_, ?_, hss.2 hstrict⟩
    · change IsSubuniverse (σ.quotientAlgebra.prod σ.quotientAlgebra) U
      rw [← (quotientPairMap_surjective σ σ).image_preimage U]
      exact f.isSubuniverse_image hcompat
    · intro a a' b b' ha hb hab
      cases (Congruence.bot_rel_iff a a').1 ha
      cases (Congruence.bot_rel_iff b b').1 hb
      exact hab

theorem isMinimalExtension_quotient_iff (σ : Congruence M)
    (U : Set (Quotient σ.toSetoid × Quotient σ.toSetoid)) :
    IsMinimalExtension (⊥ : Congruence σ.quotientAlgebra) U ↔
      IsMinimalExtension σ (quotientPairMap σ σ ⁻¹' U) := by
  let f := quotientPairMap σ σ
  have hf := quotientPairMap_surjective σ σ
  have hmem := mem_strictExtensions_quotient_iff σ
  constructor
  · rintro ⟨hU, hmin⟩
    refine ⟨(hmem U).1 hU, fun V hV hVU => ?_⟩
    have heq : f ⁻¹' (f '' V) = V :=
      IsSaturated.preimage_image_eq hV.2.1
    rw [← heq] at hVU ⊢
    exact hf.preimage_subset_preimage_iff.2 <| hmin (f '' V)
      ((hmem _).2 (heq.symm ▸ hV)) (hf.preimage_subset_preimage_iff.1 hVU)
  · rintro ⟨hU, hmin⟩
    exact ⟨(hmem U).2 hU, fun V hV hVU =>
      hf.preimage_subset_preimage_iff.1 <|
        hmin _ ((hmem V).1 hV) (hf.preimage_subset_preimage_iff.2 hVU)⟩

theorem isLeastExtension_quotient_iff (σ : Congruence M)
    (U : Set (Quotient σ.toSetoid × Quotient σ.toSetoid)) :
    IsLeastExtension (⊥ : Congruence σ.quotientAlgebra) U ↔
      IsLeastExtension σ (quotientPairMap σ σ ⁻¹' U) := by
  let f := quotientPairMap σ σ
  have hf := quotientPairMap_surjective σ σ
  have hmem := mem_strictExtensions_quotient_iff σ
  constructor
  · rintro ⟨hU, hleast⟩
    refine ⟨(hmem U).1 hU, fun {V} hV => ?_⟩
    have heq : f ⁻¹' (f '' V) = V :=
      IsSaturated.preimage_image_eq hV.2.1
    rw [← heq]
    exact hf.preimage_subset_preimage_iff.2 (hleast ((hmem _).2 (heq.symm ▸ hV)))
  · rintro ⟨hU, hleast⟩
    exact ⟨(hmem U).2 hU, fun {V} hV =>
      hf.preimage_subset_preimage_iff.1 (hleast ((hmem V).1 hV))⟩

theorem isIrreducible_quotient_iff (σ : Congruence M) :
    IsIrreducible (⊥ : Congruence σ.quotientAlgebra) ↔ IsIrreducible σ := by
  constructor
  · rintro ⟨hproper, U, hU⟩
    exact ⟨(properCongruence_quotient_iff σ).1 hproper, _,
      (isLeastExtension_quotient_iff σ U).1 hU⟩
  · rintro ⟨hproper, U, hU⟩
    refine ⟨(properCongruence_quotient_iff σ).2 hproper, quotientPairMap σ σ '' U,
      (isLeastExtension_quotient_iff σ _).2 ?_⟩
    rwa [IsSaturated.preimage_image_eq hU.1.2.1]

theorem isLeastExtension_iff_eq_sInter {σ : Congruence M} {U : Set (A × A)} :
    IsLeastExtension σ U ↔ U ∈ strictExtensions σ ∧ U = ⋂₀ strictExtensions σ := by
  constructor
  · rintro ⟨hU, hle⟩
    refine ⟨hU, Set.Subset.antisymm ?_ (Set.sInter_subset_of_mem hU)⟩
    exact Set.subset_sInter hle
  · rintro ⟨hU, rfl⟩
    exact ⟨hU, fun _ hV => Set.sInter_subset_of_mem hV⟩

theorem isIrreducible_iff_sInter (σ : Congruence M) :
    IsIrreducible σ ↔ ProperCongruence σ ∧
      congruenceGraph σ ⊂ ⋂₀ strictExtensions σ := by
  constructor
  · rintro ⟨hproper, U, hU⟩
    obtain ⟨hmem, rfl⟩ := isLeastExtension_iff_eq_sInter.1 hU
    exact ⟨hproper, hmem.2.2⟩
  · rintro ⟨hproper, hstrict⟩
    refine ⟨hproper, _, isLeastExtension_iff_eq_sInter.2 ⟨⟨?_, ?_, hstrict⟩, rfl⟩⟩
    · intro f p hp
      exact Set.mem_sInter.2 (fun U hU => hU.1 f p (fun i => Set.mem_sInter.1 (hp i) U hU))
    · intro a a' b b' ha hb h
      exact Set.mem_sInter.2 (fun U hU => hU.2.1 ha hb (Set.mem_sInter.1 h U hU))

theorem isIrreducible_iff_finite_intersections [Finite A] (σ : Congruence M) :
    IsIrreducible σ ↔ ProperCongruence σ ∧
      ∀ F : Finset (Set (A × A)), (↑F : Set (Set (A × A))) ⊆ strictExtensions σ →
        ⋂₀ (↑F : Set (Set (A × A))) ≠ congruenceGraph σ := by
  rw [isIrreducible_iff_sInter]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h F hF heq
    have hle : ⋂₀ strictExtensions σ ⊆ ⋂₀ (↑F : Set (Set (A × A))) :=
      Set.sInter_mono hF
    exact h.not_ge (heq ▸ hle)
  · intro h
    have hF := (strictExtensions σ).toFinite
    refine lt_of_le_of_ne (Set.subset_sInter (fun _ hU => hU.2.2.le)) ?_
    simpa only [hF.coe_toFinset, ne_comm] using
      h hF.toFinset (by rw [hF.coe_toFinset])

@[simp]
theorem mem_leftProjection {R : Set (A × B)} {a : A} :
    a ∈ leftProjection R ↔ ∃ b, (a, b) ∈ R := by
  constructor
  · rintro ⟨⟨_, b⟩, h, rfl⟩
    exact ⟨b, h⟩
  · rintro ⟨b, h⟩
    exact ⟨(a, b), h, rfl⟩

@[simp]
theorem mem_rightProjection {R : Set (A × B)} {b : B} :
    b ∈ rightProjection R ↔ ∃ a, (a, b) ∈ R := by
  constructor
  · rintro ⟨⟨a, _⟩, h, rfl⟩
    exact ⟨a, h⟩
  · rintro ⟨a, h⟩
    exact ⟨(a, b), h, rfl⟩

theorem leftProjection_compatible {R : Set (A × B)} (hR : IsCompatibleRelation M N R) :
    IsSubuniverse M (leftProjection R) := by
  intro f a ha
  choose b hb using fun i => mem_leftProjection.1 (ha i)
  exact mem_leftProjection.2 ⟨N.op f b, hR f (fun i => (a i, b i)) hb⟩

theorem rightProjection_compatible {R : Set (A × B)} (hR : IsCompatibleRelation M N R) :
    IsSubuniverse N (rightProjection R) := by
  intro f b hb
  choose a ha using fun i => mem_rightProjection.1 (hb i)
  exact mem_rightProjection.2 ⟨M.op f a, hR f (fun i => (a i, b i)) ha⟩

theorem diagonal_compatible {R : Set ((A × A) × (B × B))}
    (hR : IsCompatibleRelation (M.prod M) (N.prod N) R) :
    IsCompatibleRelation M N (diagonal R) := by
  intro f p hp
  exact hR f (fun i => (((p i).1, (p i).1), ((p i).2, (p i).2))) hp

theorem IsBridge.leftProjection_mem_strictExtensions {σ : Congruence M} {τ : Congruence N}
    {R : Set ((A × A) × (B × B))} (hR : IsBridge σ τ R) :
    leftProjection R ∈ strictExtensions σ := by
  obtain ⟨_, _, hcompat, hsat, hleft, _, _⟩ := hR
  refine ⟨leftProjection_compatible hcompat, ?_, hleft⟩
  intro a a' b b' ha hb hab
  obtain ⟨q, hq⟩ := mem_leftProjection.1 hab
  exact mem_leftProjection.2 ⟨q, hsat ha hb (τ.toSetoid.refl' q.1) (τ.toSetoid.refl' q.2) hq⟩

theorem IsBridge.rightProjection_mem_strictExtensions {σ : Congruence M} {τ : Congruence N}
    {R : Set ((A × A) × (B × B))} (hR : IsBridge σ τ R) :
    rightProjection R ∈ strictExtensions τ := by
  obtain ⟨_, _, hcompat, hsat, _, hright, _⟩ := hR
  refine ⟨rightProjection_compatible hcompat, ?_, hright⟩
  intro a a' b b' ha hb hab
  obtain ⟨p, hp⟩ := mem_rightProjection.1 hab
  exact mem_rightProjection.2 ⟨p, hsat (σ.toSetoid.refl' p.1) (σ.toSetoid.refl' p.2) ha hb hp⟩

theorem diagonal_saturated {σ : Congruence M} {τ : Congruence N}
    {R : Set ((A × A) × (B × B))} (hR : IsBridgeSaturated σ τ R) :
    IsSaturated σ τ (diagonal R) := by
  intro a a' b b' ha hb hab
  exact hR ha ha hb hb hab

theorem IsBridge.diagonal_subdirect {σ : Congruence M} {τ : Congruence N}
    {R : Set ((A × A) × (B × B))} (hR : IsBridge σ τ R) :
    IsSubdirect (diagonal R) := by
  obtain ⟨_, _, _, hsat, hleft, hright, htest⟩ := hR
  apply (isSubdirect_iff _).2
  constructor
  · intro a
    obtain ⟨⟨b, b'⟩, h⟩ := mem_leftProjection.1
      (hleft.le ((mem_congruenceGraph σ a a).2 (σ.toSetoid.refl' a)))
    have hb := (htest (a, a) (b, b') h).1 (σ.toSetoid.refl' a)
    exact ⟨b, hsat (σ.toSetoid.refl' a) (σ.toSetoid.refl' a) (τ.toSetoid.refl' b)
      (τ.toSetoid.symm' hb) h⟩
  · intro b
    obtain ⟨⟨a, a'⟩, h⟩ := mem_rightProjection.1
      (hright.le ((mem_congruenceGraph τ b b).2 (τ.toSetoid.refl' b)))
    have ha := (htest (a, a') (b, b) h).2 (τ.toSetoid.refl' b)
    exact ⟨a, hsat (σ.toSetoid.refl' a) (σ.toSetoid.symm' ha) (τ.toSetoid.refl' b)
      (τ.toSetoid.refl' b) h⟩

theorem leftProjection_quotientBridge_preimage (σ : Congruence M) (τ : Congruence N)
    (R : Set ((Quotient σ.toSetoid × Quotient σ.toSetoid) ×
      (Quotient τ.toSetoid × Quotient τ.toSetoid))) :
    leftProjection (quotientBridgeMap σ τ ⁻¹' R) =
      quotientPairMap σ σ ⁻¹' leftProjection R := by
  ext p
  rw [mem_leftProjection]
  change (∃ q : B × B, (quotientPairMap σ σ p, quotientPairMap τ τ q) ∈ R) ↔
    quotientPairMap σ σ p ∈ leftProjection R
  rw [mem_leftProjection]
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨quotientPairMap τ τ q, hq⟩
  · rintro ⟨q, hq⟩
    obtain ⟨q', rfl⟩ := quotientPairMap_surjective τ τ q
    exact ⟨q', hq⟩

theorem rightProjection_quotientBridge_preimage (σ : Congruence M) (τ : Congruence N)
    (R : Set ((Quotient σ.toSetoid × Quotient σ.toSetoid) ×
      (Quotient τ.toSetoid × Quotient τ.toSetoid))) :
    rightProjection (quotientBridgeMap σ τ ⁻¹' R) =
      quotientPairMap τ τ ⁻¹' rightProjection R := by
  ext q
  rw [mem_rightProjection]
  change (∃ p : A × A, (quotientPairMap σ σ p, quotientPairMap τ τ q) ∈ R) ↔
    quotientPairMap τ τ q ∈ rightProjection R
  rw [mem_rightProjection]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨quotientPairMap σ σ p, hp⟩
  · rintro ⟨p, hp⟩
    obtain ⟨p', rfl⟩ := quotientPairMap_surjective σ σ p
    exact ⟨p', hp⟩

theorem diagonal_quotientBridge_preimage (σ : Congruence M) (τ : Congruence N)
    (R : Set ((Quotient σ.toSetoid × Quotient σ.toSetoid) ×
      (Quotient τ.toSetoid × Quotient τ.toSetoid))) :
    diagonal (quotientBridgeMap σ τ ⁻¹' R) = quotientPairMap σ τ ⁻¹' diagonal R :=
  rfl

theorem leftProjection_quotientBridge_image (σ : Congruence M) (τ : Congruence N)
    (R : Set ((A × A) × (B × B))) :
    leftProjection (quotientBridgeMap σ τ '' R) =
      quotientPairMap σ σ '' leftProjection R :=
  (Set.image_image Prod.fst (quotientBridgeMap σ τ) R).trans
    (Set.image_image (quotientPairMap σ σ) Prod.fst R).symm

theorem rightProjection_quotientBridge_image (σ : Congruence M) (τ : Congruence N)
    (R : Set ((A × A) × (B × B))) :
    rightProjection (quotientBridgeMap σ τ '' R) =
      quotientPairMap τ τ '' rightProjection R :=
  (Set.image_image Prod.snd (quotientBridgeMap σ τ) R).trans
    (Set.image_image (quotientPairMap τ τ) Prod.snd R).symm

theorem diagonal_quotientBridge_image {σ : Congruence M} {τ : Congruence N}
    {R : Set ((A × A) × (B × B))} (hR : IsBridgeSaturated σ τ R) :
    diagonal (quotientBridgeMap σ τ '' R) = quotientPairMap σ τ '' diagonal R := by
  have h := diagonal_quotientBridge_preimage σ τ (quotientBridgeMap σ τ '' R)
  rw [hR.preimage_image_eq] at h
  rw [h, (quotientPairMap_surjective σ τ).image_preimage]

private theorem quotient_bot_rel_iff (σ : Congruence M) (p : A × A) :
    (⊥ : Congruence σ.quotientAlgebra) (σ.quotientMap p.1) (σ.quotientMap p.2) ↔
      σ p.1 p.2 :=
  (Congruence.bot_rel_iff _ _).trans (σ.quotientMap_eq_iff _ _)

theorem isBridge_quotient_preimage_iff (σ : Congruence M) (τ : Congruence N)
    (R : Set ((Quotient σ.toSetoid × Quotient σ.toSetoid) ×
      (Quotient τ.toSetoid × Quotient τ.toSetoid))) :
    IsBridge (⊥ : Congruence σ.quotientAlgebra) (⊥ : Congruence τ.quotientAlgebra) R ↔
      IsBridge σ τ (quotientBridgeMap σ τ ⁻¹' R) := by
  let f := quotientBridgeMap σ τ
  have hleft : congruenceGraph (⊥ : Congruence σ.quotientAlgebra) ⊂ leftProjection R ↔
      congruenceGraph σ ⊂ leftProjection (f ⁻¹' R) := by
    rw [congruenceGraph_bot, congruenceGraph_eq_preimage, leftProjection_quotientBridge_preimage]
    exact (preimage_ssubset_iff (quotientPairMap_surjective σ σ) _ _).symm
  have hright : congruenceGraph (⊥ : Congruence τ.quotientAlgebra) ⊂ rightProjection R ↔
      congruenceGraph τ ⊂ rightProjection (f ⁻¹' R) := by
    rw [congruenceGraph_bot, congruenceGraph_eq_preimage, rightProjection_quotientBridge_preimage]
    exact (preimage_ssubset_iff (quotientPairMap_surjective τ τ) _ _).symm
  constructor
  · rintro ⟨hs, ht, hc, _, hl, hr, he⟩
    refine ⟨(properCongruence_quotient_iff σ).1 hs, (properCongruence_quotient_iff τ).1 ht,
      f.isSubuniverse_preimage hc, isBridgeSaturated_preimage σ τ R, hleft.1 hl, hright.1 hr, ?_⟩
    intro p q hpq
    exact (quotient_bot_rel_iff σ p).symm.trans
      ((he (quotientPairMap σ σ p) (quotientPairMap τ τ q) hpq).trans (quotient_bot_rel_iff τ q))
  · rintro ⟨hs, ht, hc, _, hl, hr, he⟩
    refine ⟨(properCongruence_quotient_iff σ).2 hs, (properCongruence_quotient_iff τ).2 ht,
      ?_, ?_, hleft.2 hl, hright.2 hr, ?_⟩
    · change IsSubuniverse ((σ.quotientAlgebra.prod σ.quotientAlgebra).prod
        (τ.quotientAlgebra.prod τ.quotientAlgebra)) R
      rw [← (quotientBridgeMap_surjective σ τ).image_preimage R]
      exact f.isSubuniverse_image hc
    · intro a₁ a₂ a₁' a₂' b₁ b₂ b₁' b₂' ha₁ ha₂ hb₁ hb₂ h
      cases (Congruence.bot_rel_iff _ _).1 ha₁
      cases (Congruence.bot_rel_iff _ _).1 ha₂
      cases (Congruence.bot_rel_iff _ _).1 hb₁
      cases (Congruence.bot_rel_iff _ _).1 hb₂
      exact h
    · intro p q
      obtain ⟨p', rfl⟩ := quotientPairMap_surjective σ σ p
      obtain ⟨q', rfl⟩ := quotientPairMap_surjective τ τ q
      intro hpq
      exact (quotient_bot_rel_iff σ p').trans ((he p' q' hpq).trans (quotient_bot_rel_iff τ q').symm)

theorem isBridge_quotient_image_iff {σ : Congruence M} {τ : Congruence N}
    {R : Set ((A × A) × (B × B))} (hR : IsBridgeSaturated σ τ R) :
    IsBridge (⊥ : Congruence σ.quotientAlgebra) (⊥ : Congruence τ.quotientAlgebra)
      (quotientBridgeMap σ τ '' R) ↔ IsBridge σ τ R := by
  rw [isBridge_quotient_preimage_iff, hR.preimage_image_eq]

theorem hasFullDiagonal_quotient_preimage_iff (σ : Congruence M) (τ : Congruence N)
    (R : Set ((Quotient σ.toSetoid × Quotient σ.toSetoid) ×
      (Quotient τ.toSetoid × Quotient τ.toSetoid))) :
    HasFullDiagonal (quotientBridgeMap σ τ ⁻¹' R) ↔ HasFullDiagonal R := by
  change diagonal (quotientBridgeMap σ τ ⁻¹' R) = Set.univ ↔ diagonal R = Set.univ
  rw [diagonal_quotientBridge_preimage]
  exact ⟨fun h => (quotientPairMap_surjective σ τ).preimage_injective h, fun h => by rw [h]; rfl⟩

theorem hasFullDiagonal_quotient_image_iff {σ : Congruence M} {τ : Congruence N}
    {R : Set ((A × A) × (B × B))} (hR : IsBridgeSaturated σ τ R) :
    HasFullDiagonal (quotientBridgeMap σ τ '' R) ↔ HasFullDiagonal R := by
  rw [← hasFullDiagonal_quotient_preimage_iff σ τ (quotientBridgeMap σ τ '' R),
    hR.preimage_image_eq]

theorem commonRight_compatible {R : Set (A × B)} (hR : IsCompatibleRelation M N R) :
    IsCompatibleRelation M M (commonRight R) := by
  intro f p hp
  change ∀ i, ∃ b, ((p i).1, b) ∈ R ∧ ((p i).2, b) ∈ R at hp
  choose b hleft hright using hp
  exact ⟨N.op f b, hR f (fun i => ((p i).1, b i)) hleft,
    hR f (fun i => ((p i).2, b i)) hright⟩

theorem commonLeft_compatible {R : Set (A × B)} (hR : IsCompatibleRelation M N R) :
    IsCompatibleRelation N N (commonLeft R) := by
  intro f q hq
  change ∀ i, ∃ a, (a, (q i).1) ∈ R ∧ (a, (q i).2) ∈ R at hq
  choose a hleft hright using hq
  exact ⟨M.op f a, hR f (fun i => (a i, (q i).1)) hleft,
    hR f (fun i => (a i, (q i).2)) hright⟩

theorem commonRight_symmetric {R : Set (A × B)} {p q : A} :
    (p, q) ∈ commonRight R → (q, p) ∈ commonRight R := by
  rintro ⟨b, hp, hq⟩
  exact ⟨b, hq, hp⟩

theorem commonLeft_symmetric {R : Set (A × B)} {p q : B} :
    (p, q) ∈ commonLeft R → (q, p) ∈ commonLeft R := by
  rintro ⟨a, hp, hq⟩
  exact ⟨a, hq, hp⟩

theorem commonRight_pairwiseReflexive (R : Set (A × B)) :
    IsPairwiseReflexive (commonRight R) (leftProjection R) := by
  intro p hp
  obtain ⟨b, hb⟩ := mem_leftProjection.1 hp
  exact ⟨b, hb, hb⟩

theorem commonLeft_pairwiseReflexive (R : Set (A × B)) :
    IsPairwiseReflexive (commonLeft R) (rightProjection R) := by
  intro q hq
  obtain ⟨a, ha⟩ := mem_rightProjection.1 hq
  exact ⟨a, ha, ha⟩

@[simp]
theorem leftProjection_commonRight (R : Set (A × B)) :
    leftProjection (commonRight R) = leftProjection R := by
  ext p
  constructor
  · intro h
    obtain ⟨q, b, hp, _⟩ := mem_leftProjection.1 h
    exact mem_leftProjection.2 ⟨b, hp⟩
  · exact fun h => mem_leftProjection.2 ⟨p, commonRight_pairwiseReflexive R p h⟩

@[simp]
theorem rightProjection_commonRight (R : Set (A × B)) :
    rightProjection (commonRight R) = leftProjection R := by
  ext p
  rw [← leftProjection_commonRight R, mem_rightProjection, mem_leftProjection]
  exact ⟨fun ⟨q, h⟩ => ⟨q, commonRight_symmetric h⟩,
    fun ⟨q, h⟩ => ⟨q, commonRight_symmetric h⟩⟩

@[simp]
theorem rightProjection_commonLeft (R : Set (A × B)) :
    rightProjection (commonLeft R) = rightProjection R := by
  ext q
  constructor
  · intro h
    obtain ⟨p, a, _, hq⟩ := mem_rightProjection.1 h
    exact mem_rightProjection.2 ⟨a, hq⟩
  · exact fun h => mem_rightProjection.2 ⟨q, commonLeft_pairwiseReflexive R q h⟩

@[simp]
theorem leftProjection_commonLeft (R : Set (A × B)) :
    leftProjection (commonLeft R) = rightProjection R := by
  ext p
  rw [← rightProjection_commonLeft R, mem_rightProjection, mem_leftProjection]
  exact ⟨fun ⟨q, h⟩ => ⟨q, commonLeft_symmetric h⟩,
    fun ⟨q, h⟩ => ⟨q, commonLeft_symmetric h⟩⟩

theorem normalizeRight {σ : Congruence M} {τ : Congruence N}
    {R : Set ((A × A) × (B × B))} (hR : IsBridge σ τ R) :
    IsBridge σ σ (commonRight R) ∧
      leftProjection (commonRight R) = leftProjection R ∧
      rightProjection (commonRight R) = leftProjection R ∧
      IsPairwiseReflexive (commonRight R) (leftProjection R) ∧
      diagonal (commonRight R) = commonRight (diagonal R) ∧
      (∀ p q, (p, q) ∈ commonRight R → (q, p) ∈ commonRight R) := by
  obtain ⟨hproper, _, hcompat, hsat, hleft, _, htest⟩ := hR
  refine ⟨⟨hproper, hproper, commonRight_compatible hcompat, ?_, ?_, ?_, ?_⟩,
    leftProjection_commonRight R, rightProjection_commonRight R,
    commonRight_pairwiseReflexive R, ?_, fun _ _ => commonRight_symmetric⟩
  · rintro a₁ a₂ a₁' a₂' c₁ c₂ c₁' c₂' ha₁ ha₂ hc₁ hc₂ ⟨b, ha, hc⟩
    exact ⟨b, hsat ha₁ ha₂ (τ.toSetoid.refl' b.1) (τ.toSetoid.refl' b.2) ha,
      hsat hc₁ hc₂ (τ.toSetoid.refl' b.1) (τ.toSetoid.refl' b.2) hc⟩
  · change congruenceGraph σ ⊂ leftProjection (commonRight R)
    rwa [leftProjection_commonRight]
  · change congruenceGraph σ ⊂ rightProjection (commonRight R)
    rwa [rightProjection_commonRight]
  · rintro p q ⟨b, hp, hq⟩
    exact (htest p b hp).trans (htest q b hq).symm
  · ext ⟨a, c⟩
    constructor
    · rintro ⟨⟨b, b'⟩, ha, hc⟩
      have hb := (htest (a, a) (b, b') ha).1 (σ.toSetoid.refl' a)
      exact ⟨b, hsat (σ.toSetoid.refl' a) (σ.toSetoid.refl' a)
        (τ.toSetoid.refl' b) (τ.toSetoid.symm' hb) ha,
        hsat (σ.toSetoid.refl' c) (σ.toSetoid.refl' c)
          (τ.toSetoid.refl' b) (τ.toSetoid.symm' hb) hc⟩
    · rintro ⟨b, ha, hc⟩
      exact ⟨(b, b), ha, hc⟩

theorem normalizeLeft {σ : Congruence M} {τ : Congruence N}
    {R : Set ((A × A) × (B × B))} (hR : IsBridge σ τ R) :
    IsBridge τ τ (commonLeft R) ∧
      leftProjection (commonLeft R) = rightProjection R ∧
      rightProjection (commonLeft R) = rightProjection R ∧
      IsPairwiseReflexive (commonLeft R) (rightProjection R) ∧
      diagonal (commonLeft R) = commonLeft (diagonal R) ∧
      (∀ p q, (p, q) ∈ commonLeft R → (q, p) ∈ commonLeft R) := by
  obtain ⟨_, hproper, hcompat, hsat, _, hright, htest⟩ := hR
  refine ⟨⟨hproper, hproper, commonLeft_compatible hcompat, ?_, ?_, ?_, ?_⟩,
    leftProjection_commonLeft R, rightProjection_commonLeft R,
    commonLeft_pairwiseReflexive R, ?_, fun _ _ => commonLeft_symmetric⟩
  · rintro b₁ b₂ b₁' b₂' c₁ c₂ c₁' c₂' hb₁ hb₂ hc₁ hc₂ ⟨a, hb, hc⟩
    exact ⟨a, hsat (σ.toSetoid.refl' a.1) (σ.toSetoid.refl' a.2) hb₁ hb₂ hb,
      hsat (σ.toSetoid.refl' a.1) (σ.toSetoid.refl' a.2) hc₁ hc₂ hc⟩
  · change congruenceGraph τ ⊂ leftProjection (commonLeft R)
    rwa [leftProjection_commonLeft]
  · change congruenceGraph τ ⊂ rightProjection (commonLeft R)
    rwa [rightProjection_commonLeft]
  · rintro p q ⟨a, hp, hq⟩
    exact (htest a p hp).symm.trans (htest a q hq)
  · ext ⟨b, c⟩
    constructor
    · rintro ⟨⟨a, a'⟩, hb, hc⟩
      have ha := (htest (a, a') (b, b) hb).2 (τ.toSetoid.refl' b)
      exact ⟨a, hsat (σ.toSetoid.refl' a) (σ.toSetoid.symm' ha)
        (τ.toSetoid.refl' b) (τ.toSetoid.refl' b) hb,
        hsat (σ.toSetoid.refl' a) (σ.toSetoid.symm' ha)
          (τ.toSetoid.refl' c) (τ.toSetoid.refl' c) hc⟩
    · rintro ⟨a, hb, hc⟩
      exact ⟨(a, a), hb, hc⟩

theorem HasFullDiagonal.commonRight {R : Set ((A × A) × (A × A))}
    (hR : HasFullDiagonal R) : HasFullDiagonal (commonRight R) := by
  change diagonal R = Set.univ at hR
  have h (a b : A) : (a, b) ∈ diagonal R := hR.symm ▸ Set.mem_univ (a, b)
  apply Set.eq_univ_of_forall
  rintro ⟨a, a'⟩
  exact ⟨(a, a), h a a, h a' a⟩

theorem HasFullDiagonal.commonLeft {R : Set ((A × A) × (A × A))}
    (hR : HasFullDiagonal R) : HasFullDiagonal (commonLeft R) := by
  change diagonal R = Set.univ at hR
  have h (a b : A) : (a, b) ∈ diagonal R := hR.symm ▸ Set.mem_univ (a, b)
  apply Set.eq_univ_of_forall
  rintro ⟨a, a'⟩
  exact ⟨(a, a), h a a, h a a'⟩

end TopicsUA.CSP.Bridges
