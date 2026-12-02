import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.SurjectivePreimages
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.ChainIntersection

/-! Strong steps, chains, and restrictions transported along surjective homomorphisms. -/

namespace TopicsUA.CSP.Strong

open UniversalAlgebra
open SurjectivePreimagesSpec (relationRestriction)
open Bridges (productHom leftProjection rightProjection diagonal congruenceGraph strictExtensions)

universe s i u v

variable {S : Signature.{s}} {A : Type u} {A' : Type v}
    {M : Algebra S A} {N : Algebra S A'} {w : S.Symbol}

abbrev stepTypeComap := @SurjectivePreimagesSpec.stepTypeComap
abbrev quotientComap := @SurjectivePreimagesSpec.quotientComap
abbrev relationProjection := @SurjectivePreimagesSpec.relationProjection

@[simp]
theorem quotientComap_apply (f : Hom M N) (σ : Congruence N) (a : A) :
    quotientComap f σ ((Congruence.comap f σ).quotientMap a) = σ.quotientMap (f a) :=
  rfl

theorem quotientComap_injective (f : Hom M N) (σ : Congruence N) :
    Function.Injective (quotientComap f σ) := by
  intro x y h
  obtain ⟨a, rfl⟩ := (Congruence.comap f σ).quotientMap_surjective x
  obtain ⟨b, rfl⟩ := (Congruence.comap f σ).quotientMap_surjective y
  exact ((Congruence.comap f σ).quotientMap_eq_iff a b).2 ((σ.quotientMap_eq_iff _ _).1 h)

theorem quotientComap_bijective (f : Hom M N) (hf : Function.Surjective f) (σ : Congruence N) :
    Function.Bijective (quotientComap f σ) := by
  refine ⟨quotientComap_injective f σ, fun q => ?_⟩
  obtain ⟨b, rfl⟩ := σ.quotientMap_surjective q
  obtain ⟨a, rfl⟩ := hf b
  exact ⟨(Congruence.comap f σ).quotientMap a, rfl⟩

theorem quotientComap_image (f : Hom M N) (σ : Congruence N) (C : Set A) :
    quotientComap f σ '' quotientImage (Congruence.comap f σ) C = quotientImage σ (f '' C) := by
  unfold quotientImage
  rw [Set.image_image, Set.image_image]
  rfl

private theorem preimage_ssubset_iff {X Y : Type*} {f : X → Y}
    (hf : Function.Surjective f) (U V : Set Y) : f ⁻¹' U ⊂ f ⁻¹' V ↔ U ⊂ V := by
  simp only [lt_iff_le_not_ge]
  exact and_congr hf.preimage_subset_preimage_iff (not_congr hf.preimage_subset_preimage_iff)

private theorem preimage_image_of_fibers {X Y : Type*} (f : X → Y) (U : Set X)
    (hU : ∀ a b, f a = f b → a ∈ U → b ∈ U) : f ⁻¹' (f '' U) = U := by
  ext b
  constructor
  · rintro ⟨a, ha, he⟩
    exact hU a b he ha
  · exact fun hb => ⟨b, hb, rfl⟩

theorem congruenceGraph_comap (f : Hom M N) (σ : Congruence N) :
    congruenceGraph (Congruence.comap f σ) = productHom f f ⁻¹' congruenceGraph σ :=
  rfl

private theorem properCongruence_comap_iff (f : Hom M N) (hf : Function.Surjective f)
    (σ : Congruence N) : Bridges.ProperCongruence (Congruence.comap f σ) ↔
      Bridges.ProperCongruence σ := by
  change productHom f f ⁻¹' congruenceGraph σ ≠ Set.univ ↔ congruenceGraph σ ≠ Set.univ
  rw [← Set.preimage_univ (f := productHom f f)]
  exact not_congr (Bridges.productHom_surjective hf hf).preimage_injective.eq_iff

private theorem extension_preimage_image (f : Hom M N) (σ : Congruence N)
    {U : Set (A × A)} (hU : Bridges.IsSaturated (Congruence.comap f σ) (Congruence.comap f σ) U) :
    productHom f f ⁻¹' (productHom f f '' U) = U := by
  apply preimage_image_of_fibers
  rintro ⟨a, b⟩ ⟨c, d⟩ he hab
  have h1 : f a = f c := congrArg Prod.fst he
  have h2 : f b = f d := congrArg Prod.snd he
  exact hU (show σ (f a) (f c) from h1 ▸ σ.toSetoid.refl' _)
    (show σ (f b) (f d) from h2 ▸ σ.toSetoid.refl' _) hab

theorem mem_strictExtensions_preimage_iff (f : Hom M N) (hf : Function.Surjective f)
    (σ : Congruence N) (U : Set (A' × A')) :
    productHom f f ⁻¹' U ∈ strictExtensions (Congruence.comap f σ) ↔
      U ∈ strictExtensions σ := by
  let p := productHom f f
  have hp := Bridges.productHom_surjective hf hf
  have hs := preimage_ssubset_iff hp (congruenceGraph σ) U
  constructor
  · rintro ⟨hc, hsat, hlt⟩
    refine ⟨?_, ?_, hs.1 hlt⟩
    · change IsSubuniverse (N.prod N) U
      rw [← hp.image_preimage U]
      exact p.isSubuniverse_image hc
    · intro a a' b b' ha hb hab
      obtain ⟨x, rfl⟩ := hf a
      obtain ⟨x', rfl⟩ := hf a'
      obtain ⟨y, rfl⟩ := hf b
      obtain ⟨y', rfl⟩ := hf b'
      exact hsat (a := x) (a' := x') (b := y) (b' := y') ha hb hab
  · rintro ⟨hc, hsat, hlt⟩
    exact ⟨p.isSubuniverse_preimage hc, fun _ _ _ _ ha hb hab => hsat ha hb hab, hs.2 hlt⟩

theorem strictExtensions_comap_orderIso (f : Hom M N) (hf : Function.Surjective f)
    (σ : Congruence N) :
    ∃ e : strictExtensions σ ≃o strictExtensions (Congruence.comap f σ),
      ∀ U, (e U).val = productHom f f ⁻¹' U.val := by
  let p := productHom f f
  have hp := Bridges.productHom_surjective hf hf
  have hmem := mem_strictExtensions_preimage_iff f hf σ
  have hround (U : strictExtensions (Congruence.comap f σ)) : p ⁻¹' (p '' U.val) = U.val :=
    extension_preimage_image f σ U.property.2.1
  refine ⟨{ toFun := fun U => ⟨p ⁻¹' U.val, (hmem U.val).2 U.property⟩
            invFun := fun U => ⟨p '' U.val, (hmem (p '' U.val)).1 <| by
              change p ⁻¹' (p '' U.val) ∈ strictExtensions (Congruence.comap f σ)
              rw [hround U]
              exact U.property⟩
            left_inv := fun U => Subtype.ext (hp.image_preimage U.val)
            right_inv := fun U => Subtype.ext (hround U)
            map_rel_iff' := ?_ }, fun _ => rfl⟩
  intro U V
  exact hp.preimage_subset_preimage_iff

theorem leastExtension_comap (f : Hom M N) (hf : Function.Surjective f) (σ : Congruence N) :
    leastExtension (Congruence.comap f σ) = productHom f f ⁻¹' leastExtension σ := by
  obtain ⟨e, he⟩ := strictExtensions_comap_orderIso f hf σ
  ext p
  change (∀ U ∈ strictExtensions (Congruence.comap f σ), p ∈ U) ↔
    (∀ V ∈ strictExtensions σ, productHom f f p ∈ V)
  constructor
  · intro h V hV
    have hm := h _ (e ⟨V, hV⟩).property
    rw [he] at hm
    exact hm
  · intro h U hU
    obtain ⟨V, hV⟩ := e.surjective ⟨U, hU⟩
    change p ∈ (⟨U, hU⟩ : strictExtensions (Congruence.comap f σ)).val
    rw [← hV, he]
    exact h V.val V.property

theorem isIrreducible_comap_iff (f : Hom M N) (hf : Function.Surjective f) (σ : Congruence N) :
    Bridges.IsIrreducible (Congruence.comap f σ) ↔ Bridges.IsIrreducible σ := by
  rw [Bridges.isIrreducible_iff_sInter, Bridges.isIrreducible_iff_sInter]
  change (_ ∧ congruenceGraph (Congruence.comap f σ) ⊂ leastExtension (Congruence.comap f σ)) ↔
    (_ ∧ congruenceGraph σ ⊂ leastExtension σ)
  rw [properCongruence_comap_iff f hf, congruenceGraph_comap, leastExtension_comap f hf]
  exact and_congr_right (fun _ => preimage_ssubset_iff (Bridges.productHom_surjective hf hf) _ _)

private theorem bridge_preimage_image (f : Hom M N) (σ : Congruence N)
    {R : Set ((A × A) × (A × A))}
    (hR : Bridges.IsBridgeSaturated (Congruence.comap f σ) (Congruence.comap f σ) R) :
    let p := productHom f f
    productHom p p ⁻¹' (productHom p p '' R) = R := by
  apply preimage_image_of_fibers
  rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ he hr
  have related {x y : A} (h : f x = f y) : Congruence.comap f σ x y :=
    show σ (f x) (f y) from h ▸ σ.toSetoid.refl' _
  exact hR (related (congrArg (fun p => p.1.1) he)) (related (congrArg (fun p => p.1.2) he))
    (related (congrArg (fun p => p.2.1) he)) (related (congrArg (fun p => p.2.2) he)) hr

private theorem selfBridge_preimage_iff (f : Hom M N) (hf : Function.Surjective f)
    (σ : Congruence N) (R : Set ((A' × A') × (A' × A'))) :
    let p := productHom f f
    Bridges.IsBridge (Congruence.comap f σ) (Congruence.comap f σ) (productHom p p ⁻¹' R) ↔
      Bridges.IsBridge σ σ R := by
  let p := productHom f f
  let g := productHom p p
  have hp := Bridges.productHom_surjective hf hf
  have hg := Bridges.productHom_surjective hp hp
  have hproper := properCongruence_comap_iff f hf σ
  have hleft : leftProjection (g ⁻¹' R) = p ⁻¹' leftProjection R := by
    ext a
    rw [Bridges.mem_leftProjection, Set.mem_preimage, Bridges.mem_leftProjection]
    refine ⟨fun ⟨b, hb⟩ => ⟨p b, hb⟩, ?_⟩
    rintro ⟨b, hb⟩
    obtain ⟨c, rfl⟩ := hp b
    exact ⟨c, hb⟩
  have hright : rightProjection (g ⁻¹' R) = p ⁻¹' rightProjection R := by
    ext b
    rw [Bridges.mem_rightProjection, Set.mem_preimage, Bridges.mem_rightProjection]
    refine ⟨fun ⟨a, ha⟩ => ⟨p a, ha⟩, ?_⟩
    rintro ⟨a, ha⟩
    obtain ⟨c, rfl⟩ := hp a
    exact ⟨c, ha⟩
  have hl : congruenceGraph (Congruence.comap f σ) ⊂ leftProjection (g ⁻¹' R) ↔
      congruenceGraph σ ⊂ leftProjection R := by
    rw [congruenceGraph_comap, hleft]
    exact preimage_ssubset_iff hp _ _
  have hr : congruenceGraph (Congruence.comap f σ) ⊂ rightProjection (g ⁻¹' R) ↔
      congruenceGraph σ ⊂ rightProjection R := by
    rw [congruenceGraph_comap, hright]
    exact preimage_ssubset_iff hp _ _
  constructor
  · rintro ⟨h₁, h₂, hc, hsat, hL, hR, hrel⟩
    refine ⟨hproper.1 h₁, hproper.1 h₂, ?_, ?_, hl.1 hL, hr.1 hR, ?_⟩
    · change IsSubuniverse ((N.prod N).prod (N.prod N)) R
      rw [← hg.image_preimage R]
      exact g.isSubuniverse_image hc
    · intro a b a' b' c d c' d' ha hb hc hd hab
      obtain ⟨x, rfl⟩ := hf a
      obtain ⟨y, rfl⟩ := hf b
      obtain ⟨x', rfl⟩ := hf a'
      obtain ⟨y', rfl⟩ := hf b'
      obtain ⟨z, rfl⟩ := hf c
      obtain ⟨t, rfl⟩ := hf d
      obtain ⟨z', rfl⟩ := hf c'
      obtain ⟨t', rfl⟩ := hf d'
      exact @hsat x y x' y' z t z' t' ha hb hc hd hab
    · intro a b hab
      obtain ⟨x, rfl⟩ := hp a
      obtain ⟨y, rfl⟩ := hp b
      exact hrel x y hab
  · rintro ⟨h₁, h₂, hc, hsat, hL, hR, hrel⟩
    refine ⟨hproper.2 h₁, hproper.2 h₂, g.isSubuniverse_preimage hc,
      fun _ _ _ _ _ _ _ _ ha hb hc hd hab => hsat ha hb hc hd hab, hl.2 hL, hr.2 hR, ?_⟩
    exact fun a b hab => hrel (p a) (p b) hab

private theorem hasStrictDiagonalSelfBridge_comap_iff (f : Hom M N)
    (hf : Function.Surjective f) (σ : Congruence N) :
    HasStrictDiagonalSelfBridge (Congruence.comap f σ) ↔ HasStrictDiagonalSelfBridge σ := by
  let p := productHom f f
  let g := productHom p p
  have hb := selfBridge_preimage_iff f hf σ
  have hdiag (R : Set ((A' × A') × (A' × A'))) :
      congruenceGraph (Congruence.comap f σ) ⊂ diagonal (g ⁻¹' R) ↔
        congruenceGraph σ ⊂ diagonal R := by
    rw [congruenceGraph_comap]
    change p ⁻¹' congruenceGraph σ ⊂ p ⁻¹' diagonal R ↔ _
    exact preimage_ssubset_iff (Bridges.productHom_surjective hf hf) _ _
  constructor
  · rintro ⟨R, hR, hd⟩
    have he : g ⁻¹' (g '' R) = R := bridge_preimage_image f σ hR.2.2.2.1
    refine ⟨g '' R, (hb (g '' R)).1 ?_, (hdiag (g '' R)).1 ?_⟩
    · change Bridges.IsBridge _ _ (g ⁻¹' (g '' R))
      rw [he]
      exact hR
    · rw [he]
      exact hd
  · rintro ⟨R, hR, hd⟩
    exact ⟨g ⁻¹' R, (hb R).2 hR, (hdiag R).2 hd⟩

theorem isOfDividingType_comap_iff (f : Hom M N) (hf : Function.Surjective f)
    (t : DividingType) (σ : Congruence N) :
    IsOfDividingType t (Congruence.comap f σ) ↔ IsOfDividingType t σ := by
  have hi := isIrreducible_comap_iff f hf σ
  have hb := hasStrictDiagonalSelfBridge_comap_iff f hf σ
  cases t
  · exact hi
  · exact and_congr hi hb
  · exact and_congr hi (not_congr hb)

private def restrictedPreimageHom (f : Hom M N) {B : Set A'} (hB : IsSubuniverse N B) :
    Hom (f.isSubuniverse_preimage hB).algebra hB.algebra where
  toFun a := ⟨f a.val, a.property⟩
  map_op' k a := Subtype.ext (f.map_op k (fun i => (a i).val))

private theorem restrictedPreimageHom_surjective (f : Hom M N) (hf : Function.Surjective f)
    {B : Set A'} (hB : IsSubuniverse N B) : Function.Surjective (restrictedPreimageHom f hB) := by
  rintro ⟨b, hb⟩
  obtain ⟨a, rfl⟩ := hf b
  exact ⟨⟨a, hb⟩, rfl⟩

/-- The class map on the image of the parent, corestricted to the corresponding quotient image. -/
def quotientPreimageHom (f : Hom M N) (σ : Congruence N) {B : Set A'}
    (hB : IsSubuniverse N B) :
    Hom (quotientImageAlgebra (Congruence.comap f σ) (f.isSubuniverse_preimage hB))
      (quotientImageAlgebra σ hB) where
  toFun a := ⟨quotientComap f σ a.val, by
    obtain ⟨x, hx, he⟩ := a.property
    exact ⟨f x, hx, congrArg (quotientComap f σ) he⟩⟩
  map_op' k a := Subtype.ext ((quotientComap f σ).map_op k (fun i => (a i).val))

theorem quotientPreimageHom_bijective (f : Hom M N) (hf : Function.Surjective f)
    (σ : Congruence N) {B : Set A'} (hB : IsSubuniverse N B) :
    Function.Bijective (quotientPreimageHom f σ hB) := by
  refine ⟨fun _ _ he => Subtype.ext (quotientComap_injective f σ (congrArg Subtype.val he)), ?_⟩
  rintro ⟨b, y, hy, rfl⟩
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨⟨(Congruence.comap f σ).quotientMap x, ⟨x, hy, rfl⟩⟩, rfl⟩

private theorem eq_univ_of_preimage_eq_univ {X Y : Type*} {g : X → Y}
    (hg : Function.Surjective g) {U : Set Y} (h : g ⁻¹' U = Set.univ) : U = Set.univ :=
  hg.preimage_injective (h.trans Set.preimage_univ.symm)

private theorem binaryAbsorber_preimage (f : Hom M N) (hf : Function.Surjective f)
    {U : Set A'} (hU : IsBinaryAbsorber N U) : IsBinaryAbsorber M (f ⁻¹' U) := by
  obtain ⟨hc, hn, t, ht⟩ := hU
  obtain ⟨hc', hn', ht'⟩ := binaryAbsorption_preimage_of_surjective f hf hc hn ht
  exact ⟨hc', hn', t, ht'⟩

section Finite

variable [Finite A] [Finite A']

omit [Finite A] [Finite A'] in
private theorem binaryAbsorbsIn_preimage (f : Hom M N) (hf : Function.Surjective f)
    {C B : Set A'} {hB : IsSubuniverse N B} (h : BinaryAbsorbsIn hB C) :
    BinaryAbsorbsIn (f.isSubuniverse_preimage hB) (f ⁻¹' C) :=
  ⟨fun _ ha => h.1 ha, binaryAbsorber_preimage (restrictedPreimageHom f hB)
    (restrictedPreimageHom_surjective f hf hB) h.2⟩

private theorem centerIn_preimage (f : Hom M N) (hf : Function.Surjective f)
    (hM : IsStrongAmbient M w) {C B : Set A'} {hB : IsSubuniverse N B} (h : CenterIn w hB C) :
    CenterIn w (f.isSubuniverse_preimage hB) (f ⁻¹' C) := by
  have hA := hM.subuniverse (f.isSubuniverse_preimage hB)
  exact ⟨fun _ ha => h.1 ha, isCenter_preimage (restrictedPreimageHom f hB)
    (fun k => (hA.1 k).2) hA.2 h.2 (Or.inr (restrictedPreimageHom_surjective f hf hB))⟩

theorem Divides.preimage (f : Hom M N) (hf : Function.Surjective f) (hM : IsStrongAmbient M w)
    {σ : Congruence N} {B : Set A'} (h : Divides w σ B) :
    Divides w (Congruence.comap f σ) (f ⁻¹' B) := by
  obtain ⟨_, hI, hPairs, hB, hnt, hBA, hC⟩ := h
  refine ⟨hM, (isIrreducible_comap_iff f hf σ).2 hI, ?_, f.isSubuniverse_preimage hB, ?_⟩
  · rw [leastExtension_comap f hf σ]
    rintro ⟨a, b⟩ hab
    exact hPairs (show (f a, f b) ∈ B ×ˢ B from hab)
  · let g := quotientPreimageHom f σ hB
    have hg := quotientPreimageHom_bijective f hf σ hB
    let e := g.toAlgIso hg
    let gi := e.symm.toHom
    have hgi : Function.Surjective gi := e.toEquiv.symm.surjective
    have ha := hM.quotientImage (Congruence.comap f σ) (f.isSubuniverse_preimage hB)
    have hb := ha.of_surjective g hg.2
    refine ⟨hg.2.nontrivial, ?_, ?_⟩
    · intro U hU
      exact eq_univ_of_preimage_eq_univ hgi (hBA _ (binaryAbsorber_preimage gi hgi hU))
    · intro U hU hne
      exact eq_univ_of_preimage_eq_univ hgi (hC _
        (isCenter_preimage gi (fun k => (hb.1 k).2) hb.2 hU (Or.inr hgi))
        (gi.preimage_nonempty hgi hne))

omit [Finite A] [Finite A'] in
private theorem properSubalgebra_preimage (f : Hom M N) (hf : Function.Surjective f)
    {C B : Set A'} (h : IsProperSubalgebraOf N C B) :
    IsProperSubalgebraOf M (f ⁻¹' C) (f ⁻¹' B) :=
  ⟨⟨f.isSubuniverse_preimage h.1.1, f.preimage_nonempty hf h.1.2⟩, (preimage_ssubset_iff hf _ _).2 h.2⟩

theorem IsDividingStep.preimage (f : Hom M N) (hf : Function.Surjective f)
    (hM : IsStrongAmbient M w) {t : DividingType} {σ : Congruence N} {C B : Set A'}
    (h : IsDividingStep w t σ C B) :
    IsDividingStep w t (Congruence.comap f σ) (f ⁻¹' C) (f ⁻¹' B) := by
  obtain ⟨hdiv, ht, hn, q, rfl⟩ := h
  obtain ⟨p, rfl⟩ := (quotientComap_bijective f hf σ).2 q
  refine ⟨hdiv.preimage f hf hM, (isOfDividingType_comap_iff f hf t σ).2 ht,
    f.preimage_nonempty hf hn, p, ?_⟩
  ext a
  change (f a ∈ B ∧ σ.quotientMap (f a) = quotientComap f σ p) ↔
    (f a ∈ B ∧ (Congruence.comap f σ).quotientMap a = p)
  rw [← quotientComap_apply]
  exact and_congr_right (fun _ => (quotientComap_injective f σ).eq_iff)

theorem IsMultipleStep.preimage (f : Hom M N) (hf : Function.Surjective f)
    (hM : IsStrongAmbient M w) {t : DividingType} {C B : Set A'} (h : IsMultipleStep (M := N) w t C B) :
    IsMultipleStep (M := M) w t (f ⁻¹' C) (f ⁻¹' B) := by
  obtain ⟨_, hB, hsub, l, σ, U, hs, rfl⟩ := h
  refine ⟨hM, f.isSubuniverse_preimage hB, properSubalgebra_preimage f hf hsub,
    l, fun j => Congruence.comap f (σ j), fun j => f ⁻¹' U j,
    fun j => (hs j).preimage f hf hM, ?_⟩
  rw [Set.preimage_inter, Set.preimage_iInter]

theorem IsStep.preimage (f : Hom M N) (hf : Function.Surjective f) (hM : IsStrongAmbient M w)
    {T : StepType N} {C B : Set A'} (h : IsStep w T C B) :
    IsStep w (stepTypeComap f T) (f ⁻¹' C) (f ⁻¹' B) := by
  cases T with
  | BA =>
    obtain ⟨_, hp, hB, hBA⟩ := (show IsBAStep N w C B from h)
    exact ⟨hM, properSubalgebra_preimage f hf hp, f.isSubuniverse_preimage hB,
      binaryAbsorbsIn_preimage f hf hBA⟩
  | C =>
    obtain ⟨_, hp, hB, hC⟩ := (show IsCenterStep N w C B from h)
    exact ⟨hM, properSubalgebra_preimage f hf hp, f.isSubuniverse_preimage hB,
      centerIn_preimage f hf hM hC⟩
  | S =>
    obtain ⟨_, hp, hB, G, hG, hBA, hC⟩ := (show IsSStep N w C B from h)
    exact ⟨hM, properSubalgebra_preimage f hf hp, f.isSubuniverse_preimage hB,
      f ⁻¹' G, fun _ ha => hG ha, binaryAbsorbsIn_preimage f hf hBA, centerIn_preimage f hf hM hC⟩
  | D σ => exact IsDividingStep.preimage f hf hM (show IsDividingStep w .D σ C B from h)
  | L σ => exact IsDividingStep.preimage f hf hM (show IsDividingStep w .L σ C B from h)
  | PC σ => exact IsDividingStep.preimage f hf hM (show IsDividingStep w .PC σ C B from h)
  | multiple t => exact IsMultipleStep.preimage f hf hM (show IsMultipleStep (M := N) w t C B from h)

theorem IsWeakStep.preimage (f : Hom M N) (hf : Function.Surjective f) (hM : IsStrongAmbient M w)
    {T : StepType N} {C B : Set A'} (h : IsWeakStep w T C B) :
    IsWeakStep w (stepTypeComap f T) (f ⁻¹' C) (f ⁻¹' B) := by
  rcases h with ⟨rfl, _, hc, hn⟩ | hs
  · exact Or.inl ⟨rfl, hM, f.isSubuniverse_preimage hc, f.preimage_nonempty hf hn⟩
  · exact Or.inr (hs.preimage f hf hM)

theorem IsStrongIn.preimage (f : Hom M N) (hf : Function.Surjective f) (hM : IsStrongAmbient M w)
    {C B : Set A'} (h : IsStrongIn N w C B) : IsStrongIn M w (f ⁻¹' C) (f ⁻¹' B) := by
  obtain ⟨c⟩ := h
  refine ⟨{ ambient := hM
            length := c.length
            domain := fun j => f ⁻¹' c.domain j
            first := congrArg (Set.preimage f) c.first
            last := congrArg (Set.preimage f) c.last
            subalgebra := fun j => ⟨f.isSubuniverse_preimage (c.subalgebra j).1,
              f.preimage_nonempty hf (c.subalgebra j).2⟩
            label := fun j => stepTypeComap f (c.label j)
            chainType := ?_
            step := fun j => IsStep.preimage f hf hM (c.step j) }⟩
  intro j
  have hj := c.chainType j
  cases he : c.label j <;> rw [he] at hj <;> exact hj

theorem IsStrong.preimage (f : Hom M N) (hf : Function.Surjective f) (hM : IsStrongAmbient M w)
    {C : Set A'} (h : IsStrong N w C) : IsStrong M w (f ⁻¹' C) := by
  have hp := IsStrongIn.preimage f hf hM h
  rwa [Set.preimage_univ] at hp

end Finite

open private strongIn_appendWeakStep from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.ChainIntersection

section Intersection

variable {n : Nat} {X : Type u} [Finite X]
    {P : Algebra (OperationIdentitiesSpec.signature n) X}

theorem IsStrongIn.trans {C B D : Set X} (hCB : IsStrongIn P () C B)
    (hBD : IsStrongIn P () B D) : IsStrongIn P () C D := by
  obtain ⟨c⟩ := hCB
  have h (j : Fin (c.length + 1)) : IsStrongIn P () (c.domain j) D := by
    induction j using Fin.induction with
    | zero => rw [c.first]; exact hBD
    | succ j ih => exact strongIn_appendWeakStep ih (c.chainType j) (Or.inr (c.step j))
  simpa only [c.last] using h (Fin.last c.length)

theorem IsStrong.inter {C B : Set X} (hC : IsStrong P () C) (hB : IsStrong P () B)
    (hne : (C ∩ B).Nonempty) : IsStrong P () (C ∩ B) :=
  IsStrongIn.trans (strongIntersection hC hB hne).1 hC

theorem isStrong_iInter {I : Type i} [Finite I] (hP : IsStrongAmbient P ())
    (U : I → Set X) (hU : ∀ j, IsStrong P () (U j))
    (hne : (⋂ j, U j).Nonempty) : IsStrong P () (⋂ j, U j) := by
  classical
  let _ := Fintype.ofFinite I
  obtain ⟨x, hx⟩ := hne
  have h (J : Finset I) : IsStrong P () {y | ∀ j ∈ J, y ∈ U j} := by
    induction J using Finset.induction_on with
    | empty =>
      have he : {y | ∀ j ∈ (∅ : Finset I), y ∈ U j} = (Set.univ : Set X) := by simp
      rw [he]
      exact IsStrongIn.refl hP ⟨fun _ _ _ => Set.mem_univ _, ⟨x, Set.mem_univ _⟩⟩
    | insert j J _ ih =>
      have he : {y | ∀ k ∈ insert j J, y ∈ U k} = U j ∩ {y | ∀ k ∈ J, y ∈ U k} := by
        ext y
        simp
      rw [he]
      exact (hU j).inter ih ⟨x, Set.mem_iInter.mp hx j, fun k _ => Set.mem_iInter.mp hx k⟩
  have he : {y | ∀ j ∈ (Finset.univ : Finset I), y ∈ U j} = ⋂ j, U j := by
    ext y
    simp
  rw [← he]
  exact h Finset.univ

theorem strongPreimage_dividingImage {Y : Type v} [Finite Y]
    {Q : Algebra (OperationIdentitiesSpec.signature n) Y}
    (f : Hom P Q) (hf : Function.Surjective f) {B : Set Y} {D : Set X}
    (hB : IsStrong Q () B) (hD : IsStrong P () D) (hDB : D ⊆ f ⁻¹' B)
    (η : Congruence Q) (hη : Divides () η B) :
    quotientImage η (f '' D) = quotientImage η B ∨ ∃ q, quotientImage η (f '' D) = {q} := by
  obtain ⟨d⟩ := hD
  obtain ⟨b⟩ := hB.preimage f hf d.ambient
  have he : f ⁻¹' B ∩ D = D := Set.inter_eq_right.mpr hDB
  have hn : D.Nonempty := d.last ▸ (d.subalgebra (Fin.last d.length)).2
  have h := intersectionDividingImage b d (hη.preimage f hf d.ambient) (he.symm ▸ hn)
  change quotientImage (Congruence.comap f η) (f ⁻¹' B ∩ D) =
      quotientImage (Congruence.comap f η) (f ⁻¹' B) ∨
    (∃ q, quotientImage (Congruence.comap f η) (f ⁻¹' B ∩ D) = {q}) ∧ _ at h
  rw [he] at h
  rcases h with h | ⟨⟨q, h⟩, _⟩
  · left
    have himg := congrArg (Set.image (quotientComap f η)) h
    rw [quotientComap_image, quotientComap_image, hf.image_preimage] at himg
    exact himg
  · right
    refine ⟨quotientComap f η q, ?_⟩
    rw [← quotientComap_image, h, Set.image_singleton]

end Intersection

section Product

variable {I : Type i} {X : I → Type u} {n : Nat}
    {P : ∀ j, Algebra (OperationIdentitiesSpec.signature n) (X j)}
    {R : Set (∀ j, X j)}

private theorem pi_strongAmbient (hn : 2 ≤ n) (hP : ∀ j, IsStrongAmbient (P j) ()) :
    IsStrongAmbient (Algebra.pi P) () := by
  have hid : IsIdempotentAlgebra (Algebra.pi P) := by
    intro k
    cases k
    exact ⟨by change 0 < n; omega, fun a => funext fun j => ((hP j).1 ()).2 (a j)⟩
  have hex (k : Fin ((OperationIdentitiesSpec.signature n).arity ()))
      (a b : ∀ j, X j) (j : I) :
      (Algebra.pi P).op () (oneException k a b) j = (P j).op () (oneException k (a j) (b j)) := by
    change (P j).op () (fun l => oneException k a b l j) = _
    congr 1
    funext l
    simp only [oneException, apply_ite (fun a : ∀ j, X j => a j)]
  refine ⟨hid, ⟨hn, hid (), ?_⟩, ?_⟩
  · intro a b k l
    funext j
    rw [hex, hex]
    exact (hP j).2.1.2.2 (a j) (b j) k l
  · intro k a b
    funext j
    rw [hex, hex]
    exact (hP j).2.2 k (a j) (b j)

variable [Finite I] [∀ j, Finite (X j)]

theorem isStrong_relationRestriction (hR : IsSubuniverse (Algebra.pi P) R)
    (B : ∀ j, Set (X j)) (hn : 2 ≤ n)
    (hs : ∀ j, Function.Surjective (relationProjection hR j))
    (hB : ∀ j, IsStrong (P j) () (B j))
    (hne : (relationRestriction (R := R) B).Nonempty) :
    IsStrong hR.algebra () (relationRestriction B) := by
  have hP (j : I) : IsStrongAmbient (P j) () := (hB j).some.ambient
  have hRa := (pi_strongAmbient hn hP).subuniverse hR
  have he : relationRestriction (R := R) B = ⋂ j, relationProjection hR j ⁻¹' (B j) := by
    ext r
    rw [Set.mem_iInter]
    rfl
  rw [he] at hne ⊢
  exact isStrong_iInter hRa _ (fun j => (hB j).preimage _ (hs j) hRa) hne

theorem relationRestriction_dividingImage (hR : IsSubuniverse (Algebra.pi P) R)
    (B : ∀ j, Set (X j)) (hn : 2 ≤ n)
    (hs : ∀ j, Function.Surjective (relationProjection hR j))
    (hB : ∀ j, IsStrong (P j) () (B j))
    (hne : (relationRestriction (R := R) B).Nonempty)
    (j : I) (η : Congruence (P j)) (hη : Divides () η (B j)) :
    let Q := quotientImage η (relationProjection hR j '' relationRestriction B)
    Q = quotientImage η (B j) ∨ ∃ q, Q = {q} :=
  strongPreimage_dividingImage (relationProjection hR j) (hs j) (hB j)
    (isStrong_relationRestriction hR B hn hs hB hne) (fun _ hx => hx j) η hη

end Product

end TopicsUA.CSP.Strong
