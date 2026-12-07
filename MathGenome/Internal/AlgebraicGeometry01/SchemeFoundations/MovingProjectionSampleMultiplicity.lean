import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.MovingProjectionSampleMultiplicity
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperIntersectionTorCycle
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.RingTheory.Unramified.LocalRing
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.MovingProjectionSampleMultiplicity

open ChowCycleSpecs
open private flat_generalizing eq_of_generic_specializes mem_genericPoints_of_specializes
  pointDim_closedImmersion pointDim_residue_trdeg pointDim_add_fiber
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
open private pointDim_genericPoint from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperIntersectionTorCycle

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- The finite-algebra Nakayama argument on an affine chart of the target. -/
private lemma finiteSpec_iso_near {k : Type u} [Field k] [IsAlgClosed k]
    {A B : CommRingCat.{u}} (a : A ⟶ B) (p : Spec A ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [IsFinite (Spec.map a)] [FormallyUnramified (Spec.map a)]
    (ha : Function.Injective a) (s : Spec B) (hs : IsClosed ({Spec.map a s} : Set (Spec A)))
    (hu : ∀ t : Spec B, Spec.map a t = Spec.map a s → t = s) :
    ∃ V : (Spec A).Opens, Spec.map a s ∈ V ∧ IsIso (Spec.map a ∣_ V) := by
  let y := Spec.map a s
  let P := y.asIdeal
  let Q := s.asIdeal
  let : Algebra A B := a.hom.toAlgebra
  let : P.IsPrime := y.isPrime
  let : Q.IsPrime := s.isPrime
  let : Q.LiesOver P := ⟨rfl⟩
  have : Module.Finite A B := (IsFinite.SpecMap_iff a).mp inferInstance
  have hUn : a.hom.FormallyUnramified :=
    (HasRingHomProperty.Spec_iff (P := @FormallyUnramified) (φ := a)).mp inferInstance
  have : Algebra.FormallyUnramified A B := hUn
  have : Algebra.IsUnramifiedAt A Q :=
    Algebra.FormallyUnramified.comp A B (Localization.AtPrime Q)
  let := Localization.AtPrime.algebraOfLiesOver P Q
  have : FaithfulSMul A B :=
    (faithfulSMul_iff_algebraMap_injective A B).mpr ha
  have hQ : P.primesOver B = {Q} := by
    ext I
    constructor
    · rintro ⟨hI, hL⟩
      let t : Spec B := ⟨I, hI⟩
      have ht : Spec.map a t = y := PrimeSpectrum.ext (hL.over.symm)
      exact Set.mem_singleton_iff.mpr (congrArg PrimeSpectrum.asIdeal (hu t ht))
    · rintro (rfl : I = Q)
      exact ⟨inferInstance, inferInstance⟩
  let e := (residueFieldIsoBase p y hs).symm ≪≫ Scheme.Spec.residueFieldIso A y
  have : IsAlgClosed P.ResidueField :=
    IsAlgClosed.of_ringEquiv k P.ResidueField e.commRingCatIsoToRingEquiv
  have hres : Function.Surjective (algebraMap P.ResidueField Q.ResidueField) :=
    (IsAlgClosed.ringHom_bijective_of_isIntegral _ (Algebra.isIntegral_def.mp inferInstance)).2
  obtain ⟨r, hr, hmap⟩ :=
    Localization.exists_awayMap_bijective_of_residueField_surjective hQ hres
  refine ⟨PrimeSpectrum.basicOpen r, hr, ?_⟩
  apply (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms _)
    (SpecMapRestrictBasicOpenIso a r)).mpr
  have : IsIso (CommRingCat.ofHom (Localization.awayMap a.hom r)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (hmap r dvd_rfl)
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private lemma isIso_restrict_of_open_pullback {T V Z W : Scheme.{u}}
    {a : T ⟶ V} {i : T ⟶ Z} {b : V ⟶ W} {h : Z ⟶ W}
    [IsOpenImmersion b] (H : IsPullback a i b h) [IsIso a] :
    IsIso (h ∣_ b.opensRange) := by
  have e := morphismRestrictOpensRange h b
  apply (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms _) e).mpr
  change IsIso (pullback.snd h b)
  rw [← H.flip.isoPullback_inv_snd]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private lemma finite_iso_near {k : Type u} [Field k] [IsAlgClosed k] {Z W : Scheme.{u}}
    (p : W ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (h : Z ⟶ W) [IsFinite h] [IsSchemeTheoreticallyDominant h]
    (s : Z) (hs : IsClosed ({s} : Set Z))
    (hu : ∀ t : Z, h t = h s → t = s)
    (U : W.Opens) (hU : h s ∈ U)
    [FormallyUnramified (h ∣_ U)] :
    ∃ V : W.Opens, h s ∈ V ∧ V ≤ U ∧ IsIso (h ∣_ V) := by
  obtain ⟨_, ⟨D, hD, rfl⟩, hsD, hDU : D ≤ U⟩ :=
    W.isBasis_affineOpens.exists_subset_of_mem_open hU U.isOpen
  let A := Γ(W, D)
  let B := Γ(Z, h ⁻¹ᵁ D)
  let a : A ⟶ B := h.app D
  let hE := hD.preimage h
  let b := hD.fromSpec
  let i := hE.fromSpec
  have hab : Spec.map a ≫ b = i ≫ h := by
    simpa only [a, b, i, Scheme.Hom.app_eq_appLE] using
      IsAffineOpen.SpecMap_appLE_fromSpec h hD hE le_rfl
  have H : IsPullback (Spec.map a) i b h :=
    IsOpenImmersion.isPullback _ _ _ _ hab.symm (by simp [b, i])
  have : IsFinite (Spec.map a) :=
    MorphismProperty.of_isPullback H.flip (inferInstance : IsFinite h)
  have : FormallyUnramified (Spec.map a) := by
    have he : i ≫ h =
        hE.isoSpec.inv ≫ Z.homOfLE (h.preimage_mono hDU) ≫ (h ∣_ U) ≫ U.ι := by
      change (hE.isoSpec.inv ≫ (h ⁻¹ᵁ D).ι) ≫ h = _
      rw [Category.assoc, ← Z.homOfLE_ι (h.preimage_mono hDU), Category.assoc,
        ← morphismRestrict_ι]
    have : FormallyUnramified (Spec.map a ≫ b) := by
      rw [hab, he]
      exact MorphismProperty.comp_mem _ _ _ inferInstance <|
        MorphismProperty.comp_mem _ _ _ inferInstance <|
          MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
    exact FormallyUnramified.of_comp _ b
  let s' : Spec B := hE.isoSpec.hom ⟨s, hsD⟩
  have hi : i s' = s := by
    change (hE.isoSpec.hom ≫ hE.isoSpec.inv ≫ (h ⁻¹ᵁ D).ι) ⟨s, hsD⟩ = s
    simp
  have hb : b (Spec.map a s') = h s := by
    change (Spec.map a ≫ b) s' = h s
    rw [hab, Scheme.Hom.comp_apply, hi]
  have hclosed : IsClosed ({Spec.map a s'} : Set (Spec A)) := by
    have hc : IsClosed ({h s} : Set W) := by
      simpa only [Set.image_singleton] using h.isClosedMap _ hs
    have heq : b ⁻¹' ({h s} : Set W) = {Spec.map a s'} := by
      ext t
      simp only [Set.mem_preimage, Set.mem_singleton_iff, ← hb]
      exact b.isOpenEmbedding.injective.eq_iff
    exact heq ▸ hc.preimage b.continuous
  have hu' (t : Spec B) (ht : Spec.map a t = Spec.map a s') : t = s' := by
    apply i.isOpenEmbedding.injective
    rw [hi]
    apply hu
    calc
      h (i t) = b (Spec.map a t) := congrArg (fun f : Spec B ⟶ W => f t) hab.symm
      _ = h s := by rw [ht, hb]
  obtain ⟨O, hO, hIso⟩ := finiteSpec_iso_near a (b ≫ p) (h.app_injective D) s' hclosed hu'
  let b' := O.ι ≫ b
  have H' : IsPullback (Spec.map a ∣_ O) ((Spec.map a ⁻¹ᵁ O).ι ≫ i) b' h :=
    (isPullback_morphismRestrict (Spec.map a) O).paste_vert H
  refine ⟨b'.opensRange, ⟨⟨_, hO⟩, hb⟩, ?_, isIso_restrict_of_open_pullback H'⟩
  exact (by rw [Scheme.Hom.opensRange_comp]; exact b.image_mono le_top :
    b'.opensRange ≤ b ''ᵁ ⊤) |>.trans (by simpa [b] using hDU)

set_option backward.isDefEq.respectTransparency false in
private lemma openImmersionOfSection {Q V : Scheme.{u}} (g : Q ⟶ V)
    [IsOpenImmersion (pullback.diagonal g)] (s : V ⟶ Q) (hs : s ≫ g = 𝟙 V) :
    IsOpenImmersion s := by
  let a : Q ⟶ pullback g g := pullback.lift (𝟙 Q) (g ≫ s) (by simp [hs])
  have H : IsPullback s s a (pullback.diagonal g) := by
    refine ⟨⟨?_⟩, ⟨?_⟩⟩
    · apply pullback.hom_ext <;> simp [a, reassoc_of% hs]
    · refine PullbackCone.IsLimit.mk _ (fun C => C.fst ≫ g) ?_ ?_ ?_
      · intro C
        have h₁ := congrArg (fun m => m ≫ pullback.fst g g) C.condition
        have h₂ := congrArg (fun m => m ≫ pullback.snd g g) C.condition
        simp [a] at h₁ h₂
        simpa only [Category.assoc] using h₂.trans h₁.symm
      · intro C
        have h₂ := congrArg (fun m => m ≫ pullback.snd g g) C.condition
        simpa [a] using h₂
      · intro C t ht _
        rw [← ht, Category.assoc, hs, Category.comp_id]
  exact MorphismProperty.of_isPullback H.flip inferInstance

set_option backward.isDefEq.respectTransparency false in
private lemma localAgreement {k : Type u} [Field k] [IsAlgClosed k]
    {Z F X W : Scheme.{u}} (p : W ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (j : Z ⟶ F) [IsClosedImmersion j] (g : F ⟶ W) (f : F ⟶ X)
    [IsClosedImmersion f] [IsFinite (j ≫ g)] [IsSchemeTheoreticallyDominant (j ≫ g)]
    (s : Z) (hs : IsClosed ({s} : Set Z))
    (hu : ∀ t : Z, g (j t) = g (j s) → t = s)
    (E : F.Opens) (hE : j s ∈ E) [Etale (E.ι ≫ g)] :
    ∃ U : X.Opens, f (j s) ∈ U ∧ IsIso (j ∣_ (f ⁻¹ᵁ U)) := by
  let h := j ≫ g
  let U₀ : W.Opens := ⟨(h '' (j ⁻¹ᵁ E : Set Z)ᶜ)ᶜ,
    (h.isClosedMap _ (j ⁻¹ᵁ E).isOpen.isClosed_compl).isOpen_compl⟩
  have hs₀ : h s ∈ U₀ := by
    rintro ⟨t, ht, heq⟩
    have ht' : t = s := hu t heq
    exact ht (ht' ▸ hE)
  have openData (V : W.Opens) (hV : V ≤ U₀) :
      ∃ (q : (E ⊓ g ⁻¹ᵁ V : F.Opens).toScheme ⟶ V)
        (a : (h ⁻¹ᵁ V).toScheme ⟶ (E ⊓ g ⁻¹ᵁ V : F.Opens).toScheme),
        Etale q ∧ Mono a ∧ a ≫ q = h ∣_ V ∧
        a ≫ (E ⊓ g ⁻¹ᵁ V : F.Opens).ι = (h ⁻¹ᵁ V).ι ≫ j := by
    let Q := E ⊓ g ⁻¹ᵁ V
    let T := h ⁻¹ᵁ V
    have htQ : T ≤ j ⁻¹ᵁ Q := by
      intro t ht
      refine ⟨?_, ht⟩
      by_contra htE
      exact (hV ht : h t ∉ h '' (j ⁻¹ᵁ E : Set Z)ᶜ) ⟨t, htE, rfl⟩
    let q := g.resLE V Q inf_le_right
    let a := j.resLE Q T htQ
    have hq : q ≫ V.ι = Q.ι ≫ g := Scheme.Hom.resLE_comp_ι _ _
    have ha : a ≫ Q.ι = T.ι ≫ j := Scheme.Hom.resLE_comp_ι _ _
    have hqEtale : Etale q := by
      have : Etale (q ≫ V.ι) := by
        rw [hq, ← F.homOfLE_ι (U := Q) (V := E) inf_le_left, Category.assoc]
        infer_instance
      exact Etale.of_comp q V.ι
    have : Mono (a ≫ Q.ι) := ha ▸ (inferInstance : Mono (T.ι ≫ j))
    refine ⟨q, a, hqEtale, mono_of_mono a Q.ι, ?_, ha⟩
    apply (cancel_mono V.ι).mp
    rw [Category.assoc, hq, ← Category.assoc, ha, Category.assoc, morphismRestrict_ι]
  obtain ⟨q₀, a₀, _, _, h₀, _⟩ := openData U₀ le_rfl
  have : FormallyUnramified (h ∣_ U₀) := by
    rw [← h₀]
    exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  obtain ⟨V, hsV, hV, hiso⟩ := finite_iso_near p h s hs hu U₀ hs₀
  obtain ⟨q, a, _, _, haq, ha⟩ := openData V hV
  have : IsIso (a ≫ q) := haq ▸ hiso
  let av := asIso (a ≫ q)
  let σ := av.inv ≫ a
  have hσ : σ ≫ q = 𝟙 _ := by
    rw [Category.assoc]
    exact av.inv_hom_id
  have : IsOpenImmersion σ := openImmersionOfSection q σ hσ
  have : IsOpenImmersion a := by
    have he : a = av.hom ≫ σ := by simp [σ]
    rw [he]
    infer_instance
  let T := h ⁻¹ᵁ V
  let b : T.toScheme ⟶ F := a ≫ (E ⊓ g ⁻¹ᵁ V : F.Opens).ι
  have hb : b = T.ι ≫ j := ha
  have hO : j ⁻¹ᵁ b.opensRange = T := by
    ext t
    change (∃ x : T, b x = j t) ↔ t ∈ T
    constructor
    · rintro ⟨x, hx⟩
      rw [hb, Scheme.Hom.comp_apply] at hx
      exact j.isClosedEmbedding.injective hx ▸ x.property
    · intro ht
      exact ⟨⟨t, ht⟩, by simp [hb]⟩
  have HH : IsPullback (𝟙 T.toScheme) T.ι b j :=
    IsOpenImmersion.isPullback _ _ _ _ (by simpa using hb.symm) (by simpa using hO)
  have hiso' : IsIso (j ∣_ b.opensRange) := isIso_restrict_of_open_pullback HH
  obtain ⟨U, hU, heU⟩ := f.isClosedEmbedding.isInducing.isOpen_iff.mp b.opensRange.isOpen
  let U' : X.Opens := ⟨U, hU⟩
  have hEU : f ⁻¹ᵁ U' = b.opensRange := Opens.ext heU
  refine ⟨U', ?_, hEU.symm ▸ hiso'⟩
  change j s ∈ f ⁻¹ᵁ U'
  rw [hEU]
  exact ⟨⟨s, hsV⟩, by simp [hb]⟩

private lemma toImage_schematicallyDominant {Z Y : Scheme.{u}} (h : Z ⟶ Y) [QuasiCompact h] :
    IsSchemeTheoreticallyDominant h.toImage := by
  rw [isSchemeTheoreticallyDominant_iff]
  let V (U : Y.affineOpens) : h.image.affineOpens :=
    ⟨h.imageι ⁻¹ᵁ U.1, U.2.preimage h.imageι⟩
  have hcover : ⨆ U, (V U).1 = ⊤ := h.imageι.iSup_preimage_eq_top (iSup_affineOpens_eq_top Y)
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top V hcover fun U => ?_
  rw [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply,
    ← RingHom.injective_iff_ker_eq_bot]
  exact h.toImage_app_injective U

private lemma pointDim_fiber_eq_zero {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    (x : X) : pointDim (f.asFiber x) = 0 := by
  let Z := f.fiber (f x)
  let t := f.asFiber x
  change topologicalKrullDim (closure ({t} : Set Z)) = _
  rw [isClosed_singleton.closure_eq]
  apply le_antisymm (topologicalKrullDim_zero_of_discreteTopology _)
  have : Nonempty (IrreducibleCloseds ({t} : Set Z)) :=
    ⟨{(⟨t, rfl⟩ : ↥({t} : Set Z))}⟩
  exact Order.krullDim_nonneg

private lemma pointDim_finite {k : Type u} [Field k] {X Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : X ⟶ Y) [IsFinite f] (x : X) : pointDim x = pointDim (f x) := by
  obtain ⟨n, hn, _⟩ := pointDim_residue_trdeg p (f x)
  have h := pointDim_add_fiber p f x hn (pointDim_fiber_eq_zero f x)
  rw [Nat.add_zero] at h
  exact h.trans hn.symm

private lemma genericPointsIn_range {F X : Scheme.{u}} (f : F ⟶ X) [IsClosedImmersion f] :
    genericPointsIn (Set.range f) = f '' genericPoints F := by
  have : QuasiSober (Set.range f) :=
    (f.isClosedEmbedding.isClosed_range.isClosedEmbedding_subtypeVal).quasiSober
  let e (x : F) : Set.range f := ⟨f x, ⟨x, rfl⟩⟩
  have he (x y : F) : e x ⤳ e y ↔ x ⤳ y :=
    (subtype_specializes_iff _ _).trans f.isClosedEmbedding.isInducing.specializes_iff
  have hs : Function.Surjective e := fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩
  have hg (x : F) : e x ∈ genericPoints (Set.range f) ↔ x ∈ genericPoints F := by
    constructor
    · intro h
      apply mem_genericPoints_of_specializes
      intro y hy
      exact f.isClosedEmbedding.injective
        (congrArg Subtype.val (eq_of_generic_specializes h ((he y x).mpr hy)))
    · intro h
      apply mem_genericPoints_of_specializes
      intro y hy
      obtain ⟨t, rfl⟩ := hs y
      exact congrArg e (eq_of_generic_specializes h ((he t x).mp hy))
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨t, rfl⟩ := hs x
    exact ⟨t, (hg t).mp hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨e x, (hg x).mpr hx, rfl⟩

private lemma range_of_restrict_iso {Z F : Scheme.{u}} (j : Z ⟶ F) (U : F.Opens)
    [IsIso (j ∣_ U)] {t : F} (ht : t ∈ U) : t ∈ Set.range j := by
  obtain ⟨s, hs⟩ := (j ∣_ U).homeomorph.surjective ⟨t, ht⟩
  exact ⟨s.1, (morphismRestrict_base_coe j U s).symm.trans (congrArg Subtype.val hs)⟩

private lemma generic_of_local_iso {Z F : Scheme.{u}} [IsIntegral Z] (j : Z ⟶ F)
    (U : F.Opens) [IsIso (j ∣_ U)] {s : Z} (hs : j s ∈ U) :
    j (genericPoint Z) ∈ genericPoints F := by
  apply mem_genericPoints_of_specializes
  intro y hy
  have hg : j (genericPoint Z) ⤳ j s := (genericPoint_specializes s).map j.continuous
  obtain ⟨t, rfl⟩ := range_of_restrict_iso j U (specializes_iff_forall_open.mp (hy.trans hg) _ U.isOpen hs)
  exact ((genericPoint_specializes t |>.map j.continuous).antisymm hy).symm.eq

private lemma generic_eq_of_specializes_sample {Z F : Scheme.{u}} [IsIntegral Z] (j : Z ⟶ F)
    (U : F.Opens) [IsIso (j ∣_ U)] {s : Z} (hs : j s ∈ U)
    {y : F} (hy : y ∈ genericPoints F) (hys : y ⤳ j s) :
    y = j (genericPoint Z) := by
  obtain ⟨t, rfl⟩ := range_of_restrict_iso j U (specializes_iff_forall_open.mp hys _ U.isOpen hs)
  exact (eq_of_generic_specializes hy ((genericPoint_specializes t).map j.continuous)).symm

set_option backward.isDefEq.respectTransparency false in
private lemma closedModule_length_of_field {F X : Scheme.{u}} (f : F ⟶ X)
    [IsClosedImmersion f] (t : F) (H : IsField (F.presheaf.stalk t)) :
    Module.length (X.presheaf.stalk (f t)) (ModuleStalk (closedModule f) (f t)) = 1 := by
  let A := X.presheaf.stalk (f t)
  let B := F.presheaf.stalk t
  let : Field B := H.toField
  let : Algebra A B := (f.stalkMap t).hom.toAlgebra
  have hs : Function.Surjective (algebraMap A B) := f.stalkMap_surjective t
  have hSimple : IsSimpleModule A B :=
    (isSimpleModule_iff_isSimpleModule_of_algebraMap_surjective
      (R := A) (S := B) (M := B) hs).mpr inferInstance
  obtain ⟨e⟩ := SchemeFoundations.ProperIntersectionTorCycle.closedModuleStalkEquiv f t
  exact e.length_eq.trans (Module.length_eq_one A B)

attribute [local instance] Classical.propDecidable in
private lemma closedCycle_apply {F X : Scheme.{u}} [IsNoetherian X] (f : F ⟶ X)
    [IsClosedImmersion f] {d : ℤ} (x : CyclePoint X d) :
    closedCycle d f x =
      if x.1 ∈ genericPointsIn (Set.range f) then
        ((Module.length (X.presheaf.stalk x.1) (ModuleStalk (closedModule f) x.1)).toNat : ℤ)
      else 0 := by
  classical
  change (if x.1 ∈ genericPointsIn (closure (moduleSupport (closedModule f))) then
    ((Module.length (X.presheaf.stalk x.1) (ModuleStalk (closedModule f) x.1)).toNat : ℤ)
    else 0) = _
  rw [ChowCycleGroups.closedModuleSupport f, f.isClosedEmbedding.isClosed_range.closure_eq]

open Specs.SchemeFoundations.MovingProjectionSampleMultiplicity

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- Local equality at the samples and the resulting fundamental cycle decomposition. -/
theorem sampleMultiplicity : sampleMultiplicityType.{u} := by
  classical
  intro k _ _ d X Y Z _ p _ _ π _ _ z _ hd S hS hSample F f _ g H
  dsimp only
  have : IsNoetherian X := ChowCycleGroups.finiteTypeNoetherian (π ≫ p)
  let m := z ≫ π
  let W := m.image
  let w := m.imageι
  let h := m.toImage
  let pW := w ≫ p
  have hm : IsFinite m := inferInstanceAs (IsFinite (z ≫ π))
  have : IsFinite (h ≫ w) := m.toImage_imageι.symm ▸ hm
  have : IsFinite h := IsFinite.of_comp h w
  have : IsSchemeTheoreticallyDominant h := toImage_schematicallyDominant m
  have : IsReduced W := IsSchemeTheoreticallyDominant.isReduced h
  have hsurj : Function.Surjective h := by
    have hdense := m.toImage.denseRange.closure_eq
    rw [m.toImage.isClosedMap.isClosed_range.closure_eq] at hdense
    exact Set.range_eq_univ.mp hdense
  have : IrreducibleSpace W := hsurj.irreducibleSpace h.continuous
  have hW : IsIntegral W := isIntegral_of_irreducibleSpace_of_isReduced _
  have hmg : h (genericPoint Z) = genericPoint W := by
    have hh := (genericPoint_spec Z).image h.continuous
    rw [Set.image_univ, hsurj.range_eq, closure_univ] at hh
    exact hh.eq (genericPoint_spec W)
  have hdW : topologicalKrullDim W = (d : WithBot ℕ∞) := by
    have e := pointDim_finite pW h (genericPoint Z)
    rw [hmg, pointDim_genericPoint, pointDim_genericPoint, hd] at e
    exact e.symm
  let j := H.lift z h m.toImage_imageι.symm
  have hjf : j ≫ f = z := H.lift_fst _ _ _
  have hjg : j ≫ g = h := H.lift_snd _ _ _
  have hj : IsClosedImmersion j := by
    have : IsClosedImmersion (j ≫ f) := hjf ▸ (inferInstance : IsClosedImmersion z)
    exact IsClosedImmersion.of_comp_isClosedImmersion j f
  have hjf' (s : Z) : f (j s) = z s := congrArg (fun a : Z ⟶ X => a s) hjf
  have hagree (x : X) (hx : x ∈ S) :
      ∃ U : X.Opens, x ∈ U ∧ IsIso (j ∣_ (f ⁻¹ᵁ U)) := by
    obtain ⟨hc, ⟨s, rfl⟩, ⟨U, hsU, hEt⟩, hunique⟩ := hSample x hx
    have hcs : IsClosed ({s} : Set Z) := by
      apply (z.isClosedEmbedding.isClosed_iff_image_isClosed).mpr
      simpa only [Set.image_singleton] using hc
    let E := f ⁻¹ᵁ U
    have HE : IsPullback (f ∣_ U) (E.ι ≫ g) (U.ι ≫ π) w :=
      (isPullback_morphismRestrict f U).paste_vert H
    have : Etale (E.ι ≫ g) := MorphismProperty.of_isPullback HE hEt
    have : IsFinite (j ≫ g) := hjg ▸ (inferInstance : IsFinite h)
    have : IsSchemeTheoreticallyDominant (j ≫ g) :=
      hjg ▸ (inferInstance : IsSchemeTheoreticallyDominant h)
    have hu (t : Z) (he : g (j t) = g (j s)) : t = s := by
      apply z.isClosedEmbedding.injective
      apply hunique
      have he' := congrArg w he
      have comp_eq (v : Z) : w (g (j v)) = π (z v) := by
        change (j ≫ g ≫ w) v = (z ≫ π) v
        rw [← Category.assoc, hjg, m.toImage_imageι]
      exact (comp_eq t).symm.trans (he'.trans (comp_eq s))
    obtain ⟨A, hA, hIso⟩ := localAgreement pW j g f s hcs hu E (by
      change f (j s) ∈ U
      rwa [hjf'])
    exact ⟨A, hjf' s ▸ hA, hIso⟩
  have : IsFinite g := MorphismProperty.of_isPullback H (inferInstance : IsFinite π)
  have : Flat g := MorphismProperty.of_isPullback H (inferInstance : Flat π)
  have hdim (y : X) (hy : y ∈ genericPointsIn (Set.range f)) : HasDimension (pointDim y) d := by
    rw [genericPointsIn_range f] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    obtain ⟨v, hv, hvw⟩ := flat_generalizing g (genericPoint_specializes (g t))
    have hgt : g t = genericPoint W := (eq_of_generic_specializes ht hv) ▸ hvw
    have e := pointDim_finite pW g t
    rw [hgt, pointDim_genericPoint, hdW] at e
    exact ⟨by positivity, by simpa only [Int.toNat_natCast, pointDim_closedImmersion] using e⟩
  let η := genericPoint Z
  obtain ⟨x₀, hx₀⟩ := hS
  obtain ⟨s₀, hs₀⟩ := (hSample x₀ hx₀).2.1
  obtain ⟨U₀, hU₀, _⟩ := hagree x₀ hx₀
  have hs₀U : j s₀ ∈ f ⁻¹ᵁ U₀ := by
    change f (j s₀) ∈ U₀
    rwa [hjf', hs₀]
  have hηF : j η ∈ genericPoints F := generic_of_local_iso j _ hs₀U
  have hηX : z η ∈ genericPointsIn (Set.range f) := by
    rw [genericPointsIn_range f, ← hjf' η]
    exact ⟨j η, hηF, rfl⟩
  have hηU : η ∈ j ⁻¹ᵁ (f ⁻¹ᵁ U₀) :=
    specializes_iff_forall_open.mp (genericPoint_specializes s₀) _ (j ⁻¹ᵁ (f ⁻¹ᵁ U₀)).isOpen hs₀U
  have hIsoη : IsIso (j.stalkMap η) := by
    apply (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms _)
      (morphismRestrictStalkMap j (f ⁻¹ᵁ U₀) ⟨η, hηU⟩)).mp
    change IsIso ((j ∣_ (f ⁻¹ᵁ U₀)).stalkMap ⟨η, hηU⟩)
    infer_instance
  have hfieldZ : IsField (Z.presheaf.stalk η) := Field.toIsField Z.functionField
  have hfieldF : IsField (F.presheaf.stalk (j η)) :=
    (asIso (j.stalkMap η)).commRingCatIsoToRingEquiv.isField hfieldZ
  have hlen : Module.length (X.presheaf.stalk (z η))
      (ModuleStalk (closedModule f) (z η)) = 1 :=
    (congrArg (fun y : X => Module.length (X.presheaf.stalk y)
      (ModuleStalk (closedModule f) y)) (hjf' η)).symm.trans (closedModule_length_of_field f _ hfieldF)
  refine ⟨hW, hdW, ⟨j, hjf, hjg, hagree⟩, hdim, hηX, hlen, ?_⟩
  let γ : CyclePoint X d := ⟨z η, hdim _ hηX⟩
  have hzcyc : closedCycle d z = Finsupp.single γ 1 := by
    ext y
    have hgen : genericPointsIn (Set.range z) = {z η} := by
      rw [genericPointsIn_range z, genericPoints_eq_singleton, Set.image_singleton]
    rw [closedCycle_apply, hgen]
    by_cases hy : y = γ
    · subst y
      have hlenZ := closedModule_length_of_field z η hfieldZ
      change (if z η ∈ ({z η} : Set X) then
          ((Module.length (X.presheaf.stalk (z η)) (ModuleStalk (closedModule z) (z η))).toNat : ℤ)
          else 0) = _
      simp [hlenZ]
    · have hne : y.1 ≠ z η := fun hEq => hy (Subtype.ext hEq)
      simp [hne, hy]
  have hγ : closedCycle d f γ = 1 := by
    rw [closedCycle_apply, ite_eq_left hηX, hlen]
    rfl
  let r := closedCycle d f - closedCycle d z
  refine ⟨r, by dsimp [r]; abel, ?_⟩
  intro y hy
  have hyne : y ≠ γ := by
    rintro rfl
    exact (Finsupp.mem_support_iff.mp hy) (by simp [r, hγ, hzcyc])
  have hr : r y = closedCycle d f y := by
    simp [r, hzcyc, hyne]
  have hygen : y.1 ∈ genericPointsIn (Set.range f) := by
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hy) (by rw [hr, closedCycle_apply, ite_eq_right hn])
  have hpos : 0 < r y := by
    have hmem : y.1 ∈ genericPointsIn (moduleSupport (closedModule f)) := by
      rwa [ChowCycleGroups.closedModuleSupport f]
    have hfinite := ChowCycleGroups.genericStalkLength (closedModule f) y.1
      (ChowCycleGroups.closedModuleCoherent f) hmem
    have hsupport : y.1 ∈ moduleSupport (closedModule f) := by
      rw [ChowCycleGroups.closedModuleSupport f]
      obtain ⟨t, _, hty⟩ := hygen
      exact hty ▸ t.property
    have hnontrivial : Nontrivial (ModuleStalk (closedModule f) y.1) := hsupport
    have hne := (Module.length_pos (R := X.presheaf.stalk y.1)
      (M := ModuleStalk (closedModule f) y.1)).ne'
    rw [hr, closedCycle_apply, ite_eq_left hygen]
    exact_mod_cast ENat.toNat_pos hne (Module.length_ne_top_iff.mpr hfinite)
  obtain ⟨t, ht, hty⟩ := (genericPointsIn_range f).le hygen
  refine ⟨hpos, fun heq => hyne (Subtype.ext heq), ?_, ?_⟩
  · exact f.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr ⟨t, hty⟩)
  · intro x hx hclosure
    obtain ⟨s, hs⟩ := (hSample x hx).2.1
    obtain ⟨U, hUx, _⟩ := hagree x hx
    have hsU : j s ∈ f ⁻¹ᵁ U := by
      change f (j s) ∈ U
      rwa [hjf', hs]
    have htsp : t ⤳ j s := f.isClosedEmbedding.isInducing.specializes_iff.mp (by
      rw [hty, hjf', hs]
      exact specializes_iff_mem_closure.mpr hclosure)
    have heq := generic_eq_of_specializes_sample j _ hsU ht htsp
    exact hyne (Subtype.ext (hty.symm.trans ((congrArg f heq).trans (hjf' η))))

end
end SchemeFoundations.MovingProjectionSampleMultiplicity
