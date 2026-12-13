import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaHigherCover
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaDvrCover
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaNoetherianCyclic

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open scoped AlgebraicGeometry nonZeroDivisors
universe u
noncomputable section
namespace GeoVolumeTwo.EtaNoetherianCyclic
open EtaGenericSection EtaHigherCover EtaNormalCover EtaTorsor
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000

lemma flatLocalSpec {X : Scheme.{u}} (x : X) : Flat (X.fromSpecStalk x) := by
  obtain ⟨_,⟨U,hU,rfl⟩,hx,-⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hx, IsAffineOpen.fromSpecStalk]
  let := (X.presheaf.germ U x hx).hom.toAlgebra
  have h := hU.isLocalization_stalk ⟨x,hx⟩
  have : Flat (Spec.map (X.presheaf.germ U x hx)) := by
    rw [Flat.SpecMap_iff]
    exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat (S := X.presheaf.stalk x) (hU.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl)
  infer_instance

lemma isoStalk {T X : Scheme.{u}} (g : T ⟶ X) [Flat g] [SurjectiveOnStalks g]
    (t : T) : IsIso (g.stalkMap t) := by
  have hf : (g.stalkMap t).hom.FaithfullyFlat := by
    algebraize [(g.stalkMap t).hom]
    exact @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
      (Flat.stalkMap g t) (g.toLRSHom.prop t)
  exact (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hf.injective,g.stalkMap_surjective t⟩

lemma stalkComparison {T X Y : Scheme.{u}} (f : Y ⟶ X) (g : T ⟶ X)
    [Flat g] [SurjectiveOnStalks g] (z : ↥(pullback f g : Scheme.{u})) :
    Nonempty (Arrow.mk (f.stalkMap (pullback.fst f g z)) ≅
      Arrow.mk ((pullback.snd f g).stalkMap z)) := by
  have := isoStalk g (pullback.snd f g z)
  have : SurjectiveOnStalks (pullback.fst f g) := MorphismProperty.pullback_fst f g ‹SurjectiveOnStalks g›
  have := isoStalk (pullback.fst f g) z
  exact ⟨Arrow.isoMk' _ _
    (TopCat.Presheaf.stalkCongr _ (.of_eq <| by rw [← Scheme.Hom.comp_apply, pullback.condition]; simp) ≪≫ asIso (g.stalkMap (pullback.snd f g z)))
    (asIso ((pullback.fst f g).stalkMap z))
    (by simp [← Scheme.Hom.stalkMap_comp,
      Scheme.Hom.stalkMap_congr_hom _ _ (pullback.condition (f := f) (g := g))])⟩

lemma etaleOfGood {X : Scheme.{u}} (Y : Over X) [LocallyOfFinitePresentation Y.hom]
    (h : ∀ x : X, Etale (structureMap Y (X.fromSpecStalk x))) : Etale Y.hom := by
  have H (y : Y.left) : (Y.hom.stalkMap y).hom.Flat ∧
      (Y.hom.stalkMap y).hom.FormallyUnramified := by
    let g := X.fromSpecStalk (Y.hom y)
    have : Flat g := flatLocalSpec _
    have : Etale (pullback.snd Y.hom g) := h _
    obtain ⟨z,hz,-⟩ := Scheme.Pullback.exists_preimage_pullback (f := Y.hom) (g := g)
      y (closedPoint _) Scheme.fromSpecStalk_closedPoint.symm
    obtain ⟨e⟩ := stalkComparison Y.hom g z
    rw [hz] at e
    exact ⟨(RingHom.Flat.respectsIso.arrow_mk_iso_iff e).mpr (Flat.stalkMap _ _),
      (RingHom.FormallyUnramified.respectsIso.arrow_mk_iso_iff e).mpr
        (FormallyUnramified.stalkMap _ _)⟩
  exact Etale.iff_flat_and_formallyUnramified.mpr
    ⟨Flat.of_stalkMap _ (fun y => (H y).1),
      HasRingHomProperty.of_stalkMap RingHom.FormallyUnramified.ofLocalizationPrime
        (fun y => (H y).2), inferInstance⟩

open EtaPuncturedSections

section Induction
variable {A : Type u} [CommRing A] [IsNoetherianRing A] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of A)) (Y : Over X)

abbrev localCurve (q : Spec (.of A)) :=
  (baseChange ((Spec (.of A)).fromSpecStalk q)).obj (Over.mk f)

abbrev localCover (q : Spec (.of A)) : Over (localCurve f q).left :=
  (baseChange (pullback.fst f ((Spec (.of A)).fromSpecStalk q))).obj Y

lemma smaller (q : Spec (.of A)) (z : (localCurve f q).left)
    (hz : (localCurve f q).hom z ≠ closedPoint _) :
    (f (pullback.fst f ((Spec (.of A)).fromSpecStalk q) z)).asIdeal.height <
      q.asIdeal.height := by
  let g := (Spec (.of A)).fromSpecStalk q
  let v := (localCurve f q).hom z
  have e : f (pullback.fst f g z) = g v := by
    rw [← Scheme.Hom.comp_apply, pullback.condition]; rfl
  rw [e]
  apply Ideal.height_strict_mono_of_isPrime
  apply lt_of_le_of_ne
  · apply (PrimeSpectrum.le_iff_specializes (g v) q).mpr
    have h := (specializes_closedPoint v).map g.continuous
    rwa [show g (closedPoint _) = q from Scheme.fromSpecStalk_closedPoint] at h
  · exact fun he => hz (g.injective ((PrimeSpectrum.ext he).trans Scheme.fromSpecStalk_closedPoint.symm))

end Induction

lemma dvrOrHigher (A : Type u) [CommRing A] [IsDomain A] (p : Ideal A) [p.IsPrime]
    (hp : p ≠ ⊥) (D : Type u) [CommRing D] [Algebra A D] [IsLocalization.AtPrime D p]
    [IsDomain D] [IsLocalRing D] [IsIntegrallyClosed D] [IsNoetherianRing D] :
    IsDiscreteValuationRing D ∨ 2 ≤ ringKrullDim D := by
  have hd := IsLocalization.AtPrime.ringKrullDim_eq_height p D
  by_cases h : 1 < p.height
  · right
    rw [hd]
    exact WithBot.coe_le_coe.mpr ((ENat.add_one_le_iff (by simp : (1 : ℕ∞) ≠ ⊤)).mpr h)
  left
  have hn := IsLocalization.AtPrime.not_isField A hp D
  apply ((IsDiscreteValuationRing.TFAE D hn).out 1 4).mpr
  refine ⟨inferInstance, maximalIdeal D, ⟨?_,inferInstance⟩, ?_⟩
  · exact fun he => hn ((IsLocalRing.isField_iff_maximalIdeal_eq).mpr he)
  · rintro q ⟨hq,hq'⟩
    apply (le_maximalIdeal hq'.ne_top).eq_or_lt.resolve_right
    intro hlt
    have ht : (maximalIdeal D).height ≤ 1 := by
      apply WithBot.coe_le_coe.mp
      apply (Ideal.height_le_ringKrullDim_of_ne_top (maximalIdeal.isMaximal D).ne_top).trans
      rw [hd]
      exact WithBot.coe_le_coe.mpr (le_of_not_gt h)
    exact hq (Ideal.height_eq_zero_iff_eq_bot.mp (Order.lt_one_iff.mp
      ((Ideal.height_strict_mono_of_isPrime hlt).trans_le ht)))

lemma heightInduction {A : Type u} [CommRing A] [IsNoetherianRing A]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) (Y : Over X) [LocallyOfFinitePresentation Y.hom]
    (gen : ∀ x : X, (f x).asIdeal = ⊥ → Good Y x)
    (step : ∀ q : Spec (.of A), q.asIdeal ≠ ⊥ →
      Etale (structureMap (localCover f Y q) ((localCurve f q).hom ⁻¹ᵁ punctured ((Spec (.of A)).presheaf.stalk q)).ι) →
      ∀ z : (localCurve f q).left, (localCurve f q).hom z = closedPoint _ →
        Good (localCover f Y q) z) : Etale Y.hom := by
  apply etaleOfGood
  intro x
  change Good Y x
  induction hn : (f x).asIdeal.height using WellFoundedLT.induction generalizing x with
  | ind n ih =>
    let q := f x
    by_cases hq : q.asIdeal = ⊥
    · exact gen x hq
    let g := (Spec (.of A)).fromSpecStalk q
    let a := pullback.fst f g
    let W := (localCurve f q).hom ⁻¹ᵁ punctured ((Spec (.of A)).presheaf.stalk q)
    have : LocallyOfFinitePresentation (localCover f Y q).hom := MorphismProperty.pullback_snd _ _ ‹LocallyOfFinitePresentation Y.hom›
    have : LocallyOfFinitePresentation (structureMap (localCover f Y q) W.ι) := MorphismProperty.pullback_snd _ _ this
    have hW : Etale (structureMap (localCover f Y q) W.ι) := by
      apply etaleOfGood
      intro v
      apply goodPull
      apply goodPull
      exact ih _ ((smaller f q (W.ι v) v.property).trans_eq hn) _ rfl
    obtain ⟨z,hz,hc⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := g)
      x (closedPoint _) Scheme.fromSpecStalk_closedPoint.symm
    have hg := step q hq hW z hc
    let b := (localCurve f q).left.fromSpecStalk z
    have : Flat g := flatLocalSpec q
    have : Flat b := flatLocalSpec z
    have : Flat a := by unfold a; infer_instance
    have he := transport ((baseChangeComp b a).app Y) hg
    have hd := descend Y (b ≫ a) he (closedPoint _)
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecStalk_closedPoint] at hd
    exact hz ▸ (show Good Y (pullback.fst f g z) from hd)

/-- Extension follows once the normalization is étale. -/
lemma actionExtension {X D : Scheme.{u}} {M : Type u} [Group M]
    (j : D ⟶ X) (Y : D.Etale) (r : M → (Y ⟶ Y))
    [QuasiCompact (Y.hom ≫ j)] [QuasiSeparated (Y.hom ≫ j)]
    (hu : UniqueModel j Y.hom) (ha : Action (Y.hom ≫ j) (fun m => (r m).left))
    (he : Etale (Y.hom ≫ j).fromNormalization) :
    ∃ (Z : X.Etale) (s : M → (Z ⟶ Z)), SchemeTorsor Z s ∧ ∃ a : Y.left ⟶ Z.left,
      IsPullback Y.hom a j Z.hom ∧ ∀ g, (r g).left ≫ a = a ≫ (s g).left := by
  obtain ⟨s,_,hs,ht⟩ := ha
  obtain ⟨t,ht',ht⟩ := ht
  refine ⟨_, t, ht, (Y.hom ≫ j).toNormalization, hu.1, fun g => ?_⟩
  rw [ht']
  exact (hs g).2.symm

lemma genericGood {X T D : Scheme.{u}} (j : D ⟶ X) [Flat j]
    (a : T ⟶ D) [Etale a] [QuasiCompact (a ≫ j)] [QuasiSeparated (a ≫ j)]
    (hu : UniqueModel j a) (x : X) (hx : x ∈ Set.range j) :
    Good (Over.mk (a ≫ j).fromNormalization) x := by
  obtain ⟨d,rfl⟩ := hx
  apply descend _ j _ d
  have h := hu.1.flip
  change Etale (pullback.snd (a ≫ j).fromNormalization j)
  rw [← h.isoPullback_inv_snd]
  infer_instance


lemma sheetsIso {K M : Type u} [CommRing K] [Finite M] (D : Sheets (Spec (.of K)) M) :
    Nonempty (sheets K M ≅ (Scheme.Etale.forget _).obj D.G) := by
  let S : Scheme.{u} := Spec (.of K)
  let T := Scheme.Etale.mk (𝟙 S)
  let i (m : M) : S ⟶ D.G.left := (D.label T m).left
  have hi (m : M) : i m ≫ D.G.hom = 𝟙 S := MorphismProperty.Over.w (D.label T m)
  have : ∀ m, IsOpenImmersion (i m) := fun m => EtaLocSys.sectionOpen _ _ (hi m)
  have ho : IsOpenImmersion (Sigma.desc i) := by
    apply isOpenImmersion_sigmaDesc
    intro m n h
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
    exact h (D.disjoint m n ((D.t.from T).left x) ((D.t.from T).left y) hy.symm)
  have hs : Surjective (Sigma.desc i) := by
    rw [surjective_iff]
    intro x
    have hx : x ∈ ⋃ m, Set.range (D.i m).left := D.cover.symm ▸ Set.mem_univ _
    obtain ⟨m,y,rfl⟩ := Set.mem_iUnion.mp hx
    let a : D.T ⟶ T := MorphismProperty.Over.homMk D.T.hom (Category.comp_id _)
    have ht : D.T.hom ≫ (D.t.from T).left = 𝟙 _ :=
      congrArg (fun l : D.T ⟶ D.T => l.left) (D.t.hom_ext (a ≫ D.t.from T) (𝟙 _))
    refine ⟨Sigma.ι (fun _ : M => S) m (D.T.hom y), ?_⟩
    rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]
    change (D.T.hom ≫ (D.t.from T).left ≫ (D.i m).left) y = _
    rw [← Category.assoc, ht, Category.id_comp]
    rfl
  have : IsIso (Sigma.desc i) := (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨ho,hs⟩
  let e := sigmaSpec (fun _ : M => CommRingCat.of K)
  let b := asIso (Sigma.desc i)
  refine ⟨Over.isoMk ((asIso e).symm ≪≫ b) ?_⟩
  change (inv e ≫ Sigma.desc i) ≫ D.G.hom = sp (algebraMap K (M → K))
  rw [Category.assoc, IsIso.inv_comp_eq]
  apply Sigma.hom_ext
  intro m
  rw [Sigma.ι_comp_desc_assoc, hi, show e = sigmaSpec _ from rfl, ι_sigmaSpec_assoc,
    sp, ← Spec.map_comp]
  exact (Spec.map_id _).symm

open GeoVolumeTwo.Etale

lemma splitPoint (sub : Specs.GeoVolumeTwo.EtaLocSys.subcanonical.{u})
    (bc : Specs.GeoVolumeTwo.EtaTorsor.baseChange.{u})
    (tr : Specs.GeoVolumeTwo.EtaTorsor.trivial.{u})
    {K M : Type u} [Field K] [Group M] [Finite M]
    {X : Scheme.{u}} (Y : X.Etale) (r : M → (Y ⟶ Y)) (hr : SchemeTorsor Y r)
    (j : Spec (.of K) ⟶ X) (t : Spec (.of K) ⟶ Y.left) (ht : t ≫ Y.hom = j) :
    Nonempty ((baseChange j).obj (Over.mk Y.hom) ≅ sheets K M) := by
  have := sub X
  have := sub (Spec (.of K))
  let T := Scheme.Etale.mk (𝟙 (Spec (.of K)))
  have hT : IsTerminal T := by
    apply IsTerminal.ofUniqueHom (fun U => MorphismProperty.Over.homMk U.hom (Category.comp_id _))
    intro U a
    apply MorphismProperty.Over.Hom.ext
    exact (Category.comp_id a.left).symm.trans (MorphismProperty.Over.w a)
  let a : T ⟶ (change j).obj Y :=
    MorphismProperty.Over.homMk (pullback.lift t (𝟙 _) (by rw [ht,Category.id_comp]))
      (pullback.lift_snd ..)
  obtain ⟨D,e,-⟩ := (tr _ M _ _ (bc j M Y r hr).1 T hT).mp ⟨a⟩
  obtain ⟨d⟩ := sheetsIso D
  exact ⟨((Scheme.Etale.forget _).mapIso e).symm ≪≫ d.symm⟩

section Comparison

variable {X Y Z : Scheme.{u}}

abbrev model (p : Y ⟶ X) [QuasiCompact p] [QuasiSeparated p] : Over X :=
  Over.mk p.fromNormalization

lemma modelIso (p : Y ⟶ X) (q : Z ⟶ X) [QuasiCompact p] [QuasiSeparated p]
    [QuasiCompact q] [QuasiSeparated q] (e : Y ≅ Z) (he : e.hom ≫ q = p) :
    Nonempty (model p ≅ model q) := by
  have he' : e.inv ≫ p = q := by rw [← he, Iso.inv_hom_id_assoc]
  let a := p.normalizationDesc (e.hom ≫ q.toNormalization) q.fromNormalization
    (by simp [he])
  let b := q.normalizationDesc (e.inv ≫ p.toNormalization) p.fromNormalization
    (by simp [he'])
  have ha : a ≫ q.fromNormalization = p.fromNormalization := p.normalizationDesc_comp ..
  have hb : b ≫ p.fromNormalization = q.fromNormalization := q.normalizationDesc_comp ..
  have ha' : p.toNormalization ≫ a = e.hom ≫ q.toNormalization := p.toNormalization_normalizationDesc ..
  have hb' : q.toNormalization ≫ b = e.inv ≫ p.toNormalization := q.toNormalization_normalizationDesc ..
  refine ⟨Over.isoMk (show p.normalization ≅ q.normalization from ⟨a,b,?_,?_⟩) ha⟩
  · apply Scheme.Hom.normalization.hom_ext p _ _ p.fromNormalization
    · rw [← Category.assoc, ha', Category.assoc, hb', Iso.hom_inv_id_assoc, Category.comp_id]
    · rw [Category.assoc,hb,ha]
    · simp
  · apply Scheme.Hom.normalization.hom_ext q _ _ q.fromNormalization
    · rw [← Category.assoc, hb', Category.assoc, ha', Iso.inv_hom_id_assoc, Category.comp_id]
    · rw [Category.assoc,ha,hb]
    · simp

variable {A D : Type u} [CommRing A] [CommRing D] [Algebra A D]

lemma localizedSections (M : Submonoid A) [IsLocalization M D]
    (f : X ⟶ Spec (.of A)) (U : X.Opens) (hu : IsAffineOpen U) :
    let g := sp (algebraMap A D)
    let j := pullback.fst f g
    letI := (j.app U).hom.toAlgebra
    ∃ N : Submonoid Γ(X,U), IsLocalization N Γ(pullback f g,j ⁻¹ᵁ U) := by
  intro g j
  let k : (⊤ : (Spec (.of D)).Opens) ≤ g ⁻¹ᵁ ⊤ := by simp
  let l : U ≤ f ⁻¹ᵁ ⊤ := by simp
  have eq : j ⁻¹ᵁ U = j ⁻¹ᵁ U ⊓ (pullback.snd f g) ⁻¹ᵁ ⊤ := by simp
  have h := (isIso_pushoutSection_iff (.of_hasPullback f g) k l eq).mp
    (isIso_pushoutSection_of_isAffineOpen _ _ _ _ (isAffineOpen_top _) (isAffineOpen_top _) hu)
  rw [Scheme.Hom.appLE_eq_app] at h
  let a := (Scheme.ΓSpecIso (.of A)).inv ≫ f.appLE ⊤ U l
  let c := (Scheme.ΓSpecIso (.of D)).inv ≫ (pullback.snd f g).appLE ⊤ (j ⁻¹ᵁ U) (by simp)
  have sq : IsPushout a (CommRingCat.ofHom (algebraMap A D)) (j.app U) c :=
    h.of_iso (Scheme.ΓSpecIso (.of A)) (.refl _) (Scheme.ΓSpecIso (.of D)) (.refl _)
      (by simp [a]) (Scheme.ΓSpecIso_naturality _) (by simp [j]) (by simp [c])
  let := a.hom.toAlgebra
  let := c.hom.toAlgebra
  let := (j.app U).hom.toAlgebra
  let := (a ≫ j.app U).hom.toAlgebra
  have : IsScalarTower A Γ(X,U) Γ(pullback f g,j ⁻¹ᵁ U) := .of_algebraMap_eq' rfl
  have : IsScalarTower A D Γ(pullback f g,j ⁻¹ᵁ U) :=
    .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom sq.w)
  exact ⟨_, (Algebra.isLocalization_iff_isPushout M D).mpr
    (CommRingCat.isPushout_iff_isPushout.mp sq)⟩
end Comparison

section Fraction
variable {X S T K L : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S) [Mono g]
    (i : K ⟶ S) (j : L ⟶ T)

omit [Mono g] in
lemma fractionSquare (e : L ≅ K) (w : e.hom ≫ i = j ≫ g) :
    ∃ a : pullback (pullback.snd f g) j ≅ pullback f i,
      a.hom ≫ pullback.fst f i = pullback.fst _ _ ≫ pullback.fst f g ∧
      a.hom ≫ pullback.snd f i = pullback.snd _ _ ≫ e.hom := by
  have h := (IsPullback.of_hasPullback (pullback.snd f g) j).paste_horiz
    (IsPullback.of_hasPullback f g)
  have h' : IsPullback (pullback.fst (pullback.snd f g) j ≫ pullback.fst f g)
      (pullback.snd _ _ ≫ e.hom) f i :=
    h.of_iso (.refl _) (.refl _) e (.refl _) (by simp) (by simp) (by simp) (by simp [w])
  exact ⟨h'.isoPullback,h'.isoPullback_hom_fst,h'.isoPullback_hom_snd⟩

lemma fractionIso (A D : Type u) [CommRing A] [CommRing D] [IsDomain A] [IsDomain D]
    [Algebra A D] (M : Submonoid A) [IsLocalization M D] (hm : M ≤ A⁰) :
    ∃ e : Spec (.of (FractionRing D)) ≅ Spec (.of (FractionRing A)),
      e.hom ≫ sp (algebraMap A (FractionRing A)) =
        sp (algebraMap D (FractionRing D)) ≫ sp (algebraMap A D) := by
  let := IsLocalization.localizationAlgebraOfSubmonoidLe D (FractionRing A) M A⁰ hm
  have := IsLocalization.localization_isScalarTower_of_submonoid_le D (FractionRing A) M A⁰ hm
  have := IsFractionRing.isFractionRing_of_isLocalization M D (FractionRing A) hm
  let a := IsLocalization.algEquiv D⁰ (FractionRing A) (FractionRing D)
  let b := a.toRingEquiv.toCommRingCatIso
  refine ⟨Scheme.Spec.mapIso b.op, ?_⟩
  change Spec.map b.hom ≫ _ = _
  rw [sp,sp,sp,← Spec.map_comp,← Spec.map_comp]
  congr 1
  ext x
  change a (algebraMap A (FractionRing A) x) = algebraMap D (FractionRing D) (algebraMap A D x)
  rw [IsScalarTower.algebraMap_apply A D (FractionRing A),a.commutes]

end Fraction

open GeoVolumeTwo.Etale

lemma changeModel {X Z V W : Scheme.{u}} (j : Z ⟶ X) (k : W ⟶ V)
    (b : V ⟶ X) [Mono b] (a : W ≅ Z) (ha : a.hom ≫ j = k ≫ b)
    (Y : Z.Etale) [QuasiCompact (Y.hom ≫ j)] [QuasiSeparated (Y.hom ≫ j)]
    [QuasiCompact (((change a.hom).obj Y).hom ≫ k)]
    [QuasiSeparated (((change a.hom).obj Y).hom ≫ k)]
    (hc : IsIso ((Y.hom ≫ j).normalizationPullback b)) :
    Nonempty ((baseChange b).obj (model (Y.hom ≫ j)) ≅ model (((change a.hom).obj Y).hom ≫ k)) := by
  have h : IsPullback a.hom k j b := .of_horiz_isIso_mono ⟨ha⟩
  have h' := (IsPullback.of_hasPullback Y.hom a.hom).paste_vert h
  obtain ⟨d⟩ := modelIso (((change a.hom).obj Y).hom ≫ k) _ h'.isoPullback h'.isoPullback_hom_snd
  let e : model (pullback.snd (Y.hom ≫ j) b) ≅ (baseChange b).obj (model (Y.hom ≫ j)) :=
    Over.isoMk (asIso ((Y.hom ≫ j).normalizationPullback b))
      (Scheme.Hom.normalizationPullback_snd ..)
  exact ⟨e.symm ≪≫ d.symm⟩

lemma changePoint {X S T K L : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S) [Mono g]
    (i : K ⟶ S) (j : L ⟶ T) (σ : S ⟶ X) (hσ : σ ≫ f = 𝟙 _)
    (e : L ≅ K) (w : e.hom ≫ i = j ≫ g)
    (a : pullback (pullback.snd f g) j ≅ pullback f i)
    (ha : a.hom ≫ pullback.fst f i = pullback.fst _ _ ≫ pullback.fst f g)
    (ha' : a.hom ≫ pullback.snd f i = pullback.snd _ _ ≫ e.hom)
    (Y : (pullback f i).Etale) (t : K ⟶ Y.left)
    (ht : t ≫ Y.hom ≫ pullback.fst f i = i ≫ σ)
    (ht' : t ≫ Y.hom ≫ pullback.snd f i = 𝟙 _) :
    let s := pullback.lift (g ≫ σ) (𝟙 T) (by simp [hσ])
    let Z := (change a.hom).obj Y
    ∃ u : L ⟶ Z.left, u ≫ Z.hom ≫ pullback.fst _ _ = j ≫ s ∧
      u ≫ Z.hom ≫ pullback.snd _ _ = 𝟙 _ := by
  intro s Z
  let v := e.hom ≫ t ≫ Y.hom ≫ a.inv
  let u : L ⟶ pullback Y.hom a.hom := pullback.lift (e.hom ≫ t) v (by simp [v])
  refine ⟨u,?_,?_⟩
  · apply (cancel_mono (pullback.fst f g)).mp
    change (u ≫ pullback.snd Y.hom a.hom ≫ _) ≫ _ = _
    simp only [Category.assoc, ← ha, pullback.lift_fst, s]
    simp [u,v,ht, reassoc_of% w]
  · change u ≫ pullback.snd Y.hom a.hom ≫ _ = _
    apply (cancel_mono e.hom).mp
    simp only [Category.assoc, ← ha']
    simp [u,v,ht']

open Specs.SchemeFoundations.NormalSchemes

section Chart
variable {B D : Type u} [CommRing B] [CommRing D]

lemma baseRing {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (hn : isNormal X)
    [Nontrivial B] (b : Spec (.of B) ⟶ X) [IsOpenImmersion b] :
    IsDomain B ∧ IsIntegrallyClosed B ∧ IsNoetherianRing B := by
  have := isIntegral_of_isOpenImmersion b
  have hn' : isNormal (Spec (.of B)) := by
    intro y
    let e := (asIso (b.stalkMap y)).commRingCatIsoToRingEquiv
    obtain ⟨hd,hc⟩ := hn (b y)
    exact ⟨e.symm.injective.isDomain, IsIntegrallyClosed.of_equiv e⟩
  have : Nonempty (⊤ : (Spec (.of B)).Opens) := ⟨⟨Classical.arbitrary (PrimeSpectrum B),trivial⟩⟩
  have := closedSections hn' ⊤ (isAffineOpen_top _)
  let e := (Scheme.ΓSpecIso (.of B)).commRingCatIsoToRingEquiv
  have := LocallyOfFiniteType.isLocallyNoetherian b
  exact ⟨e.symm.injective.isDomain,IsIntegrallyClosed.of_equiv e,
    isLocallyNoetherian_Spec.mp this⟩

lemma closureCongr {R C : Type u} [CommRing R] [CommRing C]
    [Algebra B R] [Algebra B C] [Algebra R C] [IsScalarTower B R C]
    (hs : Function.Surjective (algebraMap B R)) :
    ∃ e : integralClosure B C ≃+* integralClosure R C, ∀ x : B,
      e (algebraMap B _ x) = algebraMap R _ (algebraMap B R x) := by
  have : Algebra.IsIntegral B R := Algebra.isIntegral_of_surjective hs
  let e : integralClosure B C ≃+* integralClosure R C :=
    { toFun := fun x => ⟨x.val,x.property.tower_top⟩
      invFun := fun y => ⟨y.val,isIntegral_trans _ y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact ⟨e,fun x => Subtype.ext (IsScalarTower.algebraMap_apply B R C x)⟩

lemma affineModel {P : Scheme.{u}} (p : P ⟶ Spec (.of B)) [QuasiCompact p] [QuasiSeparated p] :
    letI := ((Scheme.ΓSpecIso (.of B)).inv ≫ p.app ⊤).hom.toAlgebra
    Nonempty (Over.mk p.fromNormalization ≅
      Over.mk (sp (algebraMap B (integralClosure B Γ(P,p ⁻¹ᵁ ⊤))))) := by
  let R := Γ(Spec (.of B),⊤)
  let C := Γ(P,p ⁻¹ᵁ ⊤)
  let u := (Scheme.ΓSpecIso (.of B)).inv
  let := u.hom.toAlgebra
  let := (p.app ⊤).hom.toAlgebra
  let := (u ≫ p.app ⊤).hom.toAlgebra
  have : IsScalarTower B R C := .of_algebraMap_eq' rfl
  obtain ⟨e,he⟩ := closureCongr (B := B) (R := R) (C := C)
    (ConcreteCategory.bijective_of_isIso u).2
  let U : (Spec (.of B)).affineOpens := ⟨⊤,isAffineOpen_top _⟩
  have hi : IsIso (p.normalizationOpenCover.f U) := by
    apply isIso_of_isOpenImmersion_of_opensRange_eq_top
    rw [← p.fromNormalization_preimage]
    simp [U]
  let a := Scheme.Spec.mapIso e.toCommRingCatIso.op
  let b := asIso (p.normalizationOpenCover.f U)
  refine ⟨(Over.isoMk (a.symm ≪≫ b) ?_).symm⟩
  change (Spec.map e.toCommRingCatIso.inv ≫ p.normalizationOpenCover.f U) ≫
    p.fromNormalization = sp _
  rw [Category.assoc, p.ι_fromNormalization]
  dsimp only [U]
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv,← Spec.map_comp,← Spec.map_comp]
  congr 1
  ext x
  change (e.symm (algebraMap R (integralClosure R C) (algebraMap B R x))).val =
    (algebraMap B (integralClosure B C) x).val
  rw [← he,e.symm_apply_apply]

variable [IsDomain D] [Algebra D B]

omit [IsDomain D] in
lemma chartLocalization {V : Scheme.{u}} (v : V ⟶ Spec (.of B))
    (r : V ⟶ Spec (.of (FractionRing D)))
    (h : IsPullback v r (sp (algebraMap D B)) (sp (algebraMap D (FractionRing D)))) :
    letI := ((Scheme.ΓSpecIso (.of B)).inv ≫ v.app ⊤).hom.toAlgebra
    IsLocalization (Algebra.algebraMapSubmonoid B D⁰) Γ(V,v ⁻¹ᵁ ⊤) := by
  let k : (⊤ : (Spec (.of (FractionRing D))).Opens) ≤
      sp (algebraMap D (FractionRing D)) ⁻¹ᵁ ⊤ := by simp
  let l : (⊤ : (Spec (.of B)).Opens) ≤ sp (algebraMap D B) ⁻¹ᵁ ⊤ := by simp
  have eq : v ⁻¹ᵁ ⊤ = v ⁻¹ᵁ ⊤ ⊓ r ⁻¹ᵁ ⊤ := by simp
  have H := (isIso_pushoutSection_iff h k l eq).mp
    (isIso_pushoutSection_of_isAffineOpen _ _ _ _ (isAffineOpen_top _) (isAffineOpen_top _)
      (isAffineOpen_top _))
  rw [Scheme.Hom.appLE_eq_app] at H
  let a := (Scheme.ΓSpecIso (.of B)).inv ≫ v.app ⊤
  let c := (Scheme.ΓSpecIso (.of (FractionRing D))).inv ≫ r.appLE ⊤ (v ⁻¹ᵁ ⊤) (by simp)
  have sq : IsPushout (CommRingCat.ofHom (algebraMap D B))
      (CommRingCat.ofHom (algebraMap D (FractionRing D))) a c :=
    H.of_iso (Scheme.ΓSpecIso (.of D)) (Scheme.ΓSpecIso (.of B))
      (Scheme.ΓSpecIso (.of (FractionRing D))) (.refl _) (Scheme.ΓSpecIso_naturality _)
      (Scheme.ΓSpecIso_naturality _) (by simp [a]) (by simp [c])
  let := a.hom.toAlgebra
  let := c.hom.toAlgebra
  let := (CommRingCat.ofHom (algebraMap D B) ≫ a).hom.toAlgebra
  have : IsScalarTower D B Γ(V,v ⁻¹ᵁ ⊤) := .of_algebraMap_eq' rfl
  have : IsScalarTower D (FractionRing D) Γ(V,v ⁻¹ᵁ ⊤) :=
    .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom sq.w)
  exact (Algebra.isLocalization_iff_isPushout D⁰ (FractionRing D)).mpr
    (CommRingCat.isPushout_iff_isPushout.mp sq)

lemma affineChart [IsDomain B] [IsIntegrallyClosed B] [Module.Flat D B]
    {V P : Scheme.{u}} (v : V ⟶ Spec (.of B)) [IsAffineHom v]
    (r : V ⟶ Spec (.of (FractionRing D)))
    (h : IsPullback v r (sp (algebraMap D B)) (sp (algebraMap D (FractionRing D))))
    (q : P ⟶ V) [Etale q] [IsFinite q] :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra B C),
      Chart B C ∧ Nonempty (Over.mk (q ≫ v).fromNormalization ≅
        Over.mk (sp (algebraMap B (integralClosure B C)))) := by
  let R := Γ(V,v ⁻¹ᵁ ⊤)
  let C := Γ(P,(q ≫ v) ⁻¹ᵁ ⊤)
  let u := (Scheme.ΓSpecIso (.of B)).inv
  let := (u ≫ v.app ⊤).hom.toAlgebra
  let : Algebra R C := (q.app (v ⁻¹ᵁ ⊤)).hom.toAlgebra
  let := (u ≫ (q ≫ v).app ⊤).hom.toAlgebra
  have : IsScalarTower B R C := .of_algebraMap_eq' rfl
  have := chartLocalization v r h
  have hv := (isAffineOpen_top _).preimage v
  have he := q.etale_appLE hv (hv.preimage q) le_rfl
  rw [Scheme.Hom.appLE_eq_app] at he
  have : Algebra.Etale R C := he
  refine ⟨C,_,_,chartOfEtaleLocalization B R C (Algebra.algebraMapSubmonoid B D⁰) ?_,
    affineModel (q ≫ v)⟩
  rintro _ ⟨x,hx,rfl⟩
  exact mem_nonZeroDivisors_iff_ne_zero.mpr
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective D B)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp hx))
end Chart

lemma compareAlong {S X T Z : Scheme.{u}} (p : T ⟶ S) (b : X ⟶ S) (q : Z ⟶ X)
    (a : Z ⟶ T) (h : IsPullback a q p b)
    [QuasiCompact p] [QuasiSeparated p] [QuasiCompact q] [QuasiSeparated q]
    [IsIso (p.normalizationPullback b)] :
    Nonempty ((baseChange b).obj (model p) ≅ model q) := by
  obtain ⟨d⟩ := modelIso q _ h.isoPullback h.isoPullback_hom_snd
  let e : model (pullback.snd p b) ≅ (baseChange b).obj (model p) :=
    Over.isoMk (asIso (p.normalizationPullback b)) (Scheme.Hom.normalizationPullback_snd ..)
  exact ⟨e.symm ≪≫ d.symm⟩

lemma normalCharts {D : Type u} [CommRing D] [IsDomain D] [IsNoetherianRing D]
    [IsIntegrallyClosed D] (X : SchemeOverRing D) [Smooth X.hom] [GeometricallyConnected X.hom]
    [QuasiCompact X.hom] [IsSeparated X.hom]
    (Y : (pullback X.hom (sp (algebraMap D (FractionRing D)))).Etale) [IsFinite Y.hom]
    [QuasiCompact (Y.hom ≫ pullback.fst X.hom (sp (algebraMap D (FractionRing D))))]
    [QuasiSeparated (Y.hom ≫ pullback.fst X.hom (sp (algebraMap D (FractionRing D))))] :
    NormalCharts X (model (Y.hom ≫ pullback.fst X.hom (sp (algebraMap D (FractionRing D))))) := by
  intro B _ _ _ b _ hb
  obtain ⟨hi,hn⟩ := total D X.left X.hom
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  obtain ⟨hd,hc,hn'⟩ := baseRing hn b
  have hf : Flat (sp (algebraMap D B)) := by rw [← hb]; infer_instance
  have : Module.Flat D B := RingHom.flat_algebraMap_iff.mp (Flat.SpecMap_iff.mp hf)
  let i := sp (algebraMap D (FractionRing D))
  let j := pullback.fst X.hom i
  let v := pullback.snd j b
  let a := pullback.fst j b
  let r := a ≫ pullback.snd X.hom i
  have : IsAffineHom j := MorphismProperty.pullback_fst _ _ (inferInstance : IsAffineHom i)
  have : IsAffineHom v := MorphismProperty.pullback_snd _ _ ‹IsAffineHom j›
  have h : IsPullback v r (sp (algebraMap D B)) i := by
    rw [← hb]
    exact ((IsPullback.of_hasPullback j b).paste_horiz (IsPullback.of_hasPullback X.hom i).flip).flip
  let q := pullback.snd Y.hom a
  have : IsFinite q := MorphismProperty.pullback_snd _ _ ‹IsFinite Y.hom›
  have : Etale q := MorphismProperty.pullback_snd _ _ (inferInstance : Etale Y.hom)
  obtain ⟨C,_,_,hc',⟨e⟩⟩ := affineChart v r h q
  obtain ⟨d⟩ := compareAlong (Y.hom ≫ j) b (q ≫ v) (pullback.fst Y.hom a)
    ((IsPullback.of_hasPullback Y.hom a).paste_vert (.of_hasPullback j b))
  exact ⟨hd,hc,hn',inferInstance,C,_,_,hc',⟨d ≪≫ e⟩⟩

/- Adapted from Mathlib/AlgebraicGeometry/Normalization.lean, smooth pullback
   comparison, Copyright (c) 2025 Andrew Yang, Apache 2.0.
   Here the affine preimages themselves are affine, and integral closure
   is compared by localization, with no finite presentation assumption. -/
open TensorProduct in
lemma localizationComparison {X S Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] [Flat g] [IsAffineHom g]
    (hl : ∀ U : S.Opens, IsAffineOpen U →
      letI := (g.app U).hom.toAlgebra
      ∃ M : Submonoid Γ(S,U), IsLocalization M Γ(Y,g ⁻¹ᵁ U)) :
    IsIso (f.normalizationPullback g) := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := .isomorphisms _) fun x ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ ((pullback.snd _ g ≫ g) x)) isOpen_univ
  let V := g ⁻¹ᵁ U
  have hV := hU.preimage g
  have hxV : pullback.snd f.fromNormalization g x ∈ V := hxU
  have hVU : V ≤ g ⁻¹ᵁ U := le_rfl
  have hV : IsAffineOpen V := hV
  let W := pullback.snd (Scheme.Hom.fromNormalization f) g ⁻¹ᵁ V
  refine ⟨W, hxV, (isIso_morphismRestrict_iff_isIso_app _ (U := W) (hV.preimage _)).mpr ?_⟩
  have := isIso_pushoutSection_of_isQuasiSeparated_of_flat_right
    (.of_hasPullback f.fromNormalization g) hVU le_rfl (UY := W)
    (by simp_rw [W, ← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage,
      ← Scheme.Hom.preimage_inf, inf_eq_right.mpr hVU]) hU hV
    (hU.preimage f.fromNormalization).isCompact (hU.preimage f.fromNormalization).isQuasiSeparated
  rw [← @isIso_comp_left_iff _ _ _ _ _ _ _ this,
    ← isIso_comp_left_iff (pushout.congrHom f.fromNormalization.app_eq_appLE rfl).hom]
  have hloc : letI := (g.appLE U V hVU).hom.toAlgebra
              ∃ M : Submonoid Γ(S,U), IsLocalization M Γ(Y,V) := by
    dsimp only [V]
    rw [Scheme.Hom.appLE_eq_app]
    exact hl U hU
  obtain ⟨M,hM⟩ := hloc
  clear_value V
  algebraize [(f.app U).hom, (g.appLE U V hVU).hom, ((pullback.snd f g).app V).hom]
  have := isIso_pushoutSection_of_isQuasiSeparated_of_flat_right
    (.of_hasPullback f g) hVU le_rfl (UY := pullback.snd f g ⁻¹ᵁ V)
    (by simp_rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage,
      ← Scheme.Hom.preimage_inf, inf_eq_right.mpr hVU]) hU hV (f.isCompact_preimage hU.isCompact)
    (f.isQuasiSeparated_preimage hU.isQuasiSeparated)
  let e₀ := (CommRingCat.isPushout_tensorProduct ..).flip.isoPushout ≪≫
    (pushout.congrHom f.app_eq_appLE rfl ≪≫ @asIso _ _ _ _ _ this :)
  let e : Γ(Y, V) ⊗[Γ(S, U)] Γ(X, f ⁻¹ᵁ U) ≃ₐ[Γ(Y, V)] Γ(pullback f g, pullback.snd f g ⁻¹ᵁ V) :=
    { toRingEquiv := e₀.commRingCatIsoToRingEquiv,
      commutes' r := by
        change (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom ≫ e₀.hom) r =
          (pullback.snd f g).app V r
        congr 2
        simp [e₀, pushout.inr_desc_assoc, Scheme.Hom.app_eq_appLE] }
  let ψ : Γ(Y, V) ⊗[Γ(S, U)] integralClosure Γ(S, U) Γ(X, f ⁻¹ᵁ U) →ₐ[Γ(Y, V)]
      integralClosure Γ(Y, V) Γ(pullback f g, pullback.snd f g ⁻¹ᵁ V) :=
    e.mapIntegralClosure.toAlgHom.comp (TensorProduct.toIntegralClosure _ _ _)
  have hψ : Function.Bijective ψ := e.mapIntegralClosure.bijective.comp
    (TensorProduct.toIntegralClosure_bijective_of_isLocalization M)
  let φ : pushout (f.fromNormalization.app U) (g.appLE U V hVU) ⟶
      Γ((pullback.snd f g).normalization, f.normalizationPullback g ⁻¹ᵁ W) :=
    pushout.map _ _ (CommRingCat.ofHom (algebraMap Γ(S, U) (integralClosure Γ(S, U) Γ(X, f ⁻¹ᵁ U))))
      (g.appLE U V hVU) (f.normalizationObjIso hU).hom (𝟙 _) (𝟙 _)
      (by simp [Scheme.Hom.fromNormalization_app _ hU]) (by simp) ≫
    (CommRingCat.isPushout_tensorProduct ..).flip.isoPushout.inv ≫
    (RingEquiv.ofBijective ψ.toRingHom hψ).toCommRingCatIso.hom ≫
    ((pullback.snd f g).normalizationObjIso hV).inv ≫
    (pullback.snd f g).normalization.presheaf.map (eqToHom
      (by simp only [W, ← Scheme.Hom.comp_preimage, Scheme.Hom.normalizationPullback_snd])).op
  convert show IsIso φ by dsimp only [φ]; infer_instance using 1
  ext1
  · dsimp [φ]
    simp only [Scheme.Hom.app_eq_appLE, colimit.ι_desc_assoc, span_left, PushoutCocone.mk_pt,
      PushoutCocone.mk_ι_app, Category.id_comp, Scheme.Hom.appLE_comp_appLE, eqToHom_op,
      Category.assoc, IsPushout.inl_isoPushout_inv_assoc]
    simp_rw [← Category.assoc, ← IsIso.comp_inv_eq]
    simp only [← Functor.map_inv, inv_eqToHom, Scheme.Hom.appLE_map, IsIso.Iso.inv_inv,
      Category.assoc]
    have : Mono (CommRingCat.ofHom (integralClosure Γ(Y, V)
        Γ(pullback f g, pullback.snd f g ⁻¹ᵁ V)).val.toRingHom) :=
      ConcreteCategory.mono_of_injective _ Subtype.val_injective
    rw [← cancel_mono (CommRingCat.ofHom (Subalgebra.val _).toRingHom)]
    simp only [Category.assoc, Scheme.Hom.normalizationObjIso_hom_val, Scheme.Hom.appLE_comp_appLE,
      Scheme.Hom.toNormalization_normalizationPullback_fst, ← CommRingCat.ofHom_comp]
    have H : pullback.snd f g ⁻¹ᵁ V ≤ pullback.fst f g ⁻¹ᵁ f ⁻¹ᵁ U := by
      rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage]
      exact Scheme.Hom.preimage_mono _ hVU
    trans (f.normalizationObjIso hU).hom ≫ CommRingCat.ofHom
        (integralClosure Γ(S, U) Γ(X, f ⁻¹ᵁ U)).val.toRingHom ≫ (pullback.fst f g).appLE _ _ H
    · rw [reassoc_of% Scheme.Hom.normalizationObjIso_hom_val, Scheme.Hom.appLE_comp_appLE]
    · congr 1
      ext x
      change (pullback.fst f g).appLE _ _ H x = _
      trans (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom ≫ e₀.hom) x
      · congr 2; simp [e₀, pushout.inl_desc_assoc]
      · simp [ψ, toIntegralClosure, e]; rfl
  · dsimp [φ]
    simp only [Scheme.Hom.app_eq_appLE, colimit.ι_desc_assoc, span_right, PushoutCocone.mk_pt,
      PushoutCocone.mk_ι_app, Category.id_comp, Scheme.Hom.appLE_comp_appLE,
      Scheme.Hom.normalizationPullback_snd, eqToHom_op, IsPushout.inr_isoPushout_inv_assoc]
    simp_rw [← Category.assoc, ← IsIso.comp_inv_eq]
    simp only [← Functor.map_inv, inv_eqToHom, Scheme.Hom.appLE_map, ← Scheme.Hom.app_eq_appLE,
      Scheme.Hom.fromNormalization_app _ hV, IsIso.Iso.inv_inv, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
    congrm CommRingCat.ofHom $ψ.comp_algebraMap.symm

open EtaPuncturedSections GeoVolumeTwo.Etale

lemma splitModel {X V : Scheme.{u}} {K M : Type u} [Field K] [Group M] [Finite M]
    (j : V ⟶ X) (Y : V.Etale) (r : M → (Y ⟶ Y)) (hr : SchemeTorsor Y r)
    [QuasiCompact (Y.hom ≫ j)] [QuasiSeparated (Y.hom ≫ j)] (hu : UniqueModel j Y.hom)
    (b : Spec (.of K) ⟶ X) (t : Spec (.of K) ⟶ Y.left) (ht : t ≫ Y.hom ≫ j = b) :
    Nonempty ((baseChange b).obj (model (Y.hom ≫ j)) ≅ sheets K M) := by
  obtain ⟨d⟩ := splitPoint EtaLocSys.subcanonical EtaTorsor.baseChange EtaTorsor.trivial
    Y r hr (t ≫ Y.hom) t rfl
  let e : Over.mk Y.hom ≅ (baseChange j).obj (model (Y.hom ≫ j)) :=
    Over.isoMk hu.1.flip.isoPullback hu.1.flip.isoPullback_hom_snd
  rw [← ht, ← Category.assoc]
  exact ⟨(baseChangeComp (t ≫ Y.hom) j).app _ ≪≫ (baseChange _).mapIso e.symm ≪≫ d⟩

lemma localStep (D : Type u) [CommRing D] [IsDomain D] [IsLocalRing D]
    [IsNoetherianRing D] [IsIntegrallyClosed D]
    (dim : IsDiscreteValuationRing D ∨ 2 ≤ ringKrullDim D)
    (X : SchemeOverRing D) [SmoothOfRelativeDimension 1 X.hom]
    [GeometricallyConnected X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (s : Spec (.of D) ⟶ X.left) (hs : s ≫ X.hom = 𝟙 _)
    (m : ℕ) (hm : IsUnit (m : D)) (ζ : D) (hζ : IsPrimitiveRoot ζ m) :
    let i := sp (algebraMap D (FractionRing D))
    let j := pullback.fst X.hom i
    ∀ (Y : (pullback X.hom i).Etale)
      (r : EtaDvrCover.Cyclic.{u} m → (Y ⟶ Y)), SchemeTorsor Y r →
      ∀ (t : Spec (.of (FractionRing D)) ⟶ Y.left),
      t ≫ Y.hom ≫ j = i ≫ s → t ≫ Y.hom ≫ pullback.snd X.hom i = 𝟙 _ →
      ∀ [QuasiCompact (Y.hom ≫ j)] [QuasiSeparated (Y.hom ≫ j)],
      Etale (structureMap (model (Y.hom ≫ j)) (X.hom ⁻¹ᵁ punctured D).ι) →
      ∀ x : X.left, X.hom x = closedPoint D → Good (model (Y.hom ≫ j)) x := by
  intro i j Y r hr t ht ht' qc qs he x hx
  rcases dim with h|h
  · obtain ⟨_,_,_,_,het,-⟩ := EtaDvrCover.extension D X.left X.hom s hs m hm ζ hζ Y r hr t ht ht'
    exact MorphismProperty.pullback_snd _ _ het
  have : NeZero m := ⟨fun e => hm.ne_zero (by simp [e])⟩
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have : IsFinite Y.hom := hr.1
  obtain ⟨_,_,hmodel,hu,-⟩ := cover D X.left X.hom _ Y r hr
  have : IsFinite (model (Y.hom ≫ j)).hom := hmodel.1
  have hf : IsIrreducible (X.hom ⁻¹' {closedPoint D}) := by
    let c : Spec (.of D) := closedPoint D
    have : IsIntegral (X.hom.fiber c) :=
      (total ((Spec (.of D)).residueField c) _
        (pullback.snd X.hom ((Spec (.of D)).fromSpecResidueField c))).1
    rw [← X.hom.range_fiberι, ← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ (X.hom.fiber c)).image (X.hom.fiberι c) (X.hom.fiberι c).continuous.continuousOn
  exact higher D h X s hs hf _ (normalCharts X Y) he _
    (splitModel j Y r hr hu _ t ht) x hx

lemma localizedStep (A D : Type u) [CommRing A] [IsDomain A] [CommRing D] [IsDomain D]
    [IsLocalRing D] [IsNoetherianRing D] [IsIntegrallyClosed D] [Algebra A D]
    (M : Submonoid A) [IsLocalization M D] (hM : M ≤ A⁰)
    (dim : IsDiscreteValuationRing D ∨ 2 ≤ ringKrullDim D)
    {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) [SmoothOfRelativeDimension 1 f]
    [GeometricallyConnected f] [QuasiCompact f] [IsSeparated f]
    (σ : Spec (.of A) ⟶ X) (hσ : σ ≫ f = 𝟙 _)
    (m : ℕ) (hm : IsUnit (m : A)) (ζ : A) (hζ : IsPrimitiveRoot ζ m) :
    let i := sp (algebraMap A (FractionRing A))
    let j := pullback.fst f i
    let g := sp (algebraMap A D)
    let b := pullback.fst f g
    let d := pullback.snd f g
    ∀ (Y : (pullback f i).Etale)
      (r : EtaDvrCover.Cyclic.{u} m → (Y ⟶ Y)), SchemeTorsor Y r →
      ∀ (t : Spec (.of (FractionRing A)) ⟶ Y.left),
      t ≫ Y.hom ≫ j = i ≫ σ → t ≫ Y.hom ≫ pullback.snd f i = 𝟙 _ →
      ∀ [QuasiCompact (Y.hom ≫ j)] [QuasiSeparated (Y.hom ≫ j)],
      let N := (baseChange b).obj (model (Y.hom ≫ j))
      Etale (structureMap N (d ⁻¹ᵁ punctured D).ι) →
      ∀ x : ↥(pullback f g : Scheme.{u}), d x = closedPoint D → Good N x := by
  intro i j g b d Y r hr t ht ht' qc qs N he x hx
  let l := sp (algebraMap D (FractionRing D))
  let k := pullback.fst d l
  have : IsPreimmersion g := IsPreimmersion.of_isLocalization M
  have : Flat g := Flat.SpecMap_iff.mpr
    (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat (S := D) M))
  have : Flat b := by unfold b; infer_instance
  have : IsAffineHom b := MorphismProperty.pullback_fst _ _ (inferInstance : IsAffineHom g)
  obtain ⟨e,w⟩ := fractionIso A D M hM
  obtain ⟨a,ha,ha'⟩ := fractionSquare f g i l e w
  let Z := (change a.hom).obj Y
  let s := pullback.lift (g ≫ σ) (𝟙 _) (by simp [hσ] : (g ≫ σ) ≫ f = 𝟙 _ ≫ g)
  obtain ⟨u,hu,hu'⟩ := changePoint f g i l σ hσ e w a ha ha' Y t ht ht'
  have hz := EtaTorsor.pullScheme a.hom (EtaImages.pushCover a.hom) Y r hr
  have : IsFinite Z.hom := hz.1
  have : IsAffineHom k := MorphismProperty.pullback_fst _ _ (inferInstance : IsAffineHom l)
  have : QuasiCompact (Z.hom ≫ k) := by infer_instance
  have : QuasiSeparated (Z.hom ≫ k) := by infer_instance
  have hcomp := localizationComparison (Y.hom ≫ j) b (localizedSections (D := D) M f)
  obtain ⟨c⟩ := changeModel j k b a ha Y hcomp
  have hunit : IsUnit (m : D) := by simpa using hm.map (algebraMap A D)
  have hroot := hζ.map_of_injective (IsLocalization.injective D hM)
  have : SmoothOfRelativeDimension 1 (Over.mk d).hom := by change SmoothOfRelativeDimension 1 d; unfold d; infer_instance
  have : GeometricallyConnected (Over.mk d).hom := by change GeometricallyConnected d; unfold d; infer_instance
  have : QuasiCompact (Over.mk d).hom := by change QuasiCompact d; unfold d; infer_instance
  have : IsSeparated (Over.mk d).hom := by change IsSeparated d; unfold d; infer_instance
  have hloc := localStep D dim (Over.mk d) s (pullback.lift_snd ..) m hunit _ hroot
    Z _ hz u hu hu' (transport ((baseChange (d ⁻¹ᵁ punctured D).ι).mapIso c.symm) he) x hx
  exact transport ((baseChange ((pullback f g).fromSpecStalk x)).mapIso c) hloc

theorem extension : Specs.GeoVolumeTwo.EtaNoetherianCyclic.extension.{u} := by
  intro A _ _ _ _ X f _ _ _ _ σ hσ m hm ζ hζ i j Y r hr t ht ht'
  have : NeZero m := ⟨fun e => hm.ne_zero (by simp [e])⟩
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  obtain ⟨qc,qs,hmodel,hu,ha⟩ := cover A X f _ Y r hr
  apply actionExtension j Y r hu ha
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let N := model (Y.hom ≫ j)
  have : IsFinite N.hom := hmodel.1
  have : LocallyOfFinitePresentation N.hom := by infer_instance
  apply heightInduction f N
  · intro x hx
    have : Flat i := Flat.SpecMap_iff.mpr
      (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat (S := FractionRing A) A⁰))
    have : Flat j := by unfold j; infer_instance
    exact genericGood j Y.hom hu x (EtaDvrCover.generic_range A f x hx)
  intro q hq
  let D := (Spec.structureSheaf A).presheaf.stalk q
  have : IsLocalRing D := inferInstanceAs (IsLocalRing ((Spec (.of A)).presheaf.stalk q))
  let P : Ideal A := q.asIdeal
  have : P.IsPrime := q.isPrime
  have : IsLocalization.AtPrime D P := StructureSheaf.IsLocalization.to_stalk A q
  have hP : P.primeCompl ≤ A⁰ := P.primeCompl_le_nonZeroDivisors
  have : IsDomain D := IsLocalization.isDomain_of_le_nonZeroDivisors D hP
  have : IsNoetherianRing D := IsLocalization.isNoetherianRing P.primeCompl D inferInstance
  have : IsIntegrallyClosed D := isIntegrallyClosed_of_isLocalization D _ hP
  have hd := dvrOrHigher A P hq D
  have h := localizedStep A D P.primeCompl hP hd f σ hσ m hm ζ hζ Y r hr t ht ht'
  let Goal (g : Spec (.of D) ⟶ Spec (.of A)) : Prop :=
    let d := pullback.snd f g
    let T := (baseChange (pullback.fst f g)).obj N
    Etale (structureMap T (d ⁻¹ᵁ punctured D).ι) →
      ∀ x : ↥(pullback f g : Scheme.{u}), d x = closedPoint D → Good T x
  change Goal ((Spec (.of A)).fromSpecStalk q)
  rw [Spec.fromSpecStalk_eq']
  exact h

end GeoVolumeTwo.EtaNoetherianCyclic
