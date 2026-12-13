import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NilpotentCartierThickeningLayers
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.VanishingIdealAffineNeighborhoods
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RationalSections
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.SurfaceModels
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ModelVanishing
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ExceptionalSet
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Ample
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Blowup
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupCanonicalAssembly
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalizationOnNormalLocus
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace
open Specs.SchemeFoundations.BlowupOfIdeal
open Specs.SchemeFoundations.IntegralSchemeNormalization
open Specs.SchemeFoundations.SmoothCenterBlowupCharts (idealModule)
open SchemeFoundations.NormalizationAffineComparison
universe u
noncomputable section
namespace GeoVolumeTwo.RationalSections
open private blowupIntegral_of_generic from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupCanonicalAssembly
open private exists_basicOpen_isIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalizationOnNormalLocus
open private proper cover from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ModelVanishing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {X Y : Scheme.{u}}

lemma reducedBlowup [IsIntegral X] (I : X.IdealSheafData) : IsReduced (blowup X I).left := by
  obtain ⟨M,G,e,_,hj,hcov⟩ := Blowup.charts.2.2.1 X I
  apply +allowSynthFailures isReduced_of_isReduced_stalk
  intro x
  obtain ⟨U,a,y,rfl⟩ := hcov x
  have hu : _root_.IsReduced (chartAlgebra (I.ideal U) a.val) :=
    isReduced_of_injective (chartAlgebra (I.ideal U) a.val).val Subtype.val_injective
  let j := chartImmersion M U a (e U a) ≫ G.ι.app U
  have : IsOpenImmersion j := (hj U a).1
  exact isReduced_of_injective _ (asIso (j.stalkMap y)).commRingCatIsoToRingEquiv.injective

lemma birationalRestrict [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X)
    (U : X.Opens) (hu : genericPoint X ∈ U) [IsIso (f ∣_ U)] :
    Scheme.BirationalOver f (𝟙 X) := by
  let V := f ⁻¹ᵁ U
  let y := (asIso (f ∣_ U)).inv ⟨_,hu⟩
  refine ⟨⟨V, V.2.dense ⟨y.val,y.property⟩, U, U.2.dense ⟨_,hu⟩, asIso (f ∣_ U)⟩, ?_⟩
  change (f ∣_ U) ≫ U.ι ≫ 𝟙 X = V.ι ≫ f
  rw [Category.comp_id]
  exact morphismRestrict_ι f U

lemma normalizationBirational (X : Scheme.{u}) [IsIntegral X] [IsFinite (fromNormalization X)] :
    Scheme.BirationalOver (fromNormalization X) (𝟙 X) := by
  have := integral_normalization X
  obtain ⟨_, ⟨U : X.Opens, hU, rfl⟩, hx, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint X)) isOpen_univ
  obtain ⟨s,hs,hi⟩ := exists_basicOpen_isIso hU hx
    (SchemeFoundations.NormalizationOnNormalLocus.genericPoint_mem_normalLocus X)
  exact birationalRestrict _ _ hs

lemma projectiveBlowup [IsAffine X] [IsLocallyNoetherian X] (I : X.IdealSheafData) :
    ClassicallyProjective (blowup X I).hom := by
  let J := I.ideal ⟨⊤, isAffineOpen_top X⟩
  have := IsLocallyNoetherian.component_noetherian (⟨⊤, isAffineOpen_top X⟩ : X.affineOpens)
  obtain ⟨n,s,hs⟩ := (Submodule.fg_iff_exists_fin_generating_family).mp
    (IsNoetherian.noetherian J)
  refine ⟨n, Blowup.projective.2 X I n (Fin.cons 0 s) ?_⟩
  rw [Fin.range_cons, Ideal.span_insert_zero]
  exact hs

variable (A : CommRingCat.{u}) [IsLocalRing A] [IsDomain A]

omit [IsDomain A] in
lemma centerSupport : ((center A).support : Set (Spec A)) = {closedPoint A} := by
  rw [center, Scheme.IdealSheafData.coe_support_ofIdealTop, Spec_zeroLocus,
    ← Ideal.coe_comap, Ideal.comap_map_of_bijective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).inv)]
  ext x
  change maximalIdeal A ≤ x.asIdeal ↔ x = closedPoint A
  exact ⟨fun h => PrimeSpectrum.ext (le_antisymm (le_maximalIdeal x.isPrime.ne_top) h),
    fun h => h.symm ▸ le_rfl⟩

lemma genericOutside (hd : ringDimension A = 2) : genericPoint (Spec A) ∉ (center A).support := by
  change genericPoint (Spec A) ∉ ((center A).support : Set (Spec A))
  rw [centerSupport, genericPoint_eq_bot_of_affine]
  intro he
  have h : maximalIdeal A = ⊥ := congrArg PrimeSpectrum.asIdeal
    (show closedPoint A = (⊥ : PrimeSpectrum A) from Eq.symm he)
  have hz := ringKrullDim_eq_zero_of_isField (isField_iff_maximalIdeal_eq.mpr h)
  change ringKrullDim A = 2 at hd
  rw [hz] at hd
  norm_num at hd

variable [IsNoetherianRing A]

lemma geometry (hd : ringDimension A = 2) (hs : SurfacePresentation (Spec A)) :
    let B := blowup (Spec A) (center A)
    ∃ _ : IsIntegral B.left,
      let p := fromNormalization B.left ≫ B.hom
      IsFinite (fromNormalization B.left) ∧ IsNormalModification p ∧ ClassicallyProjective p := by
  let B := blowup (Spec A) (center A)
  have := reducedBlowup (center A)
  have ho := genericOutside A hd
  have hB : IsIntegral B.left := (blowupIntegral_of_generic (I := center A) ho).1
  have hp := projectiveBlowup (center A)
  have hπ : IsProper B.hom := proper hp
  have hi := Blowup.universal.2.1 _ (center A)
  have hb := birationalRestrict B.hom (center A).support.compl ho
  have hm : IsModification B.hom := ⟨inferInstance,hB,hπ,hb⟩
  have hf := (SurfaceModels.models _ hs B.left B.hom hm).2
  have hn := integral_normalization B.left
  have hc := Ample.finite.2.2 B.hom (fromNormalization B.left) hp
  refine ⟨hB,hf,⟨⟨inferInstance,hn,proper hc,?_⟩,normal_normalization B.left⟩,hc⟩
  apply Scheme.BirationalOver.trans _ hb
  obtain ⟨q,hq⟩ := normalizationBirational B.left
  refine ⟨q,?_⟩
  unfold Scheme.PartialIso.IsOver at hq ⊢
  rw [Category.comp_id] at hq
  rw [← Category.assoc, hq, Category.assoc]

open private genericIso from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ExceptionalSet
omit [IsDomain A] [IsNoetherianRing A] in
lemma aboveClosed [IsIntegral Y] (p : Y ⟶ Spec A) [IsProper p] :
    ∃ y, p y = closedPoint A := by
  have h := (specializes_closedPoint (p (genericPoint Y))).mem_closed
    (p.isClosedMap Set.univ isClosed_univ) (show p (genericPoint Y) ∈ p '' Set.univ from
      ⟨_,Set.mem_univ _,rfl⟩)
  obtain ⟨y,_,hy⟩ := h
  exact ⟨y,hy⟩

open private lt_of_specializes_ne from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FactorizationOfProperBirationalSurfaceMaps
lemma fiberBound (hd : ringDimension A = 2) (hs : SurfacePresentation (Spec A))
    (p : Y ⟶ Spec A) (hm : IsModification p) :
    schemeDimension (p.fiber (closedPoint A)) ≤ 1 := by
  have := hm.2.1
  have := hm.2.2.1
  have hy := (SurfaceModels.models _ hs Y p hm).1
  let T := p.fiber (closedPoint A)
  let i := p.fiberι (closedPoint A)
  have hn : Nonempty T := by
    obtain ⟨y,hy⟩ := aboveClosed A p
    have : y ∈ Set.range i := by rw [show i = p.fiberι (closedPoint A) from rfl, p.range_fiberι]; exact hy
    exact ⟨this.choose⟩
  have hi : StrictMono i := by
    intro a b h
    exact lt_of_specializes_ne ((Scheme.le_iff_specializes.mp h.le).map i.continuous)
      (i.isEmbedding.injective.ne h.ne)
  have hl : ∀ t : T, i t < genericPoint Y := by
    intro t
    refine lt_of_specializes_ne (genericPoint_specializes _) ?_
    intro e
    have h : genericPoint Y ∈ Set.range i := ⟨t,e⟩
    rw [show i = p.fiberι (closedPoint A) from rfl, p.range_fiberι] at h
    change p (genericPoint Y) = closedPoint A at h
    rw [(SurfaceModels.generic p hm.2.2.2).1] at h
    apply genericOutside A hd
    change genericPoint (Spec A) ∈ ((center A).support : Set (Spec A))
    rw [centerSupport]
    exact h
  have h := Order.krullDim_le_of_strictMono (WithTop.recTopCoe (genericPoint Y) i)
    (WithTop.strictMono_iff.mpr ⟨hi,hl⟩)
  rw [Order.krullDim_WithTop, Order.krullDim_eq_of_orderIso
    (irreducibleSetEquivPoints (α := Y)).symm] at h
  have hh : Order.krullDim T + 1 ≤ 2 := h.trans hy
  change topologicalKrullDim T ≤ 1
  rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := T))]
  by_contra! he
  have h2 : (2 : WithBot ℕ∞) ≤ Order.krullDim T := by
    obtain ⟨d,hd⟩ := WithBot.ne_bot_iff_exists.mp (Order.krullDim_ne_bot_iff.mpr hn)
    rw [← hd] at he ⊢
    exact WithBot.coe_le_coe.mpr (Order.add_one_le_of_lt (WithBot.coe_lt_coe.mp he : (1 : ℕ∞) < d))
  exact (by norm_num : ¬ (2 : WithBot ℕ∞) + 1 ≤ 2) ((add_le_add_left h2 1).trans hh)


open Specs.SchemeFoundations.ClosedSubschemes (idealSections)
open Specs.SchemeFoundations.ExceptionalPointConormal (idealPresheaf IdealSheafCondition)
open private kernelSheaf kernelPower_one_eq idealModuleIsoKernelSheaf from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupCharts
open private powerSubmodule from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowupOfIdeal
open private generates_iff from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SerreVanishingFiniteness
open SchemeFoundations.LineBundleSpecs (GloballyGenerated)
open CategoryTheory.Limits

section Ideals
variable [IsLocallyNoetherian X]
lemma cohIdeal (I : X.IdealSheafData) :
    Specs.SchemeFoundations.PrincipalizingRegularSurfaceIdeals.IsCoherentIdeal I :=
  (SchemeFoundations.PrincipalizingRegularSurfaceIdeals.coherentIdeal_iff_finite_affine_generators
    X I).mpr fun U => by
      have := IsLocallyNoetherian.component_noetherian U
      obtain ⟨w,hw⟩ := IsNoetherian.noetherian (I.ideal U)
      exact ⟨w,hw.symm⟩

abbrev modI (I : X.IdealSheafData) : X.Modules :=
  Specs.SchemeFoundations.ExceptionalPointConormal.idealModule I (cohIdeal I).choose

lemma isoI (I : X.IdealSheafData) : Nonempty (idealModule I ≅ modI I) := by
  refine ⟨idealModuleIsoKernelSheaf I ≪≫ eqToIso ?_⟩
  have h : powerSubmodule I 1 = idealPresheaf I := by
    apply PresheafOfModules.Submodule.ext
    intro U
    change idealSections (I ^ 1) U.unop = idealSections I U.unop
    rw [pow_one]
  unfold kernelSheaf modI Specs.SchemeFoundations.ExceptionalPointConormal.idealModule
  congr 1
  rw [kernelPower_one_eq,h]

end Ideals

abbrev res (U : X.Opens) := (X.presheaf.map U.leTop.op).hom

lemma resTop (x : Γ(X,⊤)) : res (⊤ : X.Opens) x = x := by
  unfold res
  rw [show (Opens.leTop (⊤ : X.Opens)).op = 𝟙 _ from rfl,X.presheaf.map_id]
  rfl

def Extended (I : X.IdealSheafData) (J : Ideal Γ(X,⊤)) : Prop :=
  ∀ U : X.affineOpens, I.ideal U = J.map (res U.val)

omit [IsDomain A] [IsNoetherianRing A] in
lemma extendedCenter (p : Y ⟶ Spec A) :
    Extended (imageIdeal (center A) p) ((maximalIdeal A).map ((Scheme.ΓSpecIso A).inv ≫ p.appTop).hom) := by
  intro U
  rw [Blowup.charts.2.2.2.1 _ _ ⟨⊤,isAffineOpen_top _⟩ U (show U.val ≤ ⊤ from le_top)]
  have he : (center A).ideal ⟨⊤,isAffineOpen_top _⟩ =
      (maximalIdeal A).map (Scheme.ΓSpecIso A).inv.hom :=
    Scheme.IdealSheafData.equivOfIsAffine.apply_symm_apply _
  rw [he,Ideal.map_map,Ideal.map_map]
  rfl

lemma extendedPow {I : X.IdealSheafData} {J : Ideal Γ(X,⊤)} (h : Extended I J) (n : ℕ) :
    Extended (I ^ n) (J ^ n) := by
  intro U
  change I.ideal U ^ n = _
  rw [h,Ideal.map_pow]

lemma included {I : X.IdealSheafData} {J : Ideal Γ(X,⊤)} (h : Extended I J) :
    J ≤ idealSections I ⊤ := by
  intro x hx
  simp only [idealSections, Ideal.mem_iInf, Ideal.mem_comap]
  intro V hv
  rw [h]
  exact Ideal.mem_map_of_mem _ hx

lemma firstPower [IsIntegral Y] (p : Y ⟶ Spec A) [IsProper p] [IsIso p.appTop] :
    idealSections (imageIdeal (center A) p) ⊤ =
      (maximalIdeal A).map ((Scheme.ΓSpecIso A).inv ≫ p.appTop).hom := by
  have hm := Ideal.IsMaximal.map_bijective _
    (ConcreteCategory.bijective_of_isIso ((Scheme.ΓSpecIso A).inv ≫ p.appTop))
    (inferInstance : (maximalIdeal A).IsMaximal)
  apply Eq.symm
  apply hm.eq_of_le _ (included (extendedCenter A p))
  intro ht
  obtain ⟨y,hy⟩ := aboveClosed A p
  have hy' : y ∈ (imageIdeal (center A) p).support := by
    unfold imageIdeal
    rw [Scheme.IdealSheafData.support_comap]
    change p y ∈ ((center A).support : Set (Spec A))
    rw [centerSupport]
    exact hy
  obtain ⟨V,hV,hyV,_⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens (show y ∈ (⊤ : Y.Opens) from trivial)
  let W : Y.affineOpens := ⟨V,hV⟩
  have h1 : (1 : Γ(Y,⊤)) ∈ idealSections (imageIdeal (center A) p) ⊤ := ht.symm ▸ Submodule.mem_top
  simp only [idealSections,Ideal.mem_iInf,Ideal.mem_comap,map_one] at h1
  have hz := (Scheme.IdealSheafData.mem_support_iff_of_mem (U := W) hyV).mp hy'
  rw [(Ideal.eq_top_iff_one _).mpr (h1 W le_top)] at hz
  simp [hyV,W] at hz

section Generation

/-- Test equality on a basis of neighbourhoods. -/
lemma localExt {M N : X.Modules} (f g : M ⟶ N)
    (h : ∀ (U : X.Opens) (x : X), x ∈ U →
      ∃ V : X.affineOpens, V.val ≤ U ∧ x ∈ V.val ∧ ∀ z, f.app V.val z = g.app V.val z) :
    f = g := by
  apply Scheme.Modules.hom_ext
  intro U
  ext s
  apply N.isSheaf.section_ext
  intro x hx
  obtain ⟨V,hV,hxV,e⟩ := h U x hx
  let a := (homOfLE hV).op
  exact ⟨V.val,hV,hxV,(PresheafOfModules.naturality_apply f.val a s).symm.trans
    ((e _).trans (PresheafOfModules.naturality_apply g.val a s))⟩

lemma restrictEq {M N : X.Modules} {f g : M ⟶ N} {s : Γ(M,⊤)}
    (h : f.app ⊤ s = g.app ⊤ s) (U : X.Opens) :
    f.app U (M.val.map U.leTop.op s) = g.app U (M.val.map U.leTop.op s) := by
  exact (PresheafOfModules.naturality_apply f.val U.leTop.op s).trans
    ((congrArg _ h).trans (PresheafOfModules.naturality_apply g.val U.leTop.op s).symm)

variable [IsLocallyNoetherian X]

abbrev incl (I : X.IdealSheafData) (U : X.Opens) :
    Γ(modI I,U) →ₗ[Γ(X,U)] Γ(X,U) := (idealSections I U).subtype

lemma generated {I : X.IdealSheafData} {J : Ideal Γ(X,⊤)} (h : Extended I J) :
    GloballyGenerated (modI I) := by
  apply (generates_iff _).mpr
  intro N f g e
  apply localExt
  intro U x hx
  obtain ⟨V,hV,hxV,hVU⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
  let W : X.affineOpens := ⟨V,hV⟩
  refine ⟨W,hVU,hxV,?_⟩
  let K := LinearMap.ker ((f.val.app (Opposite.op V)).hom - (g.val.app (Opposite.op V)).hom)
  have hk : J.map (res V) ≤ K.map (incl I V) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    let s : Γ(modI I,⊤) := ⟨a,included h ha⟩
    exact ⟨(modI I).val.map V.leTop.op s,sub_eq_zero.mpr (restrictEq (e s) V),rfl⟩
  intro z
  have hz : incl I V z ∈ J.map (res V) := by
    rw [← show I.ideal W = J.map (res V) from h W,
      ← SchemeFoundations.ClosedSubschemes.ideal_sections_on_affine I W]
    exact z.property
  obtain ⟨w,hw,he⟩ := hk hz
  have : w = z := Subtype.ext he
  subst w
  exact sub_eq_zero.mp hw

omit [IsDomain A] in
lemma vanish [IsAlgClosed (ResidueField A)] (p : X ⟶ Spec A)
    (hp : ClassicallyProjective p) (hd : schemeDimension (p.fiber (closedPoint A)) ≤ 1)
    (ho : Subsingleton ((cohomology (X := X) ⊤ 1).obj (SchemeFoundations.LineBundleSpecs.unit X)))
    {I : X.IdealSheafData} {J : Ideal Γ(X,⊤)} (h : Extended I J) :
    Subsingleton ((cohomology (X := X) ⊤ 1).obj (idealModule I)) := by
  obtain ⟨e⟩ := isoI I
  exact ModuleCat.isZero_iff_subsingleton.mp
    ((ModuleCat.isZero_iff_subsingleton.mpr (ModelVanishing.first p hp hd ho (modI I)
      (cohIdeal I).choose_spec (generated h))).of_iso ((cohomology ⊤ 1).mapIso e))

end Generation

section Algebra
variable {R : Type*} [CommRing R] {m : ℕ}

def rel (a : Fin m → R) (i j k : Fin m) : R :=
  (if k = j then a i else 0) - (if k = i then a j else 0)

lemma dotRel (a : Fin m → R) (i j : Fin m) :
    ∑ k, a k * rel a i j k = 0 := by
  simp [rel,mul_sub,mul_ite,Finset.sum_sub_distrib,mul_comm]

lemma koszul [IsDomain R] (a : Fin m → R) (d : R) (L : Ideal R)
    (ha : Ideal.span (Set.range a) = Ideal.span {d})
    (b : Fin m → R) (hb : ∀ i, b i ∈ Ideal.span {d} * L)
    (he : ∑ i, a i * b i = 0) (T : Submodule R (Fin m → R))
    (ht : ∀ i j, ∀ c ∈ L, c • rel a i j ∈ T) : b ∈ T := by
  choose c hc hbc using fun i => Ideal.mem_span_singleton_mul.mp (hb i)
  by_cases hd : d = 0
  · have : b = 0 := funext fun i => by rw [← hbc,hd,zero_mul]; rfl
    rw [this]
    exact T.zero_mem
  have hz : ∑ i, a i * c i = 0 := by
    apply mul_left_cancel₀ hd
    rw [mul_zero,Finset.mul_sum]
    simpa only [mul_left_comm d, hbc] using (show ∑ i, a i * (d * c i) = 0 by
      simpa only [hbc] using he)
  have hmem : d ∈ Submodule.span R (Set.range a) := by
    rw [Ideal.submodule_span_eq,ha]
    exact Ideal.subset_span rfl
  obtain ⟨r,hr⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hmem
  have heq : (∑ i, r i • ∑ j, c j • rel a i j) = b := by
    funext k
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,rel,mul_sub,mul_ite,
      mul_zero,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    simp only [smul_eq_mul] at hr
    have hzero (i : Fin m) : (∑ j, if k = i then c j * a j else 0) = 0 := by
      split_ifs with h
      · simpa only [mul_comm] using hz
      · simp
    simp only [hzero,mul_zero,Finset.sum_const_zero,sub_zero]
    rw [← hbc,← hr,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [← heq]
  exact T.sum_mem fun i _ => T.smul_mem _ (T.sum_mem fun j _ => ht i j _ (hc j))

end Algebra

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

section Multiplication
variable [IsLocallyNoetherian X] (I : X.IdealSheafData) (n : ℕ) {m : ℕ}

omit [IsLocallyNoetherian X] in
lemma mulSec {U : X.Opens} {a b : Γ(X,U)} (ha : a ∈ idealSections I U)
    (hb : b ∈ powerSections I U n) : a * b ∈ powerSections I U (n+1) := by
  simp only [powerSections,idealSections,Ideal.mem_iInf,Ideal.mem_comap,map_mul] at *
  intro V hV
  change _ ∈ I.ideal V ^ (n+1)
  rw [pow_succ']
  exact Ideal.mul_mem_mul (ha V hV) (hb V hV)

def mult (a : idealSections I ⊤) : modI (I ^ n) ⟶ modI (I ^ (n+1)) := by
  let f (U : X.Opens) : Γ(modI (I ^ n),U) →ₗ[Γ(X,U)] Γ(modI (I ^ (n+1)),U) :=
    { toFun := fun b => ⟨res U a.val * incl (I ^ n) U b, mulSec I n
        (show res U a.val ∈ idealSections I U from ((modI I).val.map U.leTop.op a).property)
        (show incl (I ^ n) U b ∈ powerSections I U n from b.property)⟩
      map_add' := fun b c => Subtype.ext (mul_add (res U a.val) (incl (I ^ n) U b) (incl (I ^ n) U c))
      map_smul' := fun r b => Subtype.ext (mul_left_comm (res U a.val) r (incl (I ^ n) U b)) }
  refine ⟨PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom (f U.unop).toAddMonoidHom
      naturality := ?_ } (fun U r x => (f U.unop).map_smul r x)⟩
  intro U V i
  ext x
  apply Subtype.ext
  change res V.unop a.val * X.presheaf.map i x.val =
    X.presheaf.map i (res U.unop a.val * (incl (I ^ n) U.unop x))
  rw [map_mul]
  unfold res
  rw [← CommRingCat.comp_apply,← Functor.map_comp]
  rfl

abbrev copies (m : ℕ) := fun _ : Fin m => modI (I ^ n)
abbrev productMap (a : Fin m → idealSections I ⊤) :=
  biproduct.desc (f := copies I n m) (fun i => mult I n (a i))


open private biproductSections biproductSections_apply from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTwistPresentations
open SchemeFoundations.NilpotentCartierThickeningLayers (kernelSectionsEquiv kernelSectionsEquiv_apply)
open Opposite

abbrev coords (m : ℕ) (U : X.Opens) :
    Γ(biproduct (copies I n m),U) →ₗ[Γ(X,U)] (Fin m → Γ(X,U)) :=
  LinearMap.pi fun i => (incl (I ^ n) U).comp ((biproduct.π (copies I n m) i).val.app (op U)).hom

lemma coordsInj (U : X.Opens) : Function.Injective (coords I n m U) := by
  intro x y h
  apply (biproductSections (copies I n m) U).injective
  funext i
  rw [biproductSections_apply,biproductSections_apply]
  exact Subtype.ext (congrFun h i)

lemma coordsMem (U : X.Opens) (b : Γ(biproduct (copies I n m),U)) (i : Fin m) :
    coords I n m U b i ∈ powerSections I U n :=
  ((biproduct.π (copies I n m) i).app U b).property

lemma coordsSurj (U : X.Opens) (b : Fin m → Γ(X,U)) (h : ∀ i, b i ∈ powerSections I U n) :
    ∃ x, coords I n m U x = b := by
  let y : ∀ i, Γ(copies I n m i,U) := fun i => ⟨b i,h i⟩
  obtain ⟨x,hx⟩ := (biproductSections (copies I n m) U).surjective y
  refine ⟨x,funext fun i => ?_⟩
  have hi := congrFun hx i
  rw [biproductSections_apply] at hi
  exact congrArg (incl (I ^ n) U) hi

abbrev values (a : Fin m → idealSections I ⊤) (U : X.Opens) := fun i => res U (a i).val

lemma productFormula (a : Fin m → idealSections I ⊤) (U : X.Opens)
    (b : Γ(biproduct (copies I n m),U)) :
    incl (I ^ (n+1)) U ((productMap I n a).app U b) =
      ∑ i, values I a U i * coords I n m U b i := by
  classical
  let B := copies I n m
  let f := productMap I n a
  have he : f = ∑ i, biproduct.π B i ≫ mult I n (a i) := by
    conv_lhs => rw [← Category.id_comp f,← biproduct.total (f := B)]
    rw [Preadditive.sum_comp]
    simp only [Category.assoc, f, productMap, B, biproduct.ι_desc]
  let S := SheafOfModules.evaluation X.ringCatSheaf (op U)
  have e := congrArg (fun q : biproduct B ⟶ modI (I ^ (n+1)) => S.map q) he
  rw [Functor.map_sum] at e
  change incl (I ^ (n+1)) U ((S.map f) b) = _
  rw [e]
  simp only [ModuleCat.hom_sum,LinearMap.sum_apply,map_sum]
  rfl


lemma productEpi (a : Fin m → idealSections I ⊤)
    (ha : ∀ U : X.affineOpens, Ideal.span (Set.range (values I a U.val)) = I.ideal U) :
    Epi (productMap I n a) := by
  constructor
  intro N f g e
  apply localExt
  intro U x hx
  obtain ⟨V,hV,hxV,hVU⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
  let W : X.affineOpens := ⟨V,hV⟩
  refine ⟨W,hVU,hxV,?_⟩
  let K := LinearMap.ker ((f.val.app (op V)).hom - (g.val.app (op V)).hom)
  have hk : I.ideal W ^ (n+1) ≤ K.map (incl (I ^ (n+1)) V) := by
    rw [pow_succ',← ha W, ← Ideal.span_eq (I := Ideal.span (Set.range (values I a W.val)) ^ n),
      Ideal.span_mul_span, Ideal.span_le]
    rintro _ ⟨_,⟨i,rfl⟩,b,hb,rfl⟩
    have hb' : b ∈ powerSections I V n := by
      change b ∈ powerSections I W.val n
      rw [powerSections_affine,← ha]
      exact hb
    let t : Γ(modI (I ^ n), V) := ⟨b,hb'⟩
    refine ⟨(mult I n (a i)).app V t,?_,rfl⟩
    have hi := congrArg (fun q : biproduct (copies I n m) ⟶ N =>
      biproduct.ι (copies I n m) i ≫ q) e
    simp only [productMap,biproduct.ι_desc_assoc] at hi
    exact sub_eq_zero.mpr (congrArg (fun q : modI (I ^ n) ⟶ N => q.app V t) hi)
  intro z
  have hz : incl (I ^ (n+1)) V z ∈ I.ideal W ^ (n+1) :=
    (powerSections_affine I W (n+1)) ▸
      (show incl (I ^ (n+1)) V z ∈ powerSections I W.val (n+1) from z.property)
  obtain ⟨w,hw,he⟩ := hk hz
  have : w = z := Subtype.ext he
  subst w
  exact sub_eq_zero.mp hw

abbrev kcoords (a : Fin m → idealSections I ⊤) (U : X.Opens) :
    Γ(kernel (productMap I n a),U) →ₗ[Γ(X,U)] (Fin m → Γ(X,U)) :=
  (coords I n m U).comp ((kernel.ι (productMap I n a)).val.app (op U)).hom

lemma kInj (a : Fin m → idealSections I ⊤) (U : X.Opens) :
    Function.Injective (kcoords I n a U) := by
  intro x y h
  apply (kernelSectionsEquiv (productMap I n a) U).injective
  apply Subtype.ext
  rw [kernelSectionsEquiv_apply,kernelSectionsEquiv_apply]
  exact coordsInj I n U h

lemma kLift (a : Fin m → idealSections I ⊤) (U : X.Opens) (b : Fin m → Γ(X,U))
    (hb : ∀ i, b i ∈ powerSections I U n) (hz : ∑ i, values I a U i * b i = 0) :
    ∃ t, kcoords I n a U t = b := by
  obtain ⟨x,hx⟩ := coordsSurj I n U b hb
  let f := productMap I n a
  have h : f.app U x = 0 := by
    apply Subtype.ext
    change incl (I ^ (n+1)) U (f.app U x) = 0
    rw [productFormula,hx,hz]
  obtain ⟨t,ht⟩ := (kernelSectionsEquiv f U).surjective ⟨x,h⟩
  have h' := congrArg Subtype.val ht
  rw [kernelSectionsEquiv_apply] at h'
  exact ⟨t,(congrArg (coords I n m U) h').trans hx⟩

lemma kRes (a : Fin m → idealSections I ⊤) (U : X.Opens)
    (t : Γ(kernel (productMap I n a),⊤)) (i : Fin m) :
    kcoords I n a U ((kernel (productMap I n a)).val.map U.leTop.op t) i =
      res U (kcoords I n a ⊤ t i) := by
  let q := kernel.ι (productMap I n a) ≫ biproduct.π (copies I n m) i
  exact congrArg (incl (I ^ n) U) (PresheafOfModules.naturality_apply q.val U.leTop.op t)

lemma relLift (a : Fin m → idealSections I ⊤) (i j : Fin m)
    (c : Γ(X,⊤)) (hc : c ∈ powerSections I ⊤ n) :
    ∃ t, ∀ U : X.Opens, kcoords I (n+1) a U
      ((kernel (productMap I (n+1) a)).val.map U.leTop.op t) =
      res U c • rel (values I a U) i j := by
  let v := values I a ⊤
  have hv (k : Fin m) : v k = (a k).val := resTop _
  have hb (k : Fin m) : (c • rel v i j) k ∈ powerSections I ⊤ (n+1) := by
    rw [Pi.smul_apply,smul_eq_mul,mul_comm]
    apply mulSec I n _ hc
    unfold rel
    rw [hv,hv]
    exact sub_mem (by split <;> [exact (a i).property; exact zero_mem _])
      (by split <;> [exact (a j).property; exact zero_mem _])
  have hz : ∑ k, v k * (c • rel v i j) k = 0 := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ c,← Finset.mul_sum,dotRel,mul_zero]
  obtain ⟨t,ht⟩ := kLift I (n+1) a ⊤ _ hb hz
  refine ⟨t, fun U => funext fun k => ?_⟩
  rw [kRes, ht]
  simp only [Pi.smul_apply,smul_eq_mul,rel,hv,map_mul,map_sub,values]
  split_ifs <;> simp

def PrincipalBasis (I : X.IdealSheafData) : Prop :=
  ∀ (U : X.Opens) (x : X), x ∈ U →
    ∃ V : X.affineOpens, V.val ≤ U ∧ x ∈ V.val ∧ ∃ d, I.ideal V = Ideal.span {d}

lemma kernelGenerated [IsIntegral X] (a : Fin m → idealSections I ⊤)
    (ha : ∀ U : X.affineOpens, Ideal.span (Set.range (values I a U.val)) = I.ideal U)
    {J : Ideal Γ(X,⊤)} (hj : Extended I J) (hp : PrincipalBasis I) :
    GloballyGenerated (kernel (productMap I (n+1) a)) := by
  apply (generates_iff _).mpr
  intro N f g e
  apply localExt
  intro U x hx
  obtain ⟨V,hV,hxV,d,hd⟩ := hp U x hx
  have : Nonempty V.val := ⟨⟨x,hxV⟩⟩
  refine ⟨V,hV,hxV,?_⟩
  let q := productMap I (n+1) a
  let K := LinearMap.ker ((f.val.app (op V.val)).hom - (g.val.app (op V.val)).hom)
  let T := K.map (kcoords I (n+1) a V.val)
  have hl (i j : Fin m) : I.ideal V ^ n ≤
      T.comap (LinearMap.toSpanSingleton Γ(X,V.val) (Fin m → Γ(X,V.val))
        (rel (values I a V.val) i j)) := by
    rw [hj,← Ideal.map_pow]
    apply Ideal.map_le_iff_le_comap.mpr
    intro c hc
    obtain ⟨t,ht⟩ := relLift I n a i j c (included (extendedPow hj n) hc)
    exact ⟨(kernel q).val.map V.val.leTop.op t, sub_eq_zero.mpr (restrictEq (e t) V.val), ht _⟩
  intro z
  let b := (kernel.ι q).app V.val z
  have hb (i : Fin m) : coords I (n+1) m V.val b i ∈ Ideal.span {d} * I.ideal V ^ n := by
    rw [← hd,← pow_succ',← powerSections_affine]
    exact coordsMem I (n+1) _ b i
  have hz : ∑ i, values I a V.val i * coords I (n+1) m V.val b i = 0 := by
    rw [← productFormula]
    have he : q.app V.val b = 0 := by
      change (kernel.ι q ≫ q).app V.val z = 0
      rw [kernel.condition]
      rfl
    rw [he,map_zero]
  obtain ⟨w,hw,he⟩ := koszul _ d _ ((ha V).trans hd) _ hb hz T (fun i j _ hc => hl i j hc)
  have : w = z := kInj I (n+1) a V.val he
  subst w
  exact sub_eq_zero.mp hw

end Multiplication

lemma pullbackPrincipal (I : X.IdealSheafData) (q : Y ⟶ (blowup X I).left) :
    PrincipalBasis (imageIdeal I (q ≫ (blowup X I).hom)) := by
  intro U x hx
  obtain ⟨W,hw,d,_,hd⟩ := Blowup.exceptional.1 X I (q x)
  obtain ⟨V,hV,hxV,hVU⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
    (show x ∈ U ⊓ q ⁻¹ᵁ W.val from ⟨hx,hw⟩)
  let T : Y.affineOpens := ⟨V,hV⟩
  refine ⟨T,hVU.trans inf_le_left,hxV,q.appLE W.val V (hVU.trans inf_le_right) d,?_⟩
  unfold imageIdeal
  rw [Scheme.IdealSheafData.comap_comp]
  change (imageIdeal (imageIdeal I (blowup X I).hom) q).ideal T = _
  rw [Blowup.charts.2.2.2.1 _ _ W T (hVU.trans inf_le_right),hd,Ideal.map_span,
    Set.image_singleton]

open private sections_epi_of_kernel_vanishing from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.VanishingIdealAffineNeighborhoods

omit [IsDomain A] in
lemma allPowers [IsAlgClosed (ResidueField A)] [IsIntegral X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec A) (hp : ClassicallyProjective p)
    (hd : schemeDimension (p.fiber (closedPoint A)) ≤ 1)
    (ho : Subsingleton ((cohomology (X := X) ⊤ 1).obj (SchemeFoundations.LineBundleSpecs.unit X)))
    {I : X.IdealSheafData} {J : Ideal Γ(X,⊤)}
    (h : Extended I J) (hb : PrincipalBasis I) (he : idealSections I ⊤ = J)
    (hfg : J.FG) (n : ℕ) : powerSections I ⊤ n = J ^ n := by
  obtain ⟨m,s,hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hfg
  have hm (i : Fin m) : s i ∈ J := hs ▸ Submodule.subset_span ⟨i,rfl⟩
  let a : Fin m → idealSections I ⊤ := fun i => ⟨s i,included h (hm i)⟩
  have ha (U : X.affineOpens) : Ideal.span (Set.range (values I a U.val)) = I.ideal U := by
    rw [h,← hs,Ideal.submodule_span_eq,Ideal.map_span,← Set.range_comp]
    rfl
  induction n with
  | zero =>
    apply le_antisymm _ (included (extendedPow h 0))
    rw [pow_zero J,Ideal.one_eq_top]
    exact le_top
  | succ n ih =>
    cases n with
    | zero =>
      change idealSections (I ^ 1) ⊤ = J ^ 1
      rwa [pow_one,pow_one]
    | succ n =>
      let q := productMap I (n+1) a
      have hq : Epi q := productEpi I (n+1) a ha
      have hcoh := (SchemeFoundations.CoherentModules.coherent_kernel_cokernel q
        (SchemeFoundations.FiniteTwistPresentations.biproduct_coherent (copies I (n+1) m)
          (fun _ => (cohIdeal _).choose_spec)) (cohIdeal _).choose_spec).1
      have hv := ModelVanishing.first p hp hd ho (kernel q) hcoh
        (kernelGenerated I n a ha h hb)
      have surj : Function.Surjective (q.app ⊤) :=
        (ModuleCat.epi_iff_surjective _).mp
          (sections_epi_of_kernel_vanishing q (ModuleCat.isZero_iff_subsingleton.mpr hv))
      refine le_antisymm ?_ (included (extendedPow h _))
      intro x hx
      obtain ⟨b,hb'⟩ := surj ⟨x,hx⟩
      have eq := productFormula I (n+1) a ⊤ b
      rw [show productMap I (n+1) a = q from rfl,hb'] at eq
      change x = _ at eq
      rw [eq,pow_succ']
      apply Ideal.sum_mem
      intro i _
      apply Ideal.mul_mem_mul
      · rw [values,resTop]
        exact hm i
      · rw [← ih]
        exact coordsMem _ _ _ b i

theorem normalizedBlowup : Specs.GeoVolumeTwo.RationalSections.normalizedBlowup.{u} := by
  intro A _ _ _ _ _ hd hs hr
  let B := blowup (Spec A) (center A)
  obtain ⟨hB,hf,hm,hp⟩ := geometry A hd hs
  let p := fromNormalization B.left ≫ B.hom
  refine ⟨hB,hf,hm,hp,?_⟩
  have hi := (ExceptionalSet.punctured A hd p hm.1).1
  have ho := hr _ p hm
  have hd' := fiberBound A hd hs p hm.1
  have : IsIntegral (normalization B.left) := hm.1.2.1
  have : IsProper p := hm.1.2.2.1
  have : IsLocallyNoetherian (normalization B.left) := LocallyOfFiniteType.isLocallyNoetherian p
  have h := extendedCenter A p
  refine ⟨hi,fun n => ⟨?_,vanish A p hp hd' ho (extendedPow h n)⟩⟩
  rw [Ideal.map_pow]
  exact allPowers A p hp hd' ho h (pullbackPrincipal _ _) (firstPower A p)
    (Ideal.FG.map (IsNoetherian.noetherian (maximalIdeal A)) _) n

end GeoVolumeTwo.RationalSections
