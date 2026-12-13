import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaLiftEtale
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Local
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Base
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open private thickSurj etaleExt liftRestrict from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Local
universe u
namespace GeoVolumeTwo.EtaLiftEtale
set_option backward.isDefEq.respectTransparency.types false

theorem covers : Specs.GeoVolumeTwo.EtaLiftEtale.covers.{u} := by
  intro Z S i _ _ Y _ J X _ f
  have nat (j : J) (x : ((baseChange i).obj (X j)).left) :
      projection Y i (((baseChange i).map (f j)).left x) =
      (f j).left (projection (X j) i x) :=
    congr($(Base.projectionNatural (f j) i) x)
  constructor
  · intro h y
    obtain ⟨j,x,hx⟩ := h (projection Y i y)
    obtain ⟨z,rfl⟩ := (projection (X j) i).surjective x
    exact ⟨j,z,(projection Y i).isClosedEmbedding.injective ((nat j z).trans hx)⟩
  · intro h y
    obtain ⟨z,rfl⟩ := (projection Y i).surjective y
    obtain ⟨j,x,rfl⟩ := h z
    exact ⟨j,_,(nat j x).symm⟩

theorem map_injective {Z S : Scheme.{u}} (i : Z ⟶ S) [Surjective i]
    (X Y : Over S) [Etale Y.hom] :
    Function.Injective (fun f : X ⟶ Y => (baseChange i).map f) := by
  intro f g h
  change (Base.baseChange i).map f = (Base.baseChange i).map g at h
  apply Over.OverMorphism.ext
  apply etaleExt Y.hom (projection X i)
  · rw [← Base.projectionNatural f i, ← Base.projectionNatural g i, h]
  · rw [Over.w, Over.w]

open MvPolynomial in
theorem smoothLiftNil {R A B C : Type u} [CommRing R] [CommRing A] [CommRing B]
    [CommRing C] [Algebra R A] [Algebra R B] [Algebra R C] [Algebra.Smooth R A]
    (q : B →ₐ[R] C) (hq : Function.Surjective q) (hn : RingHom.ker q ≤ nilradical B)
    (r : A →ₐ[R] C) : ∃ l : A →ₐ[R] B, ∀ x, q (l x) = r x := by
  obtain ⟨n,p,hp,hfg⟩ := Algebra.FinitePresentation.out (R := R) (A := A)
  choose b hb using fun j : Fin n => hq (r (p (X j)))
  let e : MvPolynomial (Fin n) R →ₐ[R] B := aeval b
  have he : q.comp e = r.comp p := by
    apply algHom_ext
    intro j
    simp [e,hb]
  let J := Ideal.map e.toRingHom (RingHom.ker p.toRingHom)
  have hj : J ≤ RingHom.ker q := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change p x = 0 at hx
    change q (e x) = 0
    rw [← AlgHom.comp_apply, he, AlgHom.comp_apply, hx, map_zero]
  have hjn := (hfg.map e.toRingHom).isNilpotent_iff_le_nilradical.mpr (hj.trans hn)
  let t := Ideal.Quotient.liftₐ (RingHom.ker p) ((Ideal.Quotient.mkₐ R J).comp e)
    (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx))
  let g := t.comp (Ideal.quotientKerAlgEquivOfSurjective hp).symm.toAlgHom
  obtain ⟨l,hl⟩ := Algebra.FormallySmooth.exists_lift J hjn g
  refine ⟨l, fun x => ?_⟩
  obtain ⟨y,rfl⟩ := hp x
  have h : Ideal.Quotient.mk J (l (p y)) = Ideal.Quotient.mk J (e y) := by
    change ((Ideal.Quotient.mkₐ R J).comp l) (p y) = _
    rw [hl]
    change t ((Ideal.quotientKerAlgEquivOfSurjective hp).symm (p y)) = _
    rw [Ideal.quotientKerAlgEquivOfSurjective_symm_apply]
    rfl
  have hh : q (l (p y) - e y) = 0 := hj (Ideal.Quotient.eq.mp h)
  rw [map_sub, sub_eq_zero] at hh
  exact hh.trans (DFunLike.congr_fun he y)

lemma kerNil {Z T : Scheme.{u}} [IsAffine Z] [IsAffine T] (i : Z ⟶ T) [Surjective i] :
    RingHom.ker i.appTop.hom ≤ nilradical Γ(T,⊤) := by
  apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mp
  have he : Spec.map i.appTop = Z.isoSpec.inv ≫ i ≫ T.isoSpec.hom := by
    rw [← Scheme.isoSpec_hom_naturality, Iso.inv_hom_id_assoc]
  have hs : Surjective (Spec.map i.appTop) := he.symm ▸ (by infer_instance : Surjective
    (Z.isoSpec.inv ≫ i ≫ T.isoSpec.hom))
  exact (Spec.map i.appTop).surjective.denseRange

lemma affineSquare {Z T X S : Scheme.{u}} [IsAffine Z] [IsAffine T] [IsAffine X] [IsAffine S]
    (i : Z ⟶ T) [IsClosedImmersion i] [Surjective i] (f : X ⟶ S) [Smooth f]
    (a : Z ⟶ X) (b : T ⟶ S) (h : a ≫ f = i ≫ b) :
    ∃ l : T ⟶ X, i ≫ l = a ∧ l ≫ f = b := by
  have w := congrArg Scheme.Hom.appTop h
  simp only [Scheme.Hom.comp_appTop] at w
  algebraize [f.appTop.hom, b.appTop.hom, i.appTop.hom.comp b.appTop.hom]
  have hs : Algebra.Smooth Γ(S,⊤) Γ(X,⊤) :=
    show f.appTop.hom.Smooth from HasRingHomProperty.appTop (P := @Smooth) f ‹Smooth f›
  let q : Γ(T,⊤) →ₐ[Γ(S,⊤)] Γ(Z,⊤) := ⟨i.appTop.hom, fun _ => rfl⟩
  let r : Γ(X,⊤) →ₐ[Γ(S,⊤)] Γ(Z,⊤) := ⟨a.appTop.hom, fun x => congr($(w) x)⟩
  obtain ⟨l,hl⟩ := smoothLiftNil q (IsClosedImmersion.isAffine_surjective_of_isAffine i).2
    (kerNil i) r
  let m := CommRingCat.ofHom l.toRingHom
  have e : m ≫ i.appTop = a.appTop := CommRingCat.hom_ext (RingHom.ext hl)
  have d : f.appTop ≫ m = b.appTop := CommRingCat.hom_ext (RingHom.ext l.commutes)
  refine ⟨T.isoSpec.hom ≫ Spec.map m ≫ X.isoSpec.inv, ?_, ?_⟩
  · apply (cancel_mono X.isoSpec.hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc, ← Scheme.isoSpec_hom_naturality, Category.assoc,
      ← Spec.map_comp, e, Scheme.isoSpec_hom_naturality]
  · apply (cancel_mono S.isoSpec.hom).mp
    simp only [Category.assoc]
    rw [← Scheme.isoSpec_hom_naturality f, Iso.inv_hom_id_assoc, ← Spec.map_comp, d, Scheme.isoSpec_hom_naturality]

lemma localSquare {Z T X S : Scheme.{u}} (i : Z ⟶ T) [IsClosedImmersion i] [Surjective i]
    (f : X ⟶ S) [Etale f] (a : Z ⟶ X) (b : T ⟶ S) (h : a ≫ f = i ≫ b) (t : T) :
    ∃ (W : T.Opens) (_ : t ∈ W) (l : W.toScheme ⟶ X),
      (i ∣_ W) ≫ l = (i ⁻¹ᵁ W).ι ≫ a ∧ l ≫ f = W.ι ≫ b := by
  obtain ⟨z,rfl⟩ := i.surjective t
  obtain ⟨V,hV,U,hU,hz,e,-⟩ := Smooth.exists_isStandardSmooth f (a z)
  let N := i.isClosedEmbedding.isInducing
  obtain ⟨O,ho,eq⟩ := N.isOpen_iff.mp (a ⁻¹ᵁ U).isOpen
  have m : i z ∈ b ⁻¹ᵁ V ⊓ (⟨O,ho⟩ : T.Opens) := by
    constructor
    · change (i ≫ b) z ∈ V
      rw [← h]
      exact e hz
    · change z ∈ i ⁻¹' O
      rwa [eq]
  obtain ⟨W,hw,ht,le⟩ := exists_isAffineOpen_mem_and_subset m
  have u : i ⁻¹ᵁ W ≤ a ⁻¹ᵁ U := by
    intro x hx
    exact show x ∈ (↑(a ⁻¹ᵁ U) : Set Z) from eq ▸ (show x ∈ i ⁻¹' O from (le hx).2)
  let : IsAffine U.toScheme := hU
  let : IsAffine V.toScheme := hV
  let : IsAffine W.toScheme := hw
  let : IsAffine (i ⁻¹ᵁ W).toScheme := hw.preimage i
  have : Surjective (i ∣_ W) := by
    constructor
    rintro ⟨x,hx⟩
    obtain ⟨y,rfl⟩ := i.surjective x
    refine ⟨⟨y,hx⟩,Subtype.ext ?_⟩
    exact congr($(morphismRestrict_ι i W) (⟨y,hx⟩ : (i ⁻¹ᵁ W).toScheme))
  obtain ⟨g,hg,hg'⟩ := affineSquare (i ∣_ W) (f.resLE V U e) (a.resLE U _ u)
    (b.resLE V _ (le.trans inf_le_left)) (by
      apply (cancel_mono V.ι).mp
      simp [h])
  refine ⟨W,ht,g ≫ U.ι,?_,?_⟩
  · rw [← Category.assoc,hg,Scheme.Hom.resLE_comp_ι]
  · rw [Category.assoc, ← Scheme.Hom.resLE_comp_ι f e, ← Category.assoc, hg',
      Scheme.Hom.resLE_comp_ι]

theorem liftSquare {Z T X S : Scheme.{u}} (i : Z ⟶ T) [IsClosedImmersion i] [Surjective i]
    (f : X ⟶ S) [Etale f] (a : Z ⟶ X) (b : T ⟶ S) (h : a ≫ f = i ≫ b) :
    ∃ l : T ⟶ X, i ≫ l = a ∧ l ≫ f = b := by
  choose W hw l hl hb using localSquare i f a b h
  have restrict (x : T) : i.resLE (W x) (i ⁻¹ᵁ W x) le_rfl ≫ l x =
      (i ⁻¹ᵁ W x).ι ≫ a := by rw [Scheme.Hom.resLE_eq_morphismRestrict, hl]
  have hc : TopologicalSpace.IsOpenCover W :=
    .mk (top_unique fun t _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨t,hw t⟩)
  let C := T.openCoverOfIsOpenCover W hc
  have agree {D : Scheme.{u}} (x : T) (m : D ⟶ T) (q : D ⟶ (W x).toScheme)
      (eq : q ≫ (W x).ι = m) :
      pullback.snd i m ≫ q ≫ l x = pullback.fst i m ≫ a := by
    rw [← Category.assoc]
    exact liftRestrict i a _ _ (restrict x) _ _ (by rw [Category.assoc,eq,pullback.condition])
  have compat (x y : T) : pullback.fst (W x).ι (W y).ι ≫ l x =
      pullback.snd (W x).ι (W y).ι ≫ l y := by
    let m := pullback.fst (W x).ι (W y).ι ≫ (W x).ι
    apply etaleExt f (pullback.snd i m)
    · exact (agree x m _ rfl).trans (agree y m _ pullback.condition.symm).symm
    · simp only [Category.assoc,hb,pullback.condition_assoc]
  let L := C.glueMorphisms l compat
  have fac (x : T) : (W x).ι ≫ L = l x := C.ι_glueMorphisms l compat x
  refine ⟨L,?_,?_⟩
  · apply Scheme.hom_ext_of_forall
    intro z
    refine ⟨i ⁻¹ᵁ W (i z), hw _, ?_⟩
    rw [← Scheme.Hom.resLE_comp_ι_assoc i (e := le_rfl), fac, restrict]
  · apply C.hom_ext
    intro x
    exact (Category.assoc _ L f).symm.trans ((congrArg (· ≫ f) (fac x)).trans (hb x))

theorem maps : Specs.GeoVolumeTwo.EtaLiftEtale.maps.{u} := by
  intro Z S i _ _ X Y _ _
  refine ⟨map_injective i X Y, fun g => ?_⟩
  obtain ⟨l,e,w⟩ := liftSquare (projection X i) Y.hom (g.left ≫ projection Y i) X.hom (by
    rw [Category.assoc, (Base.baseChangeSquare Y i).w, ← Category.assoc]
    change (g.left ≫ ((baseChange i).obj Y).hom) ≫ i = _
    rw [Over.w]
    exact (Base.baseChangeSquare X i).w.symm)
  refine ⟨Over.homMk l w, Over.OverMorphism.ext ?_⟩
  apply (cancel_mono (projection Y i)).mp
  exact (Base.projectionNatural (Over.homMk l w) i).trans e

open scoped TensorProduct
open Algebra

theorem etaleAwayJacobian {A D ι σ : Type*} [CommRing A] [CommRing D] [Algebra A D]
    [Finite ι] [Finite σ] (P : PreSubmersivePresentation A D ι σ) (h : P.dimension = 0) :
    Algebra.Etale A (Localization.Away P.jacobian) := by
  let C := Localization.Away P.jacobian
  let Q := PreSubmersivePresentation.localizationAway C P.jacobian
  have hj : IsUnit (Q.comp P).jacobian := by
    rw [PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian, Algebra.smul_def]
    have hu : IsUnit (algebraMap D C P.jacobian) := IsLocalization.Away.algebraMap_isUnit _
    exact hu.mul (by unfold Q; rw [PreSubmersivePresentation.localizationAway_jacobian]; exact hu)
  let L : SubmersivePresentation A C _ _ := ⟨Q.comp P,hj⟩
  apply Etale.iff_isStandardSmoothOfRelativeDimension_zero.mpr
  apply L.isStandardSmoothOfRelativeDimension
  change (Q.comp P).dimension = 0
  rw [PreSubmersivePresentation.dimension_comp_eq_dimension_add_dimension, h]
  simp [Presentation.dimension]

theorem affineLift : Specs.GeoVolumeTwo.EtaLiftEtale.affineLift.{u} := by
  classical
  intro A _ I B _ _ h
  let R := A ⧸ I
  let : Algebra A B := (algebraMap R B |>.comp (algebraMap A R)).toAlgebra
  have : IsScalarTower A R B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨ι,σ,hs,hi,P,hP⟩ := (Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.mp h).out
  have : P.HasCoeffs A := ⟨fun x _ => Ideal.Quotient.mk_surjective x⟩
  let D := P.ModelOfHasCoeffs A
  let Q := P.toPreSubmersivePresentation.ofHasCoeffs A
  let e : R ⊗[A] D ≃ₐ[R] B := P.tensorModelOfHasCoeffsEquiv A
  have eq : e ((1 : R) ⊗ₜ[A] Q.jacobian) = P.jacobian := by
    let : Fintype σ := Fintype.ofFinite σ
    rw [Q.jacobian_eq_jacobiMatrix_det]
    change (P.tensorModelOfHasCoeffsEquiv A)
      ((1 : R) ⊗ₜ[A] Ideal.Quotient.mk _ (P.jacobianOfHasCoeffs A)) = _
    rw [Presentation.tensorModelOfHasCoeffsEquiv_tmul, map_one, one_mul,
      SubmersivePresentation.aeval_jacobianOfHasCoeffs]
  let x := (1 : R) ⊗ₜ[A] Q.jacobian
  have hu : IsUnit x := by
    have hh : IsUnit (e x) := eq.symm ▸ P.jacobian_isUnit
    simpa using hh.map e.symm
  have : IsLocalization.Away x (R ⊗[A] D) :=
    IsLocalization.away_of_isUnit_of_bijective _ hu Function.bijective_id
  let C := Localization.Away Q.jacobian
  let t := IsLocalization.Away.tensorProductEquivTMulRight A R Q.jacobian C
  let s := IsLocalization.algEquiv (Submonoid.powers x) (Localization.Away x) (R ⊗[A] D)
  exact ⟨C, inferInstance, inferInstance, etaleAwayJacobian Q hP,
    ⟨(t.trans (s.restrictScalars R)).trans e⟩⟩


end GeoVolumeTwo.EtaLiftEtale

namespace GeoVolumeTwo.EtaLiftEtale
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
variable {S Z X Y : Scheme.{u}}

lemma finite_of_thick (a : X ⟶ Y) [IsClosedImmersion a] [Surjective a]
    (p : Y ⟶ S) [Etale p] [IsFinite (a ≫ p)] : IsFinite p := by
  let m := pullback.map (a ≫ p) (a ≫ p) p p a a (𝟙 S) (by simp) (by simp)
  have : IsClosedImmersion m := MorphismProperty.pullbackMap (P := @IsClosedImmersion)
    (show IsClosedImmersion a from inferInstance) inferInstance rfl rfl
  have eq : a ≫ pullback.diagonal p = pullback.diagonal (a ≫ p) ≫ m := by
    apply pullback.hom_ext <;> simp [m]
  have : IsSeparated p := by
    constructor
    apply IsClosedImmersion.of_isPreimmersion
    have hr : Set.range (pullback.diagonal p) = Set.range (a ≫ pullback.diagonal p) :=
      by ext y; exact ⟨by rintro ⟨z,rfl⟩; obtain ⟨x,rfl⟩ := a.surjective z; exact ⟨x,rfl⟩,
        by rintro ⟨x,rfl⟩; exact ⟨a x,rfl⟩⟩
    rw [hr,eq]
    exact (pullback.diagonal (a ≫ p) ≫ m).isClosedEmbedding.isClosed_range
  have : UniversallyClosed p := UniversallyClosed.of_comp_surjective a p
  have : IsProper p := {}
  have : LocallyQuasiFinite p := by
    apply LocallyQuasiFinite.of_finite_preimage_singleton
    intro s
    apply (((a ≫ p).finite_preimage_singleton s).image a).subset
    intro y hy
    obtain ⟨x,rfl⟩ := a.surjective y
    exact ⟨x,hy,rfl⟩
  exact IsFinite.of_isProper_of_locallyQuasiFinite p

/-- In particular, a nilpotent closed immersion meets the hypotheses of all three
site statements above and below. -/
lemma surjective_of_nilpotent (i : Z ⟶ S) [IsClosedImmersion i] (h : IsNilpotent i.ker) :
    Surjective i := ⟨thickSurj i h⟩

lemma baseChange_properties (i : Z ⟶ S) [IsClosedImmersion i] [Surjective i]
    (Y : Over S) [Etale Y.hom] :
    Etale ((baseChange i).obj Y).hom ∧ (IsFinite ((baseChange i).obj Y).hom ↔ IsFinite Y.hom) := by
  change Etale (pullback.snd Y.hom i) ∧ (IsFinite (pullback.snd Y.hom i) ↔ _)
  refine ⟨inferInstance, ?_, fun _ => by infer_instance⟩
  intro h
  have : IsFinite (pullback.fst Y.hom i ≫ Y.hom) := by
    rw [pullback.condition]
    infer_instance
  exact finite_of_thick (pullback.fst Y.hom i) Y.hom

def Liftable (i : Z ⟶ S) (f : X ⟶ Z) (U : X.Opens) : Prop :=
  ∃ (Y : Scheme.{u}) (p : Y ⟶ S) (a : U.toScheme ⟶ Y), Etale p ∧ IsPullback a (U.ι ≫ f) p i

open scoped TensorProduct

lemma affineChart [IsAffine Z] [IsAffine S] [IsAffine X]
    (i : Z ⟶ S) [IsClosedImmersion i] (f : X ⟶ Z) [Etale f] :
    ∃ (Y : Scheme.{u}) (p : Y ⟶ S) (a : X ⟶ Y), Etale p ∧ IsPullback a f p i := by
  let A := Γ(S,⊤)
  let B := Γ(X,⊤)
  let I := RingHom.ker i.appTop.hom
  let R := A ⧸ I
  let e : CommRingCat.of R ≅ Γ(Z,⊤) :=
    (RingHom.quotientKerEquivOfSurjective
      (f := i.appTop.hom) (IsClosedImmersion.isAffine_surjective_of_isAffine i).2).toCommRingCatIso
  let : Algebra R B := (e.hom ≫ f.appTop).hom.toAlgebra
  have : Algebra.Etale R B :=
    (RingHom.Etale.respectsIso.cancel_left_isIso e.hom f.appTop).mpr
      (HasRingHomProperty.appTop (P := @Etale) f inferInstance)
  obtain ⟨C,_,_,hc,⟨d⟩⟩ := affineLift A I B
  let q := CommRingCat.ofHom (algebraMap A R)
  let g := CommRingCat.ofHom (algebraMap A C)
  let p := Spec.map g ≫ S.isoSpec.inv
  let z : Z ≅ Spec (.of R) := Z.isoSpec ≪≫ Scheme.Spec.mapIso e.op
  let t : X ≅ pullback (Spec.map q) (Spec.map g) :=
    X.isoSpec ≪≫ Scheme.Spec.mapIso d.toRingEquiv.toCommRingCatIso.op ≪≫
      (pullbackSpecIso A R C).symm
  have ht : t.hom ≫ pullback.fst _ _ = f ≫ z.hom := by
    dsimp only [t,z,Iso.trans_hom,Iso.symm_hom]
    rw [Category.assoc,Category.assoc,pullbackSpecIso_inv_fst',
      ← Category.assoc f, ← Scheme.isoSpec_hom_naturality,Category.assoc]
    change X.isoSpec.hom ≫ Spec.map d.toRingEquiv.toCommRingCatIso.hom ≫ _ =
      _ ≫ _ ≫ Spec.map e.hom
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 2
    exact CommRingCat.hom_ext (RingHom.ext d.commutes)
  have hz : z.hom ≫ Spec.map q = i ≫ S.isoSpec.hom := by
    change (Z.isoSpec.hom ≫ Spec.map e.hom) ≫ _ = _
    rw [Category.assoc, ← Spec.map_comp, ← Scheme.isoSpec_hom_naturality]
    rfl
  have : Etale (Spec.map g) := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr hc)
  refine ⟨_,p,t.hom ≫ pullback.snd _ _,inferInstance,?_⟩
  apply (IsPullback.of_hasPullback (Spec.map q) (Spec.map g)).flip.of_iso t.symm
    (Iso.refl _) z.symm S.isoSpec.symm
  · simp
  · apply (cancel_epi t.hom).mp
    simp only [Iso.symm_hom,← Category.assoc,ht,Iso.hom_inv_id,Category.id_comp]
    simp
  · simp [p]
  · apply (cancel_epi z.hom).mp
    rw [Iso.symm_hom,Iso.symm_hom, Iso.hom_inv_id_assoc, ← Category.assoc,hz]
    simp

variable (i : Z ⟶ S) (f : X ⟶ Z)
abbrev Index := {U : X.Opens // Liftable i f U}

lemma basis [IsClosedImmersion i] [Etale f] (W : X.Opens) (x : X) (h : x ∈ W) :
    ∃ j : Index i f, x ∈ j.val ∧ j.val ≤ W := by
  obtain ⟨V,hV,hx,-⟩ := exists_isAffineOpen_mem_and_subset
    (U := ⊤) (x := i (f x)) trivial
  obtain ⟨U,hU,hu,le⟩ := exists_isAffineOpen_mem_and_subset
    (U := W ⊓ f ⁻¹ᵁ (i ⁻¹ᵁ V)) (x := x) ⟨h,hx⟩
  let : IsAffine U.toScheme := hU
  let : IsAffine V.toScheme := hV
  let : IsAffine (i ⁻¹ᵁ V).toScheme := hV.preimage i
  obtain ⟨Y,p,a,hp,sq⟩ := affineChart (i ∣_ V) (f.resLE _ U (le.trans inf_le_right))
  have s := sq.paste_vert (isPullback_morphismRestrict i V)
  rw [Scheme.Hom.resLE_comp_ι] at s
  exact ⟨⟨U,Y,p ≫ V.ι,a,inferInstance,s⟩,hu,le.trans inf_le_left⟩

namespace Index
variable {i f} (j : Index i f)

def obj : Scheme.{u} := j.property.choose
def p : j.obj ⟶ S := j.property.choose_spec.choose
def a : j.val.toScheme ⟶ j.obj := j.property.choose_spec.choose_spec.choose
instance : Etale j.p := j.property.choose_spec.choose_spec.choose_spec.1
lemma square : IsPullback j.a (j.val.ι ≫ f) j.p i :=
  j.property.choose_spec.choose_spec.choose_spec.2

instance [IsClosedImmersion i] : IsClosedImmersion j.a :=
  MorphismProperty.of_isPullback j.square.flip inferInstance
instance [Surjective i] : Surjective j.a :=
  MorphismProperty.of_isPullback j.square.flip inferInstance

variable [IsClosedImmersion i] [Surjective i] {j k l : Index i f}

lemma transition (u : j ⟶ k) : ∃ m : j.obj ⟶ k.obj,
    j.a ≫ m = X.homOfLE (leOfHom u : j.val ≤ k.val) ≫ k.a ∧ m ≫ k.p = j.p := by
  apply liftSquare j.a k.p
  rw [Category.assoc,k.square.w,j.square.w, ← Category.assoc, ← Category.assoc,
    Scheme.homOfLE_ι]

def tr (u : j ⟶ k) := (transition u).choose
@[reassoc] lemma a_tr (u : j ⟶ k) :
    j.a ≫ tr u = X.homOfLE (leOfHom u : j.val ≤ k.val) ≫ k.a :=
  (transition u).choose_spec.1
@[reassoc (attr := simp)] lemma tr_p (u : j ⟶ k) : tr u ≫ k.p = j.p :=
  (transition u).choose_spec.2

instance open_tr (u : j ⟶ k) : IsOpenImmersion (tr u) := by
  have : Etale (tr u ≫ k.p) := by rw [tr_p]; infer_instance
  have : Etale (tr u) := Etale.of_comp _ k.p
  have : Mono (tr u) := by
    constructor
    intro D g h e
    have w : g ≫ j.p = h ≫ j.p := by
      rw [← tr_p u, ← Category.assoc, e, Category.assoc]
    let r := pullback.fst g j.a
    let s := pullback.snd g j.a
    have rs : r ≫ g = s ≫ j.a := pullback.condition
    apply etaleExt j.p r _ w
    have wh : (r ≫ h) ≫ j.p = (s ≫ j.val.ι ≫ f) ≫ i := by
      rw [Category.assoc, ← w, ← Category.assoc,rs,Category.assoc,j.square.w]
      simp only [Category.assoc]
    let d := j.square.lift _ _ wh
    have hd : d ≫ j.a = r ≫ h := j.square.lift_fst _ _ wh
    have sd : s = d := by
      apply (cancel_mono (X.homOfLE (leOfHom u : j.val ≤ k.val) ≫ k.a)).mp
      rw [← a_tr u, ← Category.assoc, ← rs, Category.assoc,e, ← Category.assoc d,hd,
        Category.assoc]
    rw [rs,sd,hd]
  exact IsOpenImmersion.of_flat_of_mono _

end Index
variable [IsClosedImmersion i] [Surjective i]
open Index

def diagram : Index i f ⥤ Scheme.{u} where
  obj j := j.obj
  map u := tr u
  map_id j := by
    apply etaleExt j.p j.a
    · rw [a_tr, Category.comp_id]
      simp
    · simp
  map_comp {j k l} u v := by
    apply etaleExt l.p j.a
    · rw [a_tr,a_tr_assoc,a_tr]
      simp
    · simp

instance {j k : Index i f} (u : j ⟶ k) : IsOpenImmersion ((diagram i f).map u) :=
  open_tr u

lemma tr_apply {j k : Index i f} (u : j ⟶ k) (x : j.val.toScheme) :
    (diagram i f).map u (j.a x) = k.a ⟨x.val,(show j.val ≤ k.val from leOfHom u) x.property⟩ :=
  by
    have he := congr($(a_tr u) x)
    simp only [Scheme.Hom.comp_apply] at he
    exact he.trans (congrArg k.a (Subtype.ext (X.homOfLE_apply _ x)))

variable [Etale f]

lemma common {j k : Index i f} (x : j.val.toScheme) (y : k.val.toScheme) (e : x.val = y.val) :
    ∃ (l : Index i f) (u : l ⟶ j) (v : l ⟶ k) (t : l.obj),
      (diagram i f).map u t = j.a x ∧ (diagram i f).map v t = k.a y := by
  obtain ⟨l,h,le⟩ := basis i f (j.val ⊓ k.val) x.val ⟨x.property,e.symm ▸ y.property⟩
  refine ⟨l,homOfLE (le.trans inf_le_left),homOfLE (le.trans inf_le_right),l.a ⟨_,h⟩,?_,?_⟩
  · rw [tr_apply]; rfl
  · rw [tr_apply]
    exact congrArg k.a (Subtype.ext e)

instance locallyDirected : (diagram i f ⋙ Scheme.forget).IsLocallyDirected := by
  constructor
  intro j k l u v x y e
  obtain ⟨x,rfl⟩ := j.a.surjective x
  obtain ⟨y,rfl⟩ := k.a.surjective y
  change (diagram i f).map u (j.a x) = (diagram i f).map v (k.a y) at e
  rw [tr_apply,tr_apply] at e
  exact common i f x y (congrArg Subtype.val (l.a.isClosedEmbedding.injective e))

abbrev glued := colimit (diagram i f)
abbrev incl (j : Index i f) : j.obj ⟶ glued i f := colimit.ι (diagram i f) j

instance (j : Index i f) : IsOpenImmersion (incl i f j) := by
  exact inferInstanceAs (IsOpenImmersion ((Scheme.IsLocallyDirected.openCover (diagram i f)).f j))

def structureCocone : Cocone (diagram i f) where
  pt := S
  ι := { app := fun j => j.p
         naturality := by intro j k u; exact (tr_p u).trans (Category.comp_id _).symm }

def proj : glued i f ⟶ S := colimit.desc _ (structureCocone i f)

@[reassoc] lemma incl_proj (j : Index i f) : incl i f j ≫ proj i f = j.p :=
  colimit.ι_desc _ _

instance : Etale (proj i f) := by
  apply (IsZariskiLocalAtSource.iff_of_openCover
    (Scheme.IsLocallyDirected.openCover (diagram i f))).mpr
  intro j
  change Etale (incl i f j ≫ proj i f)
  rw [incl_proj]
  infer_instance

lemma chart_naturality {j k : Index i f} (u : j ⟶ k) :
    X.homOfLE (leOfHom u : j.val ≤ k.val) ≫ k.a ≫ incl i f k = j.a ≫ incl i f j := by
  rw [← Category.assoc, ← a_tr u, Category.assoc]
  exact congrArg (j.a ≫ ·) (colimit.w (diagram i f) u)

lemma chart_compat (j k : Index i f) :
    pullback.fst j.val.ι k.val.ι ≫ j.a ≫ incl i f j =
      pullback.snd j.val.ι k.val.ι ≫ k.a ≫ incl i f k := by
  let D := pullback j.val.ι k.val.ι
  let g := pullback.fst j.val.ι k.val.ι
  let h := pullback.snd j.val.ι k.val.ι
  let m := g ≫ j.val.ι
  have hm : m = h ≫ k.val.ι := pullback.condition
  apply Scheme.hom_ext_of_forall
  intro x
  have hj : m x ∈ j.val := (g x).property
  have hk : m x ∈ k.val := by rw [hm]; exact (h x).property
  obtain ⟨l,hl,le⟩ := basis i f (j.val ⊓ k.val) (m x) ⟨hj,hk⟩
  let W := m ⁻¹ᵁ l.val
  let r := m ∣_ l.val
  have fac {n : Index i f} (u : l ⟶ n) (v : D ⟶ n.val.toScheme) (e : m = v ≫ n.val.ι) :
      W.ι ≫ v ≫ n.a ≫ incl i f n = r ≫ l.a ≫ incl i f l := by
    have e' : W.ι ≫ v = r ≫ X.homOfLE (leOfHom u : l.val ≤ n.val) := by
      apply (cancel_mono n.val.ι).mp
      rw [Category.assoc,← e,Category.assoc,Scheme.homOfLE_ι,morphismRestrict_ι]
    rw [← Category.assoc,e',Category.assoc,chart_naturality i f u]
  exact ⟨W,hl,(fac (n := j) (homOfLE (le.trans inf_le_left)) g rfl).trans
    (fac (n := k) (homOfLE (le.trans inf_le_right)) h hm).symm⟩

omit [Surjective i] in
lemma cover_top : TopologicalSpace.IsOpenCover (fun j : Index i f => j.val) := by
  apply TopologicalSpace.IsOpenCover.mk
  apply top_unique
  intro x _
  obtain ⟨j,hj,-⟩ := basis i f ⊤ x trivial
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨j,hj⟩

def chartCover := X.openCoverOfIsOpenCover _ (cover_top i f)

def intoGlued : X ⟶ glued i f :=
  (chartCover i f).glueMorphisms (fun j : Index i f => j.a ≫ incl i f j) (chart_compat i f)

@[reassoc] lemma chart_into (j : Index i f) :
    j.val.ι ≫ intoGlued i f = j.a ≫ incl i f j :=
  (chartCover i f).ι_glueMorphisms _ (chart_compat i f) j

lemma into_proj : intoGlued i f ≫ proj i f = f ≫ i := by
  apply (chartCover i f).hom_ext
  intro j
  change j.val.ι ≫ _ = j.val.ι ≫ _
  rw [chart_into_assoc,incl_proj,j.square.w,Category.assoc]

lemma into_bijective : Function.Bijective (intoGlued i f) := by
  have fac (j : Index i f) (x : j.val.toScheme) :
      intoGlued i f x.val = incl i f j (j.a x) := congr($(chart_into i f j) x)
  constructor
  · intro x y e
    obtain ⟨j,hj,-⟩ := basis i f ⊤ x trivial
    obtain ⟨k,hk,-⟩ := basis i f ⊤ y trivial
    have eq := (fac j ⟨x,hj⟩).symm.trans (e.trans (fac k ⟨y,hk⟩))
    obtain ⟨l,u,v,t,h₁,h₂⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff
      (diagram i f) (i := j) (j := k) (xi := j.a ⟨x,hj⟩) (xj := k.a ⟨y,hk⟩)).mp eq
    obtain ⟨z,rfl⟩ := l.a.surjective t
    rw [tr_apply] at h₁ h₂
    exact (congrArg Subtype.val (j.a.isClosedEmbedding.injective h₁)).symm.trans
      (congrArg Subtype.val (k.a.isClosedEmbedding.injective h₂))
  · intro y
    obtain ⟨j,t,rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (diagram i f) y
    obtain ⟨x,rfl⟩ := j.a.surjective t
    exact ⟨_,fac j x⟩

def comparison : X ⟶ pullback (proj i f) i :=
  pullback.lift _ _ (into_proj i f)

@[reassoc (attr := simp)] lemma comparison_fst :
    comparison i f ≫ pullback.fst _ _ = intoGlued i f := pullback.lift_fst _ _ _
@[reassoc (attr := simp)] lemma comparison_snd :
    comparison i f ≫ pullback.snd _ _ = f := pullback.lift_snd _ _ _

lemma comparison_chart (j : Index i f) : IsOpenImmersion (j.val.ι ≫ comparison i f) := by
  have sq : IsPullback j.a (j.val.ι ≫ comparison i f) (incl i f j)
      (pullback.fst (proj i f) i) := by
    apply IsPullback.of_bot _ _ (IsPullback.of_hasPullback (proj i f) i)
    · rw [Category.assoc,comparison_snd,incl_proj]
      exact j.square
    · rw [Category.assoc,comparison_fst,chart_into]
  exact MorphismProperty.of_isPullback sq inferInstance

instance comparison_iso : IsIso (comparison i f) := by
  have : IsOpenImmersion (comparison i f) := by
    apply IsOpenImmersion.of_openCover_source _ (chartCover i f) _ (comparison_chart i f)
    intro x y e
    apply (into_bijective i f).1
    rw [← comparison_fst]
    simp only [Scheme.Hom.comp_apply,e]
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top
  apply top_unique
  intro y _
  obtain ⟨x,hx⟩ := (into_bijective i f).2 (pullback.fst (proj i f) i y)
  refine ⟨x,(pullback.fst (proj i f) i).isClosedEmbedding.injective ?_⟩
  rw [← Scheme.Hom.comp_apply,comparison_fst,hx]

lemma glued_square : IsPullback (intoGlued i f) f (proj i f) i :=
  IsPullback.of_iso_pullback ⟨into_proj i f⟩ (asIso (comparison i f))
    (comparison_fst i f) (comparison_snd i f)

theorem objects : Specs.GeoVolumeTwo.EtaLiftEtale.objects.{u} := by
  intro Z S i _ _ X _
  let Y := Over.mk (proj i X.hom)
  have sq := glued_square i X.hom
  refine ⟨Y,show Etale (proj i X.hom) from inferInstance,⟨?_⟩,?_⟩
  · symm
    exact Over.isoMk (asIso (comparison i X.hom)) (comparison_snd i X.hom)
  · intro hf
    have : IsClosedImmersion (intoGlued i X.hom) :=
      MorphismProperty.of_isPullback sq.flip inferInstance
    have : Surjective (intoGlued i X.hom) := ⟨(into_bijective i X.hom).2⟩
    have : IsFinite (intoGlued i X.hom ≫ proj i X.hom) := by
      rw [sq.w]
      infer_instance
    exact finite_of_thick (intoGlued i X.hom) (proj i X.hom)

end
end GeoVolumeTwo.EtaLiftEtale
