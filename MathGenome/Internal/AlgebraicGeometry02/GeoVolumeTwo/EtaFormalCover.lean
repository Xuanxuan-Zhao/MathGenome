import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.QCoh
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaFormalCover
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaLiftEtale
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaPuncturedSections
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RelSpec
import Mathlib.AlgebraicGeometry.QuasiAffine
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineBaseChangeTensorSections

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AdvCommAlg
universe u
noncomputable section
namespace GeoVolumeTwo.EtaFormalCover
open EtaPuncturedSections
set_option backward.isDefEq.respectTransparency false
variable (D : Type u) [CommRing D] [IsLocalRing D]

lemma zero_project : zero D ≫ project D = 𝟙 _ := by
  apply (cancel_mono (punctured D).ι).mp
  unfold project zero tube
  rw [Category.assoc, morphismRestrict_ι, ← Category.assoc,
    Scheme.Hom.resLE_comp_ι, Category.assoc, ← Spec.map_comp, Category.id_comp]
  have h : CommRingCat.ofHom (PowerSeries.C (R := D)) ≫
      CommRingCat.ofHom (PowerSeries.constantCoeff (R := D)) = 𝟙 _ := by
    ext x
    exact PowerSeries.constantCoeff_C x
  rw [h, Spec.map_id, Category.comp_id]

instance closedLevel (n : ℕ) : IsClosedImmersion (inclusion D n) := by
  have : IsClosedImmersion (quotientSpec D n) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  unfold inclusion
  infer_instance

lemma zeroFactor (n : ℕ) :
    ∃ i : (punctured D).toScheme ⟶ (level D n).toScheme,
      i ≫ inclusion D n = zero D ∧ IsClosedImmersion i ∧ Surjective i := by
  let c := PowerSeries.constantCoeff (R := D)
  let q := Ideal.Quotient.lift (ideal D n) c (by
    change ideal D n ≤ RingHom.ker c
    rw [ideal, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    simp [c])
  let g := Spec.map (CommRingCat.ofHom q)
  have he : g ≫ quotientSpec D n = Spec.map (CommRingCat.ofHom c) := by
    unfold g quotientSpec
    rw [← Spec.map_comp]
    rfl
  have hl : punctured D ≤ g ⁻¹ᵁ level D n := by
    unfold level
    rw [← Scheme.Hom.comp_preimage, he]
    intro x hx
    exact (zero D ⟨x,hx⟩).2 |> fun hh => by
      unfold zero at hh
      rw [Scheme.Hom.coe_resLE_apply] at hh
      exact hh
  let i := g.resLE _ _ hl
  have hi : i ≫ inclusion D n = zero D := by
    apply (cancel_mono (tube D).ι).mp
    unfold i inclusion zero level
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.Hom.resLE_comp_ι,
      Category.assoc, he, Scheme.Hom.resLE_comp_ι]
  refine ⟨i,hi,?_,?_⟩
  · have : IsClosedImmersion (i ≫ inclusion D n ≫ project D) := by
      rw [← Category.assoc, hi, zero_project]
      infer_instance
    have : IsSeparated (project D) := by
      apply +allowSynthFailures @IsSeparated.of_comp _ _ _ (project D) (punctured D).ι
      unfold project
      rw [morphismRestrict_ι]
      infer_instance
    exact IsClosedImmersion.of_comp i (inclusion D n ≫ project D)
  · have hs : Function.Surjective q := fun x => ⟨Ideal.Quotient.mk _ (PowerSeries.C x),
      PowerSeries.constantCoeff_C x⟩
    constructor
    rintro ⟨y,hy⟩
    have hr : y ∈ Set.range (PrimeSpectrum.comap q) := by
      rw [range_comap_of_surjective _ _ hs]
      intro a ha
      obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
      have hb : PowerSeries.X ∣ b := PowerSeries.X_dvd_iff.mpr ha
      apply y.isPrime.mem_of_pow_mem (n := n+1)
      rw [← map_pow, (Ideal.Quotient.eq_zero_iff_mem.mpr
        (show b ^ (n+1) ∈ ideal D n from Ideal.mem_span_singleton.mpr (pow_dvd_pow_of_dvd hb _)))]
      exact Ideal.zero_mem _
    obtain ⟨x,hx⟩ := hr
    change g x = y at hx
    subst y
    have hx' : x ∈ punctured D := by
      change (g ≫ quotientSpec D n ≫ Spec.map (CommRingCat.ofHom (PowerSeries.C (R := D)))) x ∈ punctured D at hy
      rw [← Category.assoc, he, ← Spec.map_comp] at hy
      have h : CommRingCat.ofHom (PowerSeries.C (R := D)) ≫ CommRingCat.ofHom c = 𝟙 _ := by
        ext a
        exact PowerSeries.constantCoeff_C a
      rwa [h, Spec.map_id] at hy
    exact ⟨⟨x,hx'⟩,Subtype.ext (Scheme.Hom.coe_resLE_apply _ _ _)⟩

section
variable {S T U : Scheme.{u}} (X : Over S) {f : T ⟶ S} {g : U ⟶ S}
    (i : T ⟶ U) (e : i ≫ g = f)

def step (e : i ≫ g = f) : ((baseChange f).obj X).left ⟶ ((baseChange g).obj X).left :=
  (Base.baseChangeSquare X g).lift (projection X f) (structureMap X f ≫ i)
    (by rw [Category.assoc,e]; exact (Base.baseChangeSquare X f).w)

@[reassoc (attr := simp)]
lemma step_proj (e : i ≫ g = f) : step X i e ≫ projection X g = projection X f :=
  (Base.baseChangeSquare X g).lift_fst _ _ _

lemma step_square (e : i ≫ g = f) :
    IsPullback (step X i e) (structureMap X f) (structureMap X g) i := by
  apply IsPullback.of_right _ (show step X i e ≫ structureMap X g = _ from
    (Base.baseChangeSquare X g).lift_snd _ _ _) (Base.baseChangeSquare X g)
  rw [step_proj,e]
  exact Base.baseChangeSquare X f

end

open private etaleExt from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Local

abbrev sourceAt (X : Over (tube D).toScheme) (n : ℕ) :=
  ((baseChange (inclusion D n)).obj X).left

def Complete (X : Over (tube D).toScheme) : Prop :=
  ∀ s : ∀ n, Γ(sourceAt D X n, ⊤),
    (∀ i j : ℕ, i ≤ j → ∀ f : (level D i).toScheme ⟶ (level D j).toScheme,
      ∀ e : f ≫ inclusion D j = inclusion D i,
        (step X f e).appTop (s j) = s i) →
    ∃! x : Γ(X.left, ⊤), ∀ n, (projection X (inclusion D n)).appTop x = s n

section
variable {D} {X Y : Over (tube D).toScheme}

lemma Complete.ext (hc : Complete D X) {x y : Γ(X.left,⊤)}
    (h : ∀ n, (projection X (inclusion D n)).appTop x =
      (projection X (inclusion D n)).appTop y) : x = y := by
  apply (hc (fun n => (projection X (inclusion D n)).appTop y) ?_).unique h (fun _ => rfl)
  intro i j _ f e
  exact DFunLike.congr_fun (congrArg (fun k => (Scheme.Hom.appTop k).hom) (step_proj X f e)) y

lemma Complete.realize (hc : Complete D X) [(tube D).toScheme.IsQuasiAffine]
    [IsAffineHom Y.hom] (a : ∀ n, sourceAt D X n ⟶ Y.left)
    (ha : ∀ n, a n ≫ Y.hom = projection X (inclusion D n) ≫ X.hom)
    (h : ∀ i j : ℕ, i ≤ j → ∀ f : (level D i).toScheme ⟶ (level D j).toScheme,
      ∀ e : f ≫ inclusion D j = inclusion D i, step X f e ≫ a j = a i) :
    ∃ l : X ⟶ Y, ∀ n, projection X (inclusion D n) ≫ l.left = a n := by
  choose r hr using fun x : Γ(Y.left,⊤) =>
    (hc (fun n => (a n).appTop x) (fun i j hij f e =>
      DFunLike.congr_fun (congrArg (fun k => (Scheme.Hom.appTop k).hom) (h i j hij f e)) x)).exists
  let R : Γ(Y.left,⊤) →+* Γ(X.left,⊤) :=
    { toFun := r
      map_one' := hc.ext fun n => (hr 1 n).trans ((map_one (a n).appTop.hom).trans (map_one (projection X (inclusion D n)).appTop.hom).symm)
      map_zero' := hc.ext fun n => (hr 0 n).trans ((map_zero (a n).appTop.hom).trans (map_zero (projection X (inclusion D n)).appTop.hom).symm)
      map_mul' := fun x y => hc.ext fun n => (hr _ n).trans ((map_mul (a n).appTop.hom x y).trans ((congrArg₂ (· * ·) (hr x n).symm (hr y n).symm).trans (map_mul (projection X (inclusion D n)).appTop.hom _ _).symm))
      map_add' := fun x y => hc.ext fun n => (hr _ n).trans ((map_add (a n).appTop.hom x y).trans ((congrArg₂ (· + ·) (hr x n).symm (hr y n).symm).trans (map_add (projection X (inclusion D n)).appTop.hom _ _).symm)) }
  have w : Y.hom.appTop ≫ CommRingCat.ofHom R = X.hom.appTop := by
    ext x
    apply hc.ext
    intro n
    exact (hr (Y.hom.appTop x) n).trans
      (DFunLike.congr_fun (congrArg (fun k => (Scheme.Hom.appTop k).hom) (ha n)) x)
  have H := Scheme.isPullback_toSpecΓ_toSpecΓ Y.hom
  have eq : X.hom ≫ (tube D).toScheme.toSpecΓ =
      (X.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom R)) ≫ Spec.map Y.hom.appTop := by
    rw [Scheme.toSpecΓ_naturality,Category.assoc,← Spec.map_comp,w]
  refine ⟨Over.homMk (H.lift _ _ eq) (H.lift_fst _ _ _),fun n => ?_⟩
  change projection X _ ≫ H.lift _ _ eq = _
  apply H.hom_ext
  · rw [Category.assoc,H.lift_fst,ha]
  · have he : CommRingCat.ofHom R ≫ (projection X (inclusion D n)).appTop = (a n).appTop := by
      ext x
      exact hr x n
    rw [Category.assoc,H.lift_snd,← Category.assoc,Scheme.toSpecΓ_naturality,
      Category.assoc,← Spec.map_comp,he,Scheme.toSpecΓ_naturality]

end

lemma maps_of_complete (X Y : Over (tube D).toScheme) [IsFinite Y.hom] [Etale Y.hom]
    [IsNoetherianRing D] (hc : Complete D X) :
    Function.Bijective (fun f : X ⟶ Y => (baseChange (zero D)).map f) := by
  have : CompactSpace (tube D).toScheme := isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact (tube D : Set (Spec (CommRingCat.of (PowerSeries D)))))
  have : (tube D).toScheme.IsQuasiAffine := Scheme.IsQuasiAffine.of_isImmersion (tube D).ι
  choose z hz hcl hs using zeroFactor D
  let k := fun n => step X (z n) (hz n)
  have ks (n : ℕ) : Surjective (k n) :=
    MorphismProperty.of_isPullback (step_square X (z n) (hz n)).flip (hs n)
  have kc (n : ℕ) : IsClosedImmersion (k n) :=
    MorphismProperty.of_isPullback (step_square X (z n) (hz n)).flip (hcl n)
  have kp (n : ℕ) : k n ≫ projection X (inclusion D n) = projection X (zero D) :=
    step_proj X _ _
  constructor
  · intro f g h
    change (Base.baseChange (zero D)).map f = (Base.baseChange (zero D)).map g at h
    have e : projection X (zero D) ≫ f.left = projection X (zero D) ≫ g.left := by
      rw [← Base.projectionNatural,← Base.projectionNatural,h]
    have eq (n : ℕ) : projection X (inclusion D n) ≫ f.left =
        projection X (inclusion D n) ≫ g.left := by
      apply etaleExt Y.hom (k n)
      · rw [← Category.assoc,kp,← Category.assoc,kp,e]
      · rw [Category.assoc,Category.assoc,Over.w,Over.w]
    have hw : f.left.appTop = g.left.appTop := by
      ext x
      exact hc.ext fun n => DFunLike.congr_fun (congrArg (fun l => (Scheme.Hom.appTop l).hom) (eq n)) x
    apply Over.OverMorphism.ext
    apply (Scheme.isPullback_toSpecΓ_toSpecΓ Y.hom).hom_ext
    · rw [Over.w,Over.w]
    · rw [Scheme.toSpecΓ_naturality,Scheme.toSpecΓ_naturality,hw]
  · intro b
    let l := b.left ≫ projection Y (zero D)
    have hw : l ≫ Y.hom = projection X (zero D) ≫ X.hom := by
      unfold l
      rw [Category.assoc,(Base.baseChangeSquare Y _).w,← Category.assoc,
        show b.left ≫ Base.structureMap Y (zero D) = Base.structureMap X (zero D) from Over.w b,
        (Base.baseChangeSquare X _).w]
    choose a ha hw' using fun n => EtaLiftEtale.liftSquare (k n) Y.hom l
      (projection X (inclusion D n) ≫ X.hom) (by rw [← Category.assoc,kp,hw])
    obtain ⟨m,hm⟩ := hc.realize (Y := Y) a hw' (by
      intro i j _ f e
      apply etaleExt Y.hom (k i)
      · have he : k i ≫ step X f e = k j := by
          apply (cancel_mono (projection X (inclusion D j))).mp
          rw [Category.assoc,step_proj,kp,kp]
        rw [← Category.assoc,he,ha,ha]
      · rw [Category.assoc,hw',hw',step_proj_assoc])
    refine ⟨m,Over.OverMorphism.ext ?_⟩
    apply (Base.baseChangeSquare Y (zero D)).hom_ext
    · rw [show ((baseChange (zero D)).map m).left ≫ Base.projection Y (zero D) = projection X (zero D) ≫ m.left from Base.projectionNatural m _,← kp 0,Category.assoc,hm]
      exact ha 0
    · exact (Over.w _).trans (Over.w b).symm

lemma fromZero_of_maps (h : Specs.GeoVolumeTwo.EtaFormalCover.maps.{u}) :
    Specs.GeoVolumeTwo.EtaFormalCover.fromZero.{u} := by
  intro A _ _ _ hd X _ _
  let F := baseChange (zero A)
  let U := F.obj X
  let Y := (baseChange (project A)).obj U
  have fu : IsFinite U.hom := MorphismProperty.pullback_snd _ _ (show IsFinite X.hom from inferInstance)
  have eu : Etale U.hom := MorphismProperty.pullback_snd _ _ (show Etale X.hom from inferInstance)
  have fy : IsFinite Y.hom := MorphismProperty.pullback_snd _ _ fu
  have ey : Etale Y.hom := MorphismProperty.pullback_snd _ _ eu
  refine ⟨fu,eu,?_⟩
  let e : F.obj Y ≅ F.obj X := (baseChangeComp (zero A) (project A)).symm.app U ≪≫
    (eqToIso (congrArg (fun f => (baseChange f).obj U) (zero_project A))) ≪≫
    (baseChangeId _).app U
  obtain ⟨f,hf⟩ := (h A hd X Y).2 e.inv
  obtain ⟨g,hg⟩ := (h A hd Y X).2 e.hom
  change F.map f = _ at hf
  change F.map g = _ at hg
  refine ⟨⟨f,g,(h A hd X X).1 ?_,(h A hd Y Y).1 ?_⟩⟩
  · change F.map (f ≫ g) = F.map (𝟙 X)
    rw [F.map_comp,hf,hg,e.inv_hom_id,F.map_id]
  · change F.map (g ≫ f) = F.map (𝟙 Y)
    rw [F.map_comp,hf,hg,e.hom_inv_id,F.map_id]

open Scheme.Modules TopologicalSpace
open SchemeFoundations.LineBundles
open private shrink from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.QCoh
open private chartSectionsIso chartTildeIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineModuleOperations
open private chartSectionTensor from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineBaseChangeTensorSections
open Specs.SchemeFoundations.AffineModuleOperations (sectionsOn)
abbrev functions {S : Scheme.{u}} (X : Over S) := (pushforward X.hom).obj (unit X.left)

lemma functionsQC {S : Scheme.{u}} (X : Over S) [IsAffineHom X.hom] :
    (functions X).IsQuasicoherent :=
  SchemeFoundations.AffineMorphismCriterion.affine_pushforward_quasiCoherent X.hom inferInstance

set_option maxHeartbeats 800000
lemma functionsFree {S : Scheme.{u}} [IsLocallyNoetherian S] (X : Over S)
    [IsFinite X.hom] [Etale X.hom] : IsFiniteLocallyFree (functions X) := by
  intro x
  obtain ⟨U,hU,hx,-⟩ := Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens
    (show x ∈ (⊤ : S.Opens) from trivial)
  obtain ⟨p,rfl⟩ : x ∈ Set.range hU.fromSpec := by rwa [hU.range_fromSpec]
  let M := (sectionsOn S U).obj (functions X)
  have : IsNoetherianRing Γ(S,U) := IsLocallyNoetherian.component_noetherian ⟨U,hU⟩
  have hf : Module.Finite Γ(S,U) M := IsFinite.finite_app X.hom U hU
  have hl : Module.Flat Γ(S,U) M := by
    have h := X.hom.flat_appLE hU (hU.preimage X.hom) le_rfl
    rw [Scheme.Hom.appLE_eq_app] at h
    exact h
  have : Module.FinitePresentation Γ(S,U) M := Module.finitePresentation_of_finite _ _
  have hp : Module.Projective Γ(S,U) M := Module.Flat.projective_of_finitePresentation
  let e : tilde M ≅ (functions X).restrict hU.fromSpec :=
    (chartTildeIso hU).app ⟨functions X,functionsQC X⟩
  obtain ⟨W,hw,n,⟨a⟩⟩ := (QCoh.finiteFree _ M).mpr ⟨hf,hp⟩ p
  let j := W.ι ≫ hU.fromSpec
  let V := j.opensRange
  refine ⟨V,⟨⟨p,hw⟩,rfl⟩,n,?_⟩
  apply shrink (i := j) (by rw [Scheme.Opens.range_ι]; exact Set.Subset.rfl)
  exact ⟨(restrictFunctorComp W.ι hU.fromSpec).app (functions X) ≪≫
    (restrictFunctor W.ι).mapIso e.symm ≪≫ a⟩

section
variable {S T : Scheme.{u}} {X : Over S} {Y : Over T} {i : T ⟶ S} {p : Y.left ⟶ X.left}

def restrictFunctions (w : p ≫ X.hom = Y.hom ≫ i) :
    functions X ⟶ (pushforward i).obj (functions Y) :=
  (pushforward X.hom).map (SheafOfModules.unitToPushforwardObjUnit p.toRingCatSheafHom) ≫
    (pushforwardComp p X.hom).hom.app _ ≫ (pushforwardCongr w).hom.app _ ≫
    (pushforwardComp Y.hom i).inv.app _

lemma restrictFunctions_app (w : p ≫ X.hom = Y.hom ≫ i) (U : S.Opens)
    (x : Γ(X.left,X.hom ⁻¹ᵁ U)) :
    (restrictFunctions (X := X) (Y := Y) w).app U x =
      p.appLE _ (Y.hom ⁻¹ᵁ i ⁻¹ᵁ U) (by rw [← Scheme.Hom.comp_preimage,← w,
        Scheme.Hom.comp_preimage]) x := by
  unfold restrictFunctions
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    pushforwardCongr_hom_app_app]
  rfl

def compareFunctions (w : p ≫ X.hom = Y.hom ≫ i) :
    (Scheme.Modules.pullback i).obj (functions X) ⟶ functions Y :=
  ((pullbackPushforwardAdjunction i).homEquiv _ _).symm
    (restrictFunctions (X := X) (Y := Y) w)

lemma compareFunctions_app (w : p ≫ X.hom = Y.hom ≫ i) (U : S.Opens)
    (x : Γ(X.left,X.hom ⁻¹ᵁ U)) :
    (compareFunctions (X := X) (Y := Y) w).app (i ⁻¹ᵁ U)
      (((pullbackPushforwardAdjunction i).unit.app (functions X)).app U x) =
      p.appLE _ (Y.hom ⁻¹ᵁ i ⁻¹ᵁ U) (by rw [← Scheme.Hom.comp_preimage,← w,
        Scheme.Hom.comp_preimage]) x := by
  refine Eq.trans ?_ (restrictFunctions_app (X := X) (Y := Y) w U x)
  exact congrArg (fun a : functions X ⟶ (pushforward i).obj (functions Y) => a.app U x)
    (((pullbackPushforwardAdjunction i).homEquiv _ _).apply_symm_apply
      (restrictFunctions (X := X) (Y := Y) w))

end

open private tensorExt from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.QCoh
open scoped TensorProduct

lemma pushoutBijective {A B R L : CommRingCat.{u}} (a : A ⟶ R) (b : A ⟶ B)
    (c : R ⟶ L) (d : B ⟶ L) (H : IsPushout a b c d) :
    letI : Module A R := a.hom.toModule
    letI : Module B L := d.hom.toModule
    let M := ModuleCat.of A R
    ∀ (N : ModuleCat.{u} B) (e : N ≅ (ModuleCat.extendScalars b.hom).obj M)
      (f : N ⟶ ModuleCat.of B L),
      (∀ x : R, f (e.inv ((ModuleCat.extendRestrictScalarsAdj b.hom).unit.app M x)) = c x) →
      Function.Bijective f := by
  intro M N e f hf
  let : Module B L := d.hom.toModule
  let : Algebra A R := a.hom.toAlgebra
  let : Algebra A B := b.hom.toAlgebra
  let P := CommRingCat.isPushout_tensorProduct A B R
  let E : CommRingCat.of (B ⊗[A] R) ≅ L := P.isoIsPushout _ _ H.flip
  have hr (x : R) : E.hom ((1 : B) ⊗ₜ[A] x) = c x :=
    congrArg (fun k : R ⟶ L => k x) (IsPushout.inr_isoIsPushout_hom _ _ P H.flip)
  have hl (y : B) : E.hom (y ⊗ₜ[A] (1 : R)) = d y :=
    congrArg (fun k : B ⟶ L => k y) (IsPushout.inl_isoIsPushout_hom _ _ P H.flip)
  let t : (B ⊗[A] R) ≃ₗ[B] N := (tensorExt M B).trans e.symm.toLinearEquiv
  have eq : (fun z => f (t z)) = (fun z : B ⊗[A] R => E.hom z) := by
    funext z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy =>
      exact (congrArg f (t.map_add x y)).trans ((f.hom.map_add _ _).trans
        ((congrArg₂ (· + ·) hx hy).trans (E.hom.hom.map_add x y).symm))
    | tmul y x =>
      have hx : f (t ((1 : B) ⊗ₜ[A] x)) = c x := hf x
      have he : y ⊗ₜ[A] x = y • ((1 : B) ⊗ₜ[A] x) := by
        rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
      calc
        _ = d y * c x := by
          rw [he, t.map_smul]
          exact (f.hom.map_smul y _).trans (congrArg (fun v : L => d y * v) hx)
        _ = _ := by
          rw [← hl,← hr,← map_mul, Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  exact (Function.Bijective.of_comp_iff _ t.bijective).mp
    (show Function.Bijective (fun z => f (t z)) by rw [eq]; exact E.commRingCatIsoToRingEquiv.bijective)

lemma compareIso {S T : Scheme.{u}} {X : Over S} {Y : Over T} {i : T ⟶ S} {p : Y.left ⟶ X.left}
    [IsAffineHom X.hom] [IsClosedImmersion i] (H : IsPullback p Y.hom X.hom i) :
    IsIso (compareFunctions (X := X) (Y := Y) H.w) := by
  let F := (Scheme.Modules.pullback i).obj (functions X)
  let G := functions Y
  let k : F ⟶ G := compareFunctions (X := X) (Y := Y) H.w
  have hb : Opens.IsBasis (Set.range (fun U : S.affineOpens => i ⁻¹ᵁ U.val)) := by
    convert S.isBasis_affineOpens.of_isInducing i.isClosedEmbedding.isInducing using 1
    ext V
    simp only [Set.mem_range,Subtype.exists,Set.mem_ofPred_eq]
    constructor <;> rintro ⟨U,h,rfl⟩ <;> exact ⟨U,h,rfl⟩
  let F' : TopCat.Sheaf AddCommGrpCat T := ⟨F.presheaf,F.isSheaf⟩
  let G' : TopCat.Sheaf AddCommGrpCat T := ⟨G.presheaf,G.isSheaf⟩
  let k' : F' ⟶ G' := ⟨k.mapPresheaf⟩
  have hk : IsIso k' := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis hb
    rintro ⟨U,hU⟩
    change IsIso (k.app (i ⁻¹ᵁ U))
    rw [ConcreteCategory.isIso_iff_bijective]
    have h := RelSpec.tensor H inferInstance hU (hU.preimage i) le_rfl
    rw [Scheme.Hom.appLE_eq_app] at h
    obtain ⟨e,he⟩ := chartSectionTensor i hU (functions X) (functionsQC X)
    refine pushoutBijective _ _ _ _ h _ e ((sectionsOn T (i ⁻¹ᵁ U)).map k) ?_
    intro x
    have hx := (congrArg (fun z => e.inv z) (he x).symm).trans (Iso.hom_inv_id_apply e _)
    exact (congrArg (fun z => ((sectionsOn T (i ⁻¹ᵁ U)).map k) z) hx).trans
      (compareFunctions_app (X := X) (Y := Y) H.w U x)
  have : IsIso ((Scheme.Modules.toPresheaf T).map k) :=
    inferInstanceAs (IsIso ((TopCat.Sheaf.forget AddCommGrpCat T).map k'))
  exact isIso_of_reflects_iso k (Scheme.Modules.toPresheaf T)

lemma restrictTop {S T : Scheme.{u}} {X : Over S} {Y : Over T} {i : T ⟶ S} {p : Y.left ⟶ X.left}
    (w : p ≫ X.hom = Y.hom ≫ i) (x : Γ(X.left,⊤)) :
    (restrictFunctions (X := X) (Y := Y) w).app ⊤ x = p.appTop x := by
  refine (restrictFunctions_app (X := X) (Y := Y) w ⊤ x).trans ?_
  simp [Scheme.Hom.appLE,Scheme.Hom.appTop]

lemma compareTop {S T : Scheme.{u}} {X : Over S} {Y : Over T} {i : T ⟶ S} {p : Y.left ⟶ X.left}
    (w : p ≫ X.hom = Y.hom ≫ i) (x : Γ(X.left,⊤)) :
    (compareFunctions (X := X) (Y := Y) w).app ⊤ (pullSection i (functions X) x) =
      p.appTop x := by
  refine (compareFunctions_app (X := X) (Y := Y) w ⊤ x).trans ?_
  simp [Scheme.Hom.appLE,Scheme.Hom.appTop]

open private open_ext from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaPuncturedSections

lemma pull_ext {S T : Scheme.{u}} {R : CommRingCat.{u}} [IsNoetherianRing R]
    (j : S ⟶ Spec R) [IsOpenImmersion j] (i : T ⟶ S) {M : S.Modules} (hM : M.IsQuasicoherent)
    {N : T.Modules} {f g : (Scheme.Modules.pullback i).obj M ⟶ N}
    (he : ∀ x : global M, f.app ⊤ (pullSection i M x) = g.app ⊤ (pullSection i M x)) : f = g := by
  apply ((pullbackPushforwardAdjunction i).homEquiv _ _).injective
  exact open_ext j hM he

lemma transition_ext {S T U : Scheme.{u}} {R : CommRingCat.{u}} [IsNoetherianRing R]
    (j : S ⟶ Spec R) [IsOpenImmersion j] (f : T ⟶ U) (g : U ⟶ S) (k : T ⟶ S)
    (e : f ≫ g = k) {M : S.Modules} (hM : M.IsQuasicoherent)
    {N : T.Modules} {P : U.Modules}
    (a : (Scheme.Modules.pullback k).obj M ⟶ N)
    (b : (Scheme.Modules.pullback g).obj M ⟶ P)
    (c : P ⟶ (pushforward f).obj N)
    (he : ∀ x : global M, a.app ⊤ (pullSection k M x) =
       c.app ⊤ (b.app ⊤ (pullSection g M x))) (x : global ((Scheme.Modules.pullback g).obj M)) :
    a.app ⊤ (transition f g k e M x) = c.app ⊤ (b.app ⊤ x) := by
  let Q := (Scheme.Modules.pullback g).obj M
  let t := pullbackComp f g ≪≫ pullbackCongr e
  let l : Q ⟶ (pushforward f).obj N :=
    (pullbackPushforwardAdjunction f).unit.app Q ≫ (pushforward f).map (t.hom.app M ≫ a)
  have h : l = b ≫ c := by
    apply pull_ext j g hM
    intro y
    exact (congrArg (fun s => a.app ⊤ s) (transition_pull f g k e M y)).trans (he y)
  exact congrArg (fun m : Q ⟶ (pushforward f).obj N => m.app ⊤ x) h

lemma compare_transition {S T U : Scheme.{u}} {R : CommRingCat.{u}} [IsNoetherianRing R]
    (j : S ⟶ Spec R) [IsOpenImmersion j] (X : Over S) [IsAffineHom X.hom]
    (f : T ⟶ U) (g : U ⟶ S) (k : T ⟶ S) (e : f ≫ g = k)
    (x : global ((Scheme.Modules.pullback g).obj (functions X))) :
    (compareFunctions (X := X) (Y := (baseChange k).obj X) (Base.baseChangeSquare X k).w).app ⊤
      (transition f g k e (functions X) x) =
    (step X f e).appTop
      ((compareFunctions (X := X) (Y := (baseChange g).obj X) (Base.baseChangeSquare X g).w).app ⊤ x) := by
  let A := (baseChange k).obj X
  let B := (baseChange g).obj X
  let a := compareFunctions (X := X) (Y := A) (Base.baseChangeSquare X k).w
  let b := compareFunctions (X := X) (Y := B) (Base.baseChangeSquare X g).w
  let c := restrictFunctions (X := B) (Y := A) (i := f) (p := step X f e) (step_square X f e).w
  have hc (z : Γ(B.left,⊤)) : c.app ⊤ z = (step X f e).appTop z :=
    restrictTop (X := B) (Y := A) (i := f) (p := step X f e) (step_square X f e).w z
  have he (y : global (functions X)) :
      a.app ⊤ (pullSection k (functions X) y) =
        c.app ⊤ (b.app ⊤ (pullSection g (functions X) y)) := by
    have ha := compareTop (X := X) (Y := A) (Base.baseChangeSquare X k).w y
    have hb := compareTop (X := X) (Y := B) (Base.baseChangeSquare X g).w y
    have hw : (projection X k).appTop y = (step X f e).appTop ((projection X g).appTop y) :=
      (DFunLike.congr_fun (congrArg (fun m => (Scheme.Hom.appTop m).hom) (step_proj X f e)) y).symm
    exact ha.trans (hw.trans ((hc _).symm.trans (congrArg (fun z => c.app ⊤ z) hb.symm)))
  exact (transition_ext j f g k e (functionsQC X) a b c he x).trans (hc _)
section
variable {D} (X : Over (tube D).toScheme) [IsFinite X.hom]

def levelCompare (n : ℕ) :
    (Scheme.Modules.pullback (inclusion D n)).obj (functions X) ⟶
      functions ((baseChange (inclusion D n)).obj X) :=
  compareFunctions (X := X) (Y := (baseChange (inclusion D n)).obj X)
    (Base.baseChangeSquare X (inclusion D n)).w

instance levelCompareIso (n : ℕ) : IsIso (levelCompare X n) :=
  compareIso (X := X) (Y := (baseChange (inclusion D n)).obj X)
    (Base.baseChangeSquare X (inclusion D n))

def levelEquiv (n : ℕ) :
    global ((Scheme.Modules.pullback (inclusion D n)).obj (functions X)) ≃ Γ(sourceAt D X n,⊤) :=
  globalEquiv (asIso (levelCompare X n))

lemma levelEquiv_pull (n : ℕ) (x : Γ(X.left,⊤)) :
    levelEquiv X n (pullSection (inclusion D n) (functions X) x) =
      (projection X (inclusion D n)).appTop x :=
  compareTop (X := X) (Y := (baseChange (inclusion D n)).obj X)
    (Base.baseChangeSquare X (inclusion D n)).w x

variable [IsNoetherianRing D]

lemma levelEquiv_transition {i j : ℕ} (f : (level D i).toScheme ⟶ (level D j).toScheme)
    (e : f ≫ inclusion D j = inclusion D i)
    (x : global ((Scheme.Modules.pullback (inclusion D j)).obj (functions X))) :
    levelEquiv X i (transition f _ _ e (functions X) x) =
      (step X f e).appTop (levelEquiv X j x) := by
  exact compare_transition (tube D).ι X f _ _ e x
lemma complete [Etale X.hom] (hd : 2 ≤ Depth.depth D D) : Complete D X := by
  intro s hs
  let y := fun n => (levelEquiv X n).symm (s n)
  have hy : compatible D (functions X) y := by
    intro i j hij f e
    apply (levelEquiv X i).injective
    rw [levelEquiv_transition]
    simp only [y,Equiv.apply_symm_apply,hs i j hij f e]
  obtain ⟨x,hx,hu⟩ := ((comparison D hd).2 _ (functionsFree X)).2 y hy
  refine ⟨x,fun n => (levelEquiv_pull X n x).symm.trans ?_,fun z hz => hu z ?_⟩
  · exact (levelEquiv X n).eq_symm_apply.mp (hx n)
  · intro n
    exact (levelEquiv X n).eq_symm_apply.mpr ((levelEquiv_pull X n z).trans (hz n))
end

theorem maps : Specs.GeoVolumeTwo.EtaFormalCover.maps.{u} := by
  intro A _ _ _ hd X Y _ _ _ _
  exact maps_of_complete A X Y (complete X hd)

theorem fromZero : Specs.GeoVolumeTwo.EtaFormalCover.fromZero.{u} :=
  fromZero_of_maps maps

end GeoVolumeTwo.EtaFormalCover
