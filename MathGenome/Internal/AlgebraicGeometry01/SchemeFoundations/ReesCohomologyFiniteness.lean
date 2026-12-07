import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperCohomologyFiniteness
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineCoverCohomology
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineAcyclicity
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AcyclicPushforwardCohomology
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineBaseChangeTensorSections
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineBaseChangeGeneratorEpi
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PolynomialTensorSheafCoproduct
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.Algebra.Category.ModuleCat.Products
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.OrdinaryHomologyAxioms
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ReesCohomologyFiniteness
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Homology.Linear
import Mathlib.AlgebraicGeometry.Morphisms.Affine

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry DirectSum

universe u

namespace SchemeFoundations.ReesCohomologyFiniteness

open Specs.SchemeFoundations.ReesCohomologyFiniteness
open Specs.SchemeFoundations.DerivedSchemeSections
open _root_.SchemeFoundations.DerivedSchemeSections
open Specs.SchemeFoundations.AcyclicPushforwardCohomology

variable {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A) (I : Ideal A)
  (F : X.Modules)

private lemma baseMul_app (a : A) (U : X.Opens) (x : Γ(F, U)) :
    (baseMul f F a).app U x = baseSection f U a • x := rfl

private lemma baseMul_comp (a b : A) :
    baseMul f F a ≫ baseMul f F b = baseMul f F (b * a) := by
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  simp only [Scheme.Modules.Hom.comp_app, AddCommGrpCat.comp_apply, baseMul_app]
  rw [map_mul, mul_smul]

private lemma baseMul_one : baseMul f F 1 = 𝟙 F := by
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  simp only [baseMul_app, map_one, one_smul, Scheme.Modules.Hom.id_app,
    AddCommGrpCat.id_apply]

private def powerActionShift (r m : ℕ) (a : (I ^ r : Ideal A)) :
    (∐ fun _ : (I ^ m : Ideal A) => F) ⟶ (∐ fun _ : (I ^ (r + m) : Ideal A) => F) :=
  Sigma.desc fun b => Sigma.ι (fun _ : (I ^ (r + m) : Ideal A) => F) (⟨a.1 * b.1, by
    rw [pow_add]
    exact Ideal.mul_mem_mul a.2 b.2⟩ : (I ^ (r + m) : Ideal A))

private theorem powerActionShift_comm (r m : ℕ) (a : (I ^ r : Ideal A)) :
    powerActionShift I F r m a ≫ powerAction f I F (r + m) =
      powerAction f I F m ≫ baseMul f F a.1 := by
  apply Sigma.hom_ext
  intro b
  dsimp [powerActionShift, powerAction]
  simp only [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, baseMul_comp]

private lemma baseMul_naturality {M N : X.Modules} (g : M ⟶ N) (a : A) :
    g ≫ baseMul f N a = baseMul f M a ≫ g := by
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  simp only [Scheme.Modules.Hom.comp_app, AddCommGrpCat.comp_apply, baseMul_app,
    Scheme.Modules.Hom.app_smul]

/-- The scalar map on derived sections has the section-ring scalar action. -/
private lemma cohomology_baseMul (U : X.Opens) (q : ℕ) (a : A) :
    (cohomologyValue U q).map (baseMul f F a) =
      baseSection f U a • 𝟙 ((cohomologyValue U q).obj F) := by
  let P : InjectiveResolution F := injectiveResolution F
  let t : P.cocomplex ⟶ P.cocomplex :=
    { f := fun n => baseMul f (P.cocomplex.X n) a
      comm' := fun i j _ => (baseMul_naturality f (P.cocomplex.d i j) a).symm }
  have ht : P.ι ≫ t = (CochainComplex.single₀ X.Modules).map (baseMul f F a) ≫ P.ι := by
    apply HomologicalComplex.hom_ext
    intro n
    cases n with
    | zero =>
      rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero]
      change P.ι.f 0 ≫ baseMul f (P.cocomplex.X 0) a = baseMul f F a ≫ P.ι.f 0
      exact baseMul_naturality f (show F ⟶ P.cocomplex.X 0 from P.ι.f 0) a
    | succ n => exact
        (HomologicalComplex.isZero_single_obj_X (.up ℕ) 0 F (n + 1) (by omega)).eq_of_src _ _
  let K := ((sections U).mapHomologicalComplex (.up ℕ)).obj P.cocomplex
  let d : K ⟶ K := ((sections U).mapHomologicalComplex (.up ℕ)).map t
  have hd (n : ℕ) : d.f n = baseSection f U a • 𝟙 (K.X n) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  have hc : HomologicalComplex.cyclesMap d q = baseSection f U a • 𝟙 (K.cycles q) := by
    rw [← cancel_mono (K.iCycles q), HomologicalComplex.cyclesMap_i, hd,
      Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
  have hh : HomologicalComplex.homologyMap d q = baseSection f U a • 𝟙 (K.homology q) := by
    rw [← cancel_epi (K.homologyπ q), HomologicalComplex.homologyπ_naturality, hc,
      Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
  change ((sections U).rightDerived q).map (baseMul f F a) = _
  rw [Functor.rightDerived_map_eq (sections U) q _ t ht]
  let e : (cohomologyValue U q).obj F ≅ K.homology q := P.isoRightDerivedObj (sections U) q
  change e.hom ≫ HomologicalComplex.homologyMap d q ≫ e.inv = _
  rw [hh, Linear.smul_comp, Category.id_comp, Linear.comp_smul, Iso.hom_inv_id]

/-- Multiplication by a degree-r coefficient maps the mth ideal-power image
to the (r + m)th image. -/
def powerMultiplication : Multiplication f I F where
  map r m a := image.map (Arrow.homMk' _ _ (powerActionShift_comm f I F r m a))
  factors r m a := image.map_homMk'_ι (powerActionShift_comm f I F r m a)

theorem multiplication : multiplicationType.{u} :=
  fun f I F => ⟨powerMultiplication f I F⟩

/-- In degree zero the image is the entire sheaf. -/
instance powerZero_isIso : IsIso (powerι f I F 0) := by
  have h : Sigma.ι (fun _ : (I ^ 0 : Ideal A) => F) ⟨1, by simp⟩ ≫
      factorThruImage (powerAction f I F 0) ≫ powerι f I F 0 = 𝟙 F := by
    rw [image.fac]
    simp [powerAction, baseMul_one]
  let j : F ⟶ power f I F 0 :=
    Sigma.ι (fun _ : (I ^ 0 : Ideal A) => F) ⟨1, by simp⟩ ≫
      factorThruImage (powerAction f I F 0)
  have hj : j ≫ powerι f I F 0 = 𝟙 F := by simpa only [j, Category.assoc] using h
  let : Epi (powerι f I F 0) := epi_of_epi_fac hj
  exact isIso_of_mono_of_epi _

private theorem reesAlgebra_generated_by (s : Finset A) (hs : Ideal.span (s : Set A) = I) :
    Algebra.adjoin A (Polynomial.monomial 1 '' (s : Set A)) = reesAlgebra I := by
  rw [← adjoin_monomial_eq_reesAlgebra, ← hs]
  rw [Submodule.map_span, Algebra.adjoin_span]

private instance projection_isAffine : IsAffineHom (projection f I) := by
  let : MorphismProperty.IsStableUnderBaseChange (@IsAffineHom.{u}) :=
    isAffineHom_isStableUnderBaseChange
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @IsAffineHom.{u}) (IsPullback.of_hasPullback f (Spec.map (ringMap I))).flip inferInstance


private abbrev polynomialBase (A : CommRingCat.{u}) : CommRingCat.{u} :=
  CommRingCat.of (Polynomial A)

private def polynomialBaseMap (A : CommRingCat.{u}) :
    A ⟶ polynomialBase A := CommRingCat.ofHom Polynomial.C

private def reesInclusion (I : Ideal A) : ring I ⟶ polynomialBase A :=
  CommRingCat.ofHom (reesAlgebra I).val.toRingHom

private abbrev polynomialChange : Scheme.{u} :=
  pullback f (Spec.map (polynomialBaseMap A))

private abbrev polynomialStructure : polynomialChange f ⟶ Spec (polynomialBase A) :=
  pullback.snd f (Spec.map (polynomialBaseMap A))

private abbrev polynomialProjection : polynomialChange f ⟶ X :=
  pullback.fst f (Spec.map (polynomialBaseMap A))

private lemma polynomialBaseMap_comp :
    ringMap I ≫ reesInclusion I = polynomialBaseMap A := rfl

private def polynomialToRees : polynomialChange f ⟶ baseChange f I :=
  pullback.lift (polynomialProjection f)
    (polynomialStructure f ≫ Spec.map (reesInclusion I)) (by
      rw [Category.assoc, ← Spec.map_comp, polynomialBaseMap_comp]
      exact pullback.condition)

@[reassoc (attr := simp)]
private lemma polynomialToRees_projection :
    polynomialToRees f I ≫ projection f I = polynomialProjection f :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
private lemma polynomialToRees_structure :
    polynomialToRees f I ≫ structureMap f I =
      polynomialStructure f ≫ Spec.map (reesInclusion I) :=
  pullback.lift_snd _ _ _

private lemma polynomialToRees_isPullback :
    IsPullback (polynomialToRees f I) (polynomialStructure f)
      (structureMap f I) (Spec.map (reesInclusion I)) := by
  apply IsPullback.of_right (h₁₂ := projection f I) (h₂₂ := Spec.map (ringMap I))
  · rw [polynomialToRees_projection, ← Spec.map_comp, polynomialBaseMap_comp]
    exact IsPullback.of_hasPullback _ _
  · exact polynomialToRees_structure f I
  · exact IsPullback.of_hasPullback f (Spec.map (ringMap I))

private def polynomialImageMap :
    (Scheme.Modules.pullback (projection f I)).obj F ⟶
      (Scheme.Modules.pushforward (polynomialToRees f I)).obj
        ((Scheme.Modules.pullback (polynomialToRees f I)).obj
          ((Scheme.Modules.pullback (projection f I)).obj F)) :=
  (Scheme.Modules.pullbackPushforwardAdjunction (polynomialToRees f I)).unit.app
    ((Scheme.Modules.pullback (projection f I)).obj F)

/-- The Rees quotient is the image of the adjunction map from the pulled
back sheaf on the Rees base to its polynomial extension. -/
private abbrev polynomialImage : (baseChange f I).Modules := image (polynomialImageMap f I F)


open Specs.SchemeFoundations.AffineModuleOperations
open Specs.SchemeFoundations.CoherentModules (IsCoherent)
open SchemeFoundations.CoherentModules (coherent_iff_finite_affine_sections)

open private coherent_isQuasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
open private restrict_preservesFiniteLimits coherent_of_affine_quasicoherent_mono
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RankOneDevissage

private theorem tilde_preservesFiniteLimits (R : CommRingCat.{u}) :
    PreservesFiniteLimits (tilde.functor R) := by
  let H := inclusion R
  let F := (affineEquivalence R).functor
  have h := SchemeFoundations.AffineModuleOperations.affine_exact R
  let : PreservesFiniteLimits F := h.2.2.1
  let : PreservesFiniteLimits H := h.2.2.2.2.2.2.1
  change PreservesFiniteLimits (Specs.SchemeFoundations.AssociatedAffineSheaves.moduleFunctor R)
  rw [← h.1]
  exact comp_preservesFiniteLimits F H

private def affineImageIso {R : CommRingCat.{u}} {M N : (Spec R).Modules}
    (g : M ⟶ N) [M.IsQuasicoherent] [N.IsQuasicoherent] :
    tilde (image (moduleSpecΓFunctor.map g)) ≅ image g := by
  let a := tilde.adjunction (R := R)
  let L := tilde.functor R
  let k := moduleSpecΓFunctor.map g
  letI : PreservesFiniteLimits L := tilde_preservesFiniteLimits R
  have hM : IsIso M.fromTildeΓ := (isQuasicoherent_iff_isIso_fromTildeΓ M).1 ‹_›
  have hN : IsIso N.fromTildeΓ := (isQuasicoherent_iff_isIso_fromTildeΓ N).1 ‹_›
  let e : Arrow.mk (L.map k) ≅ Arrow.mk g :=
    Arrow.isoMk (@asIso _ _ _ _ _ hM) (@asIso _ _ _ _ _ hN) (a.counit.naturality g).symm
  exact (PreservesImage.iso L k).symm ≪≫ im.mapIso e

private theorem affineImageQuasicoherent {R : CommRingCat.{u}} {M N : (Spec R).Modules}
    (g : M ⟶ N) [M.IsQuasicoherent] [N.IsQuasicoherent] :
    (image g).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso (affineImageIso g)
    (inferInstanceAs (tilde (image (moduleSpecΓFunctor.map g))).IsQuasicoherent)

set_option backward.isDefEq.respectTransparency false in
private theorem affineCoproductQuasicoherent {R : CommRingCat.{u}} {J : Type u}
    (M : J → (Spec R).Modules) (hM : ∀ j, (M j).IsQuasicoherent) :
    (∐ M).IsQuasicoherent := by
  let L := tilde.functor R
  have hM' (j : Discrete J) : L.essImage ((Discrete.functor M).obj j) := by
    let h := (isQuasicoherent_iff_isIso_fromTildeΓ (M j.as)).1 (hM j.as)
    exact ⟨_, ⟨@asIso _ _ _ _ _ h⟩⟩
  obtain ⟨Q, ⟨e⟩⟩ := L.essImage.prop_colimit (Discrete.functor M) hM'
  exact (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso e
    (inferInstanceAs (tilde Q).IsQuasicoherent)

set_option backward.isDefEq.respectTransparency false in
theorem powerCoherent {A : CommRingCat.{u}} {X : Scheme.{u}} [IsLocallyNoetherian X]
    (f : X ⟶ Spec A) (I : Ideal A) (F : X.Modules) (hF : IsCoherent F) (m : ℕ) :
    IsCoherent (power f I F m) := by
  apply coherent_of_affine_quasicoherent_mono coherent_iff_finite_affine_sections
    (powerι f I F m) hF
  intro U hU
  let R := chart hU
  let D : (I ^ m : Ideal A) → X.Modules := fun _ => F
  let g := powerAction f I F m
  let : PreservesFiniteLimits R := restrict_preservesFiniteLimits hU.fromSpec
  let : F.IsQuasicoherent := coherent_isQuasicoherent hF
  have hQC : (∐ fun _ : (I ^ m : Ideal A) => R.obj F).IsQuasicoherent :=
    affineCoproductQuasicoherent _ (fun _ => inferInstance)
  let e := PreservesCoproduct.iso R D
  let : (R.obj (∐ D)).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (Spec Γ(X,U)).ringCatSheaf).prop_of_iso e.symm hQC
  exact (SheafOfModules.isQuasicoherent (Spec Γ(X,U)).ringCatSheaf).prop_of_iso
    (PreservesImage.iso R g) (affineImageQuasicoherent (R.map g))

private def piCoproduct {R : Type u} [CommRing R] {J : Type} {K : Type u} [Fintype K]
    (M : J → K → ModuleCat.{u} R) (N : K → ModuleCat.{u} R)
    (ι : ∀ j k, M j k ⟶ N k) (h : ∀ k, IsColimit (Cofan.mk (N k) fun j => ι j k)) :
    IsColimit (Cofan.mk (ModuleCat.of R (∀ k, N k))
      (fun j => ModuleCat.ofHom (LinearMap.pi fun k => (ι j k).hom.comp (LinearMap.proj k)))) := by
  classical
  let P := fun j => ModuleCat.of R (∀ k, M j k)
  let N' := ModuleCat.of R (∀ k, N k)
  let v (j : J) : P j ⟶ N' :=
    ModuleCat.ofHom (LinearMap.pi fun k => (ι j k).hom.comp (LinearMap.proj k))
  let S := DirectSum J (fun j => P j)
  let E (k : K) : (⨁ j, M j k) ≃ₗ[R] N k :=
    ((ModuleCat.coproductCoconeIsColimit (fun j => M j k)).coconePointUniqueUpToIso (h k)).toLinearEquiv
  have hE (j : J) (k : K) (x : M j k) :
      E k (DirectSum.lof R J (fun j => M j k) j x) = ι j k x := by
    have hk := (ModuleCat.coproductCoconeIsColimit (fun j => M j k)).comp_coconePointUniqueUpToIso_hom
      (h k) ⟨j⟩
    exact congrArg (fun t : M j k ⟶ N k => t x) hk
  let F : S →ₗ[R] N' := DirectSum.toModule R J _ (fun j => (v j).hom)
  let proj (k : K) : S →ₗ[R] (⨁ j, M j k) := DirectSum.lmap (fun j => LinearMap.proj k)
  have hproj (k : K) : (E k).toLinearMap.comp (proj k) = (LinearMap.proj k).comp F := by
    apply DirectSum.linearMap_ext
    intro j
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, proj, DirectSum.lmap_lof, F, DirectSum.toModule_lof]
    exact hE j k (x k)
  have hf (x : S) (k : K) : E k (proj k x) = F x k :=
    DFunLike.congr_fun (hproj k) x
  have hinj : Function.Injective F := by
    intro x y hxy
    ext j k
    have hh := (E k).injective ((hf x k).trans ((congrFun hxy k).trans (hf y k).symm))
    exact congrArg (fun z : ⨁ j, M j k => z j) hh
  have hsurj : Function.Surjective F := by
    intro y
    let z (k : K) : ⨁ j, M j k := (E k).symm (y k)
    let s := Finset.univ.biUnion (fun k => (z k).support)
    let x : S := DFinsupp.mk s (fun j k => z k j)
    have hx (k : K) : proj k x = z k := by
      ext j
      change x j k = z k j
      by_cases hj : j ∈ s
      · simp [x, DFinsupp.mk_of_mem hj]
      · rw [show x j = 0 by exact DFinsupp.mk_of_notMem hj]
        exact (DFinsupp.notMem_support_iff.mp (fun hmem => hj
          (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hmem⟩))).symm
    refine ⟨x, funext fun k => ?_⟩
    rw [← hf, hx, LinearEquiv.apply_symm_apply]
  let e : ModuleCat.of R S ≅ N' := (LinearEquiv.ofBijective F ⟨hinj, hsurj⟩).toModuleIso
  refine (ModuleCat.coproductCoconeIsColimit P).ofIsoColimit (Cofan.ext e ?_)
  intro j
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change F (DirectSum.lof R J (fun j => P j) j x) = v j x
  exact DirectSum.toModule_lof R (φ := fun j => (v j).hom) j x


open LinearAlgebraicGroups.Specs.OrderedCechComparison (localSections tupleOpen)
open Specs.SchemeFoundations.AffineCoverCohomology
open Specs.SchemeFoundations.DerivedSchemeSections

private def affineCoproductBaseSections {A : CommRingCat.{u}} {X : Scheme.{u}}
    (f : X ⟶ Spec A) {J : Type} {U : X.Opens} (hU : IsAffineOpen U)
    {M : J → X.Modules} {N : X.Modules} (ι : ∀ j, M j ⟶ N)
    (hι : IsColimit (Cofan.mk N ι)) (hM : ∀ j, (M j).IsQuasicoherent) :
    IsColimit (Cofan.mk (localSections (X := Over.mk f) N U)
      (fun j => (LinearAlgebraicGroups.Specs.OrderedCechComparison.coefficientPresheafMap
        (X := Over.mk f) (ι j)).app (op U))) := by
  have h₁ := SchemeFoundations.PolynomialTensorSheafCoproduct.affineCoproductSections hU ι hι hM
  let B := ModuleCat.restrictScalars
    (LinearAlgebraicGroups.Specs.OrderedCechComparison.groundRingHomOpen (Over.mk f) U)
  exact isColimitCofanMkObjOfIsColimit B _ _ h₁

set_option backward.isDefEq.respectTransparency false in
private def cechCoproduct {A : CommRingCat.{u}} {X : Scheme.{u}}
    (f : X ⟶ Spec A) {K : Type u} {J : Type} [LinearOrder K] [Fintype K] (U : K → X.Opens)
    (hU : AffineIntersections U) {M : J → X.Modules} {N : X.Modules}
    (ι : ∀ j, M j ⟶ N) (hι : IsColimit (Cofan.mk N ι)) (hM : ∀ j, (M j).IsQuasicoherent) :
    IsColimit (Cofan.mk ((orderedCechValue f U).obj N)
      (fun j => (orderedCechValue f U).map (ι j))) := by
  let K' := orderedCechValue f U
  let c := Cofan.mk (K'.obj N) (fun j => K'.map (ι j))
  apply HomologicalComplex.isColimitOfEval _ c
  intro n
  classical
  let T := Fin (n + 1) ↪o K
  letI : Finite T := Finite.of_injective (fun e : T => (e : Fin (n + 1) → K))
    DFunLike.coe_injective
  letI : Fintype T := Fintype.ofFinite T
  apply (isColimitMapCoconeCofanMkEquiv
    (HomologicalComplex.eval (ModuleCat A) (.up ℕ) n)
    (fun j => K'.obj (M j)) (fun j => K'.map (ι j))).symm.toFun
  exact piCoproduct
    (fun j (e : T) => localSections (X := Over.mk f) (M j) (tupleOpen U e))
    (fun (e : T) => localSections (X := Over.mk f) N (tupleOpen U e))
    (fun j e => (LinearAlgebraicGroups.Specs.OrderedCechComparison.coefficientPresheafMap
      (X := Over.mk f) (ι j)).app (op (tupleOpen U e)))
    (fun e => affineCoproductBaseSections f (hU n e) ι hι hM)

set_option backward.isDefEq.respectTransparency false in
private def cohomologyCoproductOfAffineCover {A : CommRingCat.{u}} {X : Scheme.{u}}
    (f : X ⟶ Spec A) {K : Type u} {J : Type} [LinearOrder K] [Fintype K] (U : K → X.Opens)
    (hcover : (⨆ i, U i) = ⊤) (hU : AffineIntersections U)
    {M : J → X.Modules} {N : X.Modules} (ι : ∀ j, M j ⟶ N)
    (hι : IsColimit (Cofan.mk N ι)) (hM : ∀ j, (M j).IsQuasicoherent)
    (hN : N.IsQuasicoherent) (q : ℕ) :
    IsColimit (Cofan.mk ((baseCohomologyValue f ⊤ q).obj N)
      (fun j => (baseCohomologyValue f ⊤ q).map (ι j))) := by
  let L := orderedCechValue f U ⋙ HomologicalComplex.homologyFunctor
    (ModuleCat A) (ComplexShape.up ℕ) q
  let b := SchemeFoundations.AffineCoverCohomology.affineCoverComparison f U hcover hU
  let e := b.choose
  let D := Discrete.functor (fun j => ((baseCohomologyValue f ⊤ q).obj (M j)))
  let c₁ : Cocone D := Cofan.mk _ (fun j => (baseCohomologyValue f ⊤ q).map (ι j))
  let c₂ := Cofan.mk (L.obj N) (fun j => L.map (ι j))
  letI := P202.OrdinaryHomologyAxioms.moduleExactCoproducts (I := J) A
  have hC : IsColimit c₂ := (isColimitMapCoconeCofanMkEquiv
    (HomologicalComplex.homologyFunctor (ModuleCat A) (.up ℕ) q)
    (fun j => (orderedCechValue f U).obj (M j))
    (fun j => (orderedCechValue f U).map (ι j))).toFun
    (P202.OrdinaryHomologyAxioms.complexHomologyIsColimit _ _
      (cechCoproduct f U hU ι hι hM) q)
  let iso : D ≅ Discrete.functor (fun j => L.obj (M j)) :=
    Discrete.natIso fun j => e (M j.as) (hM j.as) q
  exact (IsColimit.equivOfNatIsoOfIso iso c₁ c₂
    (Cocone.ext (e N hN q) (fun ⟨j⟩ => by
      change (e (M j) (hM j) q).inv ≫ (baseCohomologyValue f ⊤ q).map (ι j) ≫
        (e N hN q).hom = L.map (ι j)
      rw [b.choose_spec.1 (hM j) hN (ι j) q]
      simp [L]))).symm hC


open SchemeFoundations.AffineAcyclicity (affinePushforwardAcyclicity)
open SchemeFoundations.AcyclicPushforwardCohomology (leray)
open SchemeFoundations.ProperCohomologyFiniteness (affineFiniteness)

variable {f I F}

/-- Affine pushforward takes quasicoherent modules to quasicoherent modules
by the scalar restriction description on every affine chart. -/
private theorem affinePushforwardQuasicoherent {Y Z : Scheme.{u}} (p : Y ⟶ Z)
    [IsAffineHom p] (G : Y.Modules) (hG : G.IsQuasicoherent) :
    ((Scheme.Modules.pushforward p).obj G).IsQuasicoherent := by
  apply (SchemeFoundations.QuasiCoherentAffineTest.module_affine_test Z _).2.mpr
  intro U hU
  let Q : (SheafOfModules.isQuasicoherent Y.ringCatSheaf).FullSubcategory := ⟨G, hG⟩
  let e := ((SchemeFoundations.AffineModuleOperations.affine_chart_formulas p hU).2.choose.app Q)
  apply (isQuasicoherent_iff_isIso_fromTildeΓ _).1
  refine (SheafOfModules.isQuasicoherent (Spec Γ(Z, U)).ringCatSheaf).prop_of_iso e.symm ?_
  exact inferInstanceAs (tilde ((ModuleCat.restrictScalars (p.app U).hom).obj
    ((Specs.SchemeFoundations.AffineModuleOperations.sectionsOn Y (p ⁻¹ᵁ U)).obj G))).IsQuasicoherent

private theorem affineLeray {μ : Multiplication f I F} (G : ReesSheaf f I F μ) (q : ℕ) :
    ∃ L, IsIso ((rowEdgeValue (projection f I) ⊤ L q).app G.obj) := by
  have : G.obj.IsQuasicoherent := coherent_isQuasicoherent G.coherent
  obtain ⟨L, _, h, _⟩ := leray (projection f I) ⊤
  exact ⟨L, h G.obj (fun n hn => affinePushforwardAcyclicity (projection f I) G.obj n hn) q⟩

/-- Proper finiteness on the Rees base, before identifying its cohomology
with the direct sum. -/
private theorem finite_baseChange [IsNoetherianRing A] [IsProper f]
    {μ : Multiplication f I F} (G : ReesSheaf f I F μ) (q : ℕ) :
    Module.Finite (ring I) (reesCohomology f I F G q) := by
  have htop : projection f I ⁻¹ᵁ (⊤ : X.Opens) = ⊤ := by simp
  let : IsNoetherianRing (ring I) := inferInstanceAs (IsNoetherianRing (reesAlgebra I))
  let P (W : (baseChange f I).Opens) :=
    Module.Finite (ring I) ((baseCohomologyValue (structureMap f I) W q).obj G.obj)
  have h : P ⊤ := (affineFiniteness (structureMap f I) G.obj G.coherent q).1
  change P (projection f I ⁻¹ᵁ (⊤ : X.Opens))
  rw [htop]
  exact h

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private def properCohomologyCoproduct [IsNoetherianRing A] [IsProper f] (hF : IsCoherent F)
    {μ : Multiplication f I F} (G : ReesSheaf f I F μ) (q : ℕ) :
    IsColimit (Cofan.mk (f := fun j : ℕ => cohomologyPiece f I F q j)
      ((baseCohomologyValue f ⊤ q).obj ((Scheme.Modules.pushforward (projection f I)).obj G.obj))
      (fun j => (baseCohomologyValue f ⊤ q).map (G.ι j))) := by
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let C := X.affineCover.finiteSubcover
  let J : Type u := ULift.{u} (Fin (Fintype.card C.I₀))
  let e : J ≃ C.I₀ := Equiv.ulift.trans (Fintype.equivFin C.I₀).symm
  let U (i : J) := (C.f (e i)).opensRange
  have hcover : (⨆ i, U i) = ⊤ := (e.iSup_comp (g := fun j => (C.f j).opensRange)).trans
    C.iSup_opensRange
  have hU (i) : IsAffineOpen (U i) := isAffineOpen_opensRange (C.f (e i))
  have hAff := SchemeFoundations.AffineCoverCohomology.affineIntersections f U hU
  exact cohomologyCoproductOfAffineCover f (J := ℕ) U hcover hAff
    (M := power f I F) (N := (Scheme.Modules.pushforward (projection f I)).obj G.obj)
    G.ι G.directSum
    (fun (j : ℕ) => by
      let W : X.Modules := power f I F j
      have hW : Specs.SchemeFoundations.CoherentModules.IsCoherent W :=
        powerCoherent f I F hF j
      exact coherent_isQuasicoherent (M := W) hW)
    (affinePushforwardQuasicoherent _ G.obj (coherent_isQuasicoherent G.coherent)) q

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem finiteCohomology : finiteCohomologyType.{u} := by
  intro A _ X f _ I F hF μ G q
  classical
  obtain ⟨L, hL⟩ := affineLeray G q
  let p := projection f I
  let C := cohomologyValue (⊤ : X.Opens) q
  let U : (baseChange f I).Opens := p ⁻¹ᵁ (⊤ : X.Opens)
  let H := cohomologyValue U q
  let T := H ⋙ inverseImageScalars p ⊤
  let P := Scheme.Modules.pushforward p
  let R : P ⋙ C ⟶ T := rowEdgeValue p ⊤ L q
  let s := (ModuleCat.coproductCoconeIsColimit (fun j => cohomologyPiece f I F q j))
    |>.coconePointUniqueUpToIso (properCohomologyCoproduct hF G q)
  let r : (C.obj (P.obj G.obj)) ≅ T.obj G.obj := @asIso _ _ _ _ _ hL
  let e : gradedCohomology f I F q ≃+ reesCohomology f I F G q :=
    s.toLinearEquiv.toAddEquiv.trans r.toLinearEquiv.toAddEquiv
  have he (m : ℕ) (x : cohomologyPiece f I F q m) :
      e (DirectSum.of (fun j => cohomologyPiece f I F q j) m x) =
        (R.app G.obj).hom ((C.map (G.ι m)).hom x) := by
    have hh := (ModuleCat.coproductCoconeIsColimit (fun j => cohomologyPiece f I F q j))
      |>.comp_coconePointUniqueUpToIso_hom (properCohomologyCoproduct hF G q) ⟨m⟩
    have hk := congrArg (fun g : cohomologyPiece f I F q m ⟶ _ => g x) hh
    change s.hom (DirectSum.of (fun j => cohomologyPiece f I F q j) m x) =
      (C.map (G.ι m)).hom x at hk
    exact congrArg ((R.app G.obj).hom) hk
  refine ⟨L, e, he, ?_⟩
  let := e.module (ring I)
  have := finite_baseChange G q
  refine ⟨Module.Finite.equiv (e.linearEquiv (ring I)).symm, ?_⟩
  intro r m a x
  apply e.injective
  change e (e.symm (monomial I r a • e _)) = e _
  rw [e.apply_symm_apply, he m x, he (r + m)]
  let b := baseMul (structureMap f I) G.obj (monomial I r a)
  have hcomp : C.map (G.ι m) ≫ R.app G.obj ≫ T.map b =
      C.map (μ.map r m a) ≫ C.map (G.ι (r + m)) ≫ R.app G.obj := by
    have hNat := R.naturality b
    change C.map (P.map b) ≫ R.app G.obj = R.app G.obj ≫ T.map b at hNat
    rw [← hNat, ← Functor.map_comp_assoc, G.homogeneous r m a, Functor.map_comp, Category.assoc]
  have hh := congrArg (fun v : C.obj (power f I F m) ⟶ T.obj G.obj => v x) hcomp
  change (H.map b).hom ((R.app G.obj).hom ((C.map (G.ι m)).hom x)) =
    (R.app G.obj).hom ((C.map (G.ι (r + m))).hom ((C.map (μ.map r m a)).hom x)) at hh
  rw [show H.map b = baseSection (structureMap f I) U (monomial I r a) •
      𝟙 (H.obj G.obj) from cohomology_baseMul (structureMap f I) G.obj U q _] at hh
  exact hh



/-- Pullback along an affine morphism between locally Noetherian schemes
preserves coherence, by finite generation of extension of scalars on charts. -/
private theorem affinePullbackCoherent {Y Z : Scheme.{u}} (p : Y ⟶ Z)
    [IsAffineHom p] [IsLocallyNoetherian Y] [IsLocallyNoetherian Z]
    (M : Z.Modules) (hM : IsCoherent M) :
    IsCoherent ((Scheme.Modules.pullback p).obj M) := by
  apply (SchemeFoundations.CoherentModules.coherent_iff_finite_affine_cover Y _).mpr
  let V : Z.affineOpens → Y.Opens := fun U => p ⁻¹ᵁ U.val
  refine ⟨Z.affineOpens, V, p.iSup_preimage_eq_top (iSup_affineOpens_eq_top Z),
    fun U => U.property.preimage p, fun U => ?_⟩
  let φ := p.app U.val
  let N := (sectionsOn Z U.val).obj M
  let T := ModuleCat.extendScalars φ.hom
  let Q : (SheafOfModules.isQuasicoherent Z.ringCatSheaf).FullSubcategory :=
    ⟨M, coherent_isQuasicoherent hM⟩
  let e := ((SchemeFoundations.AffineModuleOperations.affine_chart_formulas p U.property).1.choose.app Q)
  let : Module.Finite Γ(Z, U.val) N := ((coherent_iff_finite_affine_sections Z M).mp hM _ U.property).2
  let : Algebra Γ(Z, U.val) Γ(Y, V U) := φ.hom.toAlgebra
  have hN : Module.Finite Γ(Y, V U) (T.obj N) := Module.Finite.base_change Γ(Z, U.val) Γ(Y, V U) N
  exact ⟨T.obj N, hN, ⟨e.symm⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem imageCoherent {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    {M N : Y.Modules} (g : M ⟶ N) (hM : IsCoherent M) (hN : N.IsQuasicoherent) :
    IsCoherent (image g) := by
  apply (coherent_iff_finite_affine_sections Y _).mpr
  intro U hU
  let E := chart hU
  let H := moduleSpecΓFunctor (R := Γ(Y, U))
  let e := (SchemeFoundations.AffineModuleOperations.chart_sections hU).choose
  let : PreservesFiniteLimits E := restrict_preservesFiniteLimits hU.fromSpec
  let : M.IsQuasicoherent := coherent_isQuasicoherent hM
  let : N.IsQuasicoherent := hN
  let : (E.obj M).IsQuasicoherent := inferInstance
  let : (E.obj N).IsQuasicoherent := inferInstance
  let j := H.map (E.map g)
  let a := affineImageIso (E.map g) ≪≫ PreservesImage.iso E g
  let : Module.Finite Γ(Y, U) ((sectionsOn Y U).obj M) :=
    ((coherent_iff_finite_affine_sections Y M).mp hM U hU).2
  let : Module.Finite Γ(Y, U) (H.obj (E.obj M)) :=
    Module.Finite.equiv (e.app M).symm.toLinearEquiv
  let J : ModuleCat.{u} Γ(Y, U) := image j
  let : Module.Finite Γ(Y, U) J :=
    Module.Finite.of_surjective (factorThruImage j).hom
      ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  let d := tilde.isoTop (image j) ≪≫ H.mapIso a ≪≫ e.app (image g)
  exact ⟨(isQuasicoherent_iff_isIso_fromTildeΓ _).1
    ((SheafOfModules.isQuasicoherent (Spec Γ(Y, U)).ringCatSheaf).prop_of_iso a inferInstance),
    Module.Finite.equiv d.toLinearEquiv⟩

set_option backward.isDefEq.respectTransparency false in
private theorem polynomialImageCoherent [IsNoetherianRing A] [IsProper f]
    (hF : IsCoherent F) : IsCoherent (polynomialImage f I F) := by
  let : IsNoetherianRing (ring I) := inferInstanceAs (IsNoetherianRing (reesAlgebra I))
  let : IsNoetherianRing (polynomialBase A) := inferInstanceAs (IsNoetherianRing (Polynomial A))
  let : IsProper (polynomialStructure f) := inferInstanceAs
    (IsProper (pullback.snd f (Spec.map (polynomialBaseMap A))))
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let : IsLocallyNoetherian (polynomialChange f) :=
    LocallyOfFiniteType.isLocallyNoetherian (polynomialStructure f)
  let : IsLocallyNoetherian (baseChange f I) :=
    LocallyOfFiniteType.isLocallyNoetherian (structureMap f I)
  let : IsAffineHom (polynomialToRees f I) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom.{u})
      (polynomialToRees_isPullback f I).flip inferInstance
  let M := (Scheme.Modules.pullback (projection f I)).obj F
  have hM : IsCoherent M := affinePullbackCoherent (projection f I) F hF
  have hM' := affinePullbackCoherent (polynomialToRees f I) M hM
  exact imageCoherent (polynomialImageMap f I F) hM
    (affinePushforwardQuasicoherent _ _ (coherent_isQuasicoherent hM'))


variable (f I F)

set_option backward.isDefEq.respectTransparency false in
private lemma baseSection_specMap {B : CommRingCat.{u}} (g : X ⟶ Spec B)
    (φ : A ⟶ B) (U : X.Opens) :
    baseSection (g ≫ Spec.map φ) U = φ ≫ baseSection g U := by
  unfold baseSection
  rw [Scheme.Hom.comp_appLE, Scheme.ΓSpecIso_inv_naturality_assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
private lemma baseSection_pull {Y : Scheme.{u}} (p : Y ⟶ X) (U : X.Opens) :
    baseSection f U ≫ p.app U = baseSection (p ≫ f) (p ⁻¹ᵁ U) := by
  have h : f.appLE ⊤ U (by simp) ≫ p.app U =
      (p ≫ f).appLE ⊤ (p ⁻¹ᵁ U) (by simp) := by
    rw [← Scheme.Hom.appLE_eq_app (f := p) (U := U), Scheme.Hom.appLE_comp_appLE]
  simpa only [baseSection, Category.assoc] using
    congrArg (fun k => (Scheme.ΓSpecIso A).inv ≫ k) h

set_option backward.isDefEq.respectTransparency false in
private lemma pushforwardBaseMul {B : CommRingCat.{u}} {Y : Scheme.{u}}
    (p : Y ⟶ X) (g : Y ⟶ Spec B) (φ : A ⟶ B)
    (h : p ≫ f = g ≫ Spec.map φ) (M : Y.Modules) (a : A) :
    (Scheme.Modules.pushforward p).map (baseMul g M (φ a)) =
      baseMul f ((Scheme.Modules.pushforward p).obj M) a := by
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  change Γ(M, p ⁻¹ᵁ U) at x
  simp only [Scheme.Modules.pushforward_map_app, baseMul_app]
  have hs := baseSection_pull f p U
  rw [h, baseSection_specMap] at hs
  change baseSection g (p ⁻¹ᵁ U) (φ a) • x =
    p.app U (baseSection f U a) • x
  exact congrArg (fun c : A ⟶ Γ(Y, p ⁻¹ᵁ U) => c a • x) hs.symm

private abbrev pulledToPolynomial : (polynomialChange f).Modules :=
  (Scheme.Modules.pullback (polynomialToRees f I)).obj
    ((Scheme.Modules.pullback (projection f I)).obj F)

private abbrev polynomialPushforward (M : (polynomialChange f).Modules) : X.Modules :=
  (Scheme.Modules.pushforward (projection f I)).obj
    ((Scheme.Modules.pushforward (polynomialToRees f I)).obj M)

private lemma projection_square :
    projection f I ≫ f = structureMap f I ≫ Spec.map (ringMap I) :=
  pullback.condition

private def quotientAdjoint :
    F ⟶ (Scheme.Modules.pushforward (projection f I)).obj (polynomialImage f I F) :=
  (Scheme.Modules.pullbackPushforwardAdjunction (projection f I)).homEquiv _ _
    (factorThruImage (polynomialImageMap f I F))

private def polynomialUnit : F ⟶ polynomialPushforward f I (pulledToPolynomial f I F) :=
  (Scheme.Modules.pullbackPushforwardAdjunction (projection f I)).homEquiv _ _
    (polynomialImageMap f I F)

private def imageInPolynomial :
    (Scheme.Modules.pushforward (projection f I)).obj (polynomialImage f I F) ⟶
      polynomialPushforward f I (pulledToPolynomial f I F) :=
  (Scheme.Modules.pushforward (projection f I)).map (image.ι (polynomialImageMap f I F))

private lemma quotientAdjoint_comp_imageInPolynomial :
    quotientAdjoint f I F ≫ imageInPolynomial f I F = polynomialUnit f I F := by
  unfold quotientAdjoint imageInPolynomial polynomialUnit
  rw [← Adjunction.homEquiv_naturality_right, image.fac]

private def polynomialScalar (b : polynomialBase A) :
    polynomialPushforward f I (pulledToPolynomial f I F) ⟶
      polynomialPushforward f I (pulledToPolynomial f I F) :=
  ((Scheme.Modules.pushforward (polynomialToRees f I)) ⋙
    (Scheme.Modules.pushforward (projection f I))).map (baseMul (polynomialStructure f) _ b)

/-- The degree-m map into the polynomial extension sends a section to
the coefficient of the monomial t^m. -/
private def polynomialTerm (m : ℕ) : F ⟶
    polynomialPushforward f I (pulledToPolynomial f I F) :=
  polynomialUnit f I F ≫ polynomialScalar f I F (Polynomial.monomial m 1)

private def imageScalar (b : ring I) :
    (Scheme.Modules.pushforward (projection f I)).obj (polynomialImage f I F) ⟶
      (Scheme.Modules.pushforward (projection f I)).obj (polynomialImage f I F) :=
  (Scheme.Modules.pushforward (projection f I)).map (baseMul (structureMap f I) _ b)

private lemma imageScalar_one : imageScalar f I F 1 = 𝟙 _ := by
  unfold imageScalar
  rw [baseMul_one]
  exact (Scheme.Modules.pushforward (projection f I)).map_id _

private lemma imageScalar_comp_imageInPolynomial (b : ring I) :
    imageScalar f I F b ≫ imageInPolynomial f I F =
      imageInPolynomial f I F ≫ polynomialScalar f I F (reesInclusion I b) := by
  unfold imageScalar imageInPolynomial polynomialScalar
  rw [Functor.comp_map, ← Functor.map_comp, ← Functor.map_comp]
  rw [pushforwardBaseMul (structureMap f I) (polynomialToRees f I) (polynomialStructure f)
    (reesInclusion I) (polynomialToRees_structure f I)]
  exact congrArg (fun g => (Scheme.Modules.pushforward (projection f I)).map g)
    (baseMul_naturality (structureMap f I) (image.ι (polynomialImageMap f I F)) b).symm

private lemma polynomialScalar_comp (b c : polynomialBase A) :
    polynomialScalar f I F b ≫ polynomialScalar f I F c =
      polynomialScalar f I F (c * b) := by
  unfold polynomialScalar
  rw [← Functor.map_comp, baseMul_comp]

private lemma polynomialScalar_C (a : A) :
    polynomialScalar f I F (Polynomial.C a) =
      baseMul f (polynomialPushforward f I (pulledToPolynomial f I F)) a := by
  unfold polynomialScalar
  rw [Functor.comp_map]
  have h : ringMap I a = algebraMap A (reesAlgebra I) a := rfl
  change (Scheme.Modules.pushforward (projection f I)).map
    ((Scheme.Modules.pushforward (polynomialToRees f I)).map
      (baseMul (polynomialStructure f) (pulledToPolynomial f I F) (reesInclusion I (ringMap I a)))) = _
  rw [pushforwardBaseMul (structureMap f I) (polynomialToRees f I) (polynomialStructure f)
    (reesInclusion I) (polynomialToRees_structure f I)]
  exact pushforwardBaseMul f (projection f I) (structureMap f I) (ringMap I)
    (projection_square f I) _ a

private def degreeGeneratorMap (m : ℕ) : (∐ fun _ : (I ^ m : Ideal A) => F) ⟶
    (Scheme.Modules.pushforward (projection f I)).obj (polynomialImage f I F) :=
  Sigma.desc fun a => quotientAdjoint f I F ≫ imageScalar f I F (monomial I m a)

set_option backward.isDefEq.respectTransparency false in
private lemma degreeGenerator_comp (m : ℕ) :
    degreeGeneratorMap f I F m ≫ imageInPolynomial f I F =
      powerAction f I F m ≫ polynomialTerm f I F m := by
  apply Sigma.hom_ext
  intro a
  simp only [degreeGeneratorMap, powerAction, Sigma.ι_comp_desc_assoc]
  rw [Category.assoc, imageScalar_comp_imageInPolynomial, ← Category.assoc, quotientAdjoint_comp_imageInPolynomial]
  unfold polynomialTerm
  change polynomialUnit f I F ≫ polynomialScalar f I F (Polynomial.monomial m a.1) =
    baseMul f F a.1 ≫ polynomialUnit f I F ≫ polynomialScalar f I F (Polynomial.monomial m 1)
  rw [← Category.assoc, ← baseMul_naturality, ← polynomialScalar_C,
    Category.assoc, polynomialScalar_comp]
  congr 2
  change Polynomial.monomial m a.1 = Polynomial.monomial m 1 * Polynomial.C a.1
  rw [mul_comm, ← Polynomial.monomial_zero_left, Polynomial.monomial_mul_monomial]
  simp


private instance polynomialImageInclusion_mono : Mono (imageInPolynomial f I F) := by
  unfold imageInPolynomial
  infer_instance

private theorem powerImageSquare (m : ℕ) :
    CommSq (degreeGeneratorMap f I F m) (factorThruImage (powerAction f I F m))
      (imageInPolynomial f I F) (powerι f I F m ≫ polynomialTerm f I F m) :=
  ⟨by rw [← Category.assoc, image.fac, degreeGenerator_comp]⟩

private def powerIntoImage (m : ℕ) : power f I F m ⟶
    (Scheme.Modules.pushforward (projection f I)).obj (polynomialImage f I F) :=
  (powerImageSquare f I F m).lift

@[reassoc]
private lemma powerIntoImage_fac (m : ℕ) :
    powerIntoImage f I F m ≫ imageInPolynomial f I F =
      powerι f I F m ≫ polynomialTerm f I F m :=
  (powerImageSquare f I F m).fac_right

@[reassoc]
private lemma factor_powerIntoImage (m : ℕ) :
    factorThruImage (powerAction f I F m) ≫ powerIntoImage f I F m =
      degreeGeneratorMap f I F m :=
  (powerImageSquare f I F m).fac_left

set_option backward.isDefEq.respectTransparency false in
private lemma polynomialTerm_mul (m r : ℕ) (a : (I ^ r : Ideal A)) :
    polynomialTerm f I F m ≫ polynomialScalar f I F (reesInclusion I (monomial I r a)) =
      baseMul f F a.1 ≫ polynomialTerm f I F (r + m) := by
  unfold polynomialTerm
  rw [Category.assoc, polynomialScalar_comp, ← Category.assoc (baseMul f F a.1),
    ← baseMul_naturality, ← polynomialScalar_C, Category.assoc, polynomialScalar_comp]
  congr 2
  change Polynomial.monomial r a.1 * Polynomial.monomial m (1 : A) =
    Polynomial.monomial (r + m) 1 * Polynomial.C a.1
  rw [Polynomial.monomial_mul_monomial, mul_comm _ (Polynomial.C a.1),
    ← Polynomial.monomial_zero_left, Polynomial.monomial_mul_monomial]
  simp

private lemma powerIntoImage_homogeneous (μ : Multiplication f I F)
    (r m : ℕ) (a : (I ^ r : Ideal A)) :
    powerIntoImage f I F m ≫ imageScalar f I F (monomial I r a) =
      μ.map r m a ≫ powerIntoImage f I F (r + m) := by
  apply (cancel_mono (imageInPolynomial f I F)).1
  rw [Category.assoc, imageScalar_comp_imageInPolynomial, powerIntoImage_fac_assoc,
    Category.assoc, polynomialTerm_mul, powerIntoImage_fac, ← Category.assoc,
    ← μ.factors, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem polynomialCoproduct (hF : F.IsQuasicoherent) :
    Nonempty (IsColimit (Cofan.mk _ (polynomialTerm f I F))) := by
  apply PolynomialTensorSheafCoproduct.polynomialCoproductOfAffineSections f F
    (polynomialPushforward f I (pulledToPolynomial f I F)) (polynomialTerm f I F) hF
  intro U hU
  let p := projection f I
  let q := polynomialToRees f I
  let V := (q ≫ p) ⁻¹ᵁ U
  have hsquare : IsPullback (q ≫ p) (polynomialStructure f) f
      (Spec.map (polynomialBaseMap A)) := by
    rw [show q ≫ p = polynomialProjection f from polynomialToRees_projection f I]
    exact IsPullback.of_hasPullback _ _
  let : IsAffineHom (q ≫ p) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @IsAffineHom.{u}) hsquare.flip inferInstance
  have hA : (polynomialBaseMap A).hom.toAlgebra = (inferInstance : Algebra A (Polynomial A)) :=
    Algebra.algebra_ext _ _ (fun _ => rfl)
  have hcompare := AffineBaseChangeTensorSections.baseChangeSections hsquare hU F hF
  dsimp only at hcompare
  rw [hA] at hcompare
  obtain ⟨e, he⟩ := hcompare
  let d := (Scheme.Modules.pullbackComp q p).app F
  let s := ((sectionsOn (polynomialChange f) V).mapIso d).toLinearEquiv.toAddEquiv
  refine ⟨s.trans e, fun m x => ?_⟩
  let b : polynomialBase A := Polynomial.monomial m 1
  let P := (Scheme.Modules.pullback p).obj F
  let y : Γ(pulledToPolynomial f I F, V) :=
    ((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app P).app (p ⁻¹ᵁ U)
      (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F).app U x)
  have hterm : (polynomialTerm f I F m).app U x =
      baseSection (polynomialStructure f) V b • y := by
    simp only [polynomialTerm, polynomialUnit, Adjunction.homEquiv_unit, polynomialImageMap,
      polynomialScalar, Functor.comp_map, Scheme.Modules.Hom.comp_app, AddCommGrpCat.comp_apply,
      Scheme.Modules.pushforward_map_app]
    rfl
  have hunit : d.hom.app V y =
      ((Scheme.Modules.pullbackPushforwardAdjunction (q ≫ p)).unit.app F).app U x :=
    AffineBaseChangeTensorSections.pullbackUnitCompApp p q F U x
  change e (d.hom.app V ((polynomialTerm f I F m).app U x)) = _
  rw [hterm, Scheme.Modules.Hom.app_smul, hunit]
  exact he b x

set_option backward.isDefEq.respectTransparency false in
/-- Every homogeneous base scalar contributes its own copy of the original
module to the affine pushforward of the quotient. -/
private theorem degreeGeneratorsEpi [IsNoetherianRing A] [IsProper f]
    (hF : IsCoherent F) : Epi (Sigma.desc (degreeGeneratorMap f I F)) := by
  have hGenerators :
      AddSubgroup.closure (Set.range (fun i : _root_.Sigma (fun m : ℕ => ↥(I ^ m : Ideal A)) =>
        monomial I i.1 i.2)) = ⊤ := by
    apply (AddSubgroup.eq_top_iff' _).2
    intro b
    rw [reesAlgebra.as_sum_support b]
    apply AddSubgroup.sum_mem
    intro m _
    exact AddSubgroup.subset_closure
      ⟨⟨m, ⟨b.1.coeff m, (mem_reesAlgebra_iff I _).mp b.2 m⟩⟩, rfl⟩
  exact SchemeFoundations.AffineBaseChangeGeneratorEpi.affineBaseChangeGeneratorEpi
    (IsPullback.of_hasPullback f (Spec.map (ringMap I)))
    (coherent_isQuasicoherent hF)
    (coherent_isQuasicoherent (polynomialImageCoherent hF))
    (factorThruImage (polynomialImageMap f I F)) (fun m => ↥(I ^ m : Ideal A))
    (monomial I) hGenerators
    (fun m a => quotientAdjoint f I F ≫ imageScalar f I F (monomial I m a)) (by
      intro m a U _ x
      simp only [quotientAdjoint, imageScalar, Adjunction.homEquiv_unit, Scheme.Modules.Hom.comp_app,
        ConcreteCategory.comp_apply, Scheme.Modules.pushforward_map_app]
      rfl)

/-- The coherent image on the polynomial line gives the Rees sheaf once the
polynomial decomposition and generation have been checked on affine charts. -/
private def reesSheafFromPolynomialComparison [IsNoetherianRing A] [IsProper f]
    (hF : IsCoherent F) (μ : Multiplication f I F)
    (hPolynomial : IsColimit (Cofan.mk _ (polynomialTerm f I F)))
    (hGenerators : Epi (Sigma.desc (degreeGeneratorMap f I F))) :
    ReesSheaf f I F μ where
  obj := polynomialImage f I F
  coherent := polynomialImageCoherent hF
  quotient := factorThruImage (polynomialImageMap f I F)
  quotient_epi := inferInstance
  ι := powerIntoImage f I F
  directSum := by
    let k := Sigma.desc (powerIntoImage f I F)
    let e := (coproductIsCoproduct (fun _ : ℕ => F)).coconePointUniqueUpToIso hPolynomial
    have hk : k ≫ imageInPolynomial f I F = Limits.Sigma.map (powerι f I F) ≫ e.hom := by
      apply Sigma.hom_ext
      intro m
      have he := (coproductIsCoproduct (fun _ : ℕ => F)).comp_coconePointUniqueUpToIso_hom
        hPolynomial ⟨m⟩
      change Sigma.ι (fun _ : ℕ => F) m ≫ e.hom = polynomialTerm f I F m at he
      simp [k, powerIntoImage_fac, he]
    let : AB4OfSize.{0} X.Modules := AB4OfSize_shrink.{0, u} _
    have : Mono (Limits.Sigma.map (powerι f I F)) := inferInstance
    have : Mono (k ≫ imageInPolynomial f I F) := hk ▸ inferInstance
    have : Mono k := mono_of_mono k (imageInPolynomial f I F)
    have hk' : Limits.Sigma.map (fun m => factorThruImage (powerAction f I F m)) ≫ k =
        Sigma.desc (degreeGeneratorMap f I F) := by
      apply Sigma.hom_ext
      intro m
      simp [k, factor_powerIntoImage]
    have : Epi k := epi_of_epi_fac hk'
    let : IsIso k := isIso_of_mono_of_epi _
    refine (coproductIsCoproduct (power f I F)).ofIsoColimit (Cofan.ext (asIso k) ?_)
    intro m
    simp [k]
  degreeZero := by
    change quotientAdjoint f I F = _
    rw [factor_powerIntoImage]
    simp only [degreeGeneratorMap, Sigma.ι_comp_desc]
    rw [show monomial I 0 ⟨1, by simp⟩ = 1 from Subtype.ext (by simp [monomial])]
    rw [imageScalar_one, Category.comp_id]
  homogeneous r m a := powerIntoImage_homogeneous f I F μ r m a

/-- The coherent Rees quotient realizes the graded ideal powers under affine pushforward. -/
theorem reesSheaf : reesSheafType.{u} := by
  intro A _ X f _ I F hF μ
  obtain ⟨hPolynomial⟩ := polynomialCoproduct f I F (coherent_isQuasicoherent hF)
  exact ⟨reesSheafFromPolynomialComparison f I F hF μ hPolynomial
    (degreeGeneratorsEpi f I F hF)⟩

end SchemeFoundations.ReesCohomologyFiniteness
