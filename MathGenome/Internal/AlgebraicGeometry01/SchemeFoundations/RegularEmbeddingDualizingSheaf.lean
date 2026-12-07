import Mathlib.Topology.Sheaves.Abelian
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Koszul.Functoriality
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RegularEmbeddingDualizingSheaf
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothEmbeddingAdjunction
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHomCochains
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Koszul.SelfDuality
import MathGenome.Internal.HomologicalAlgebraDeepening.Specs.DerivedFormalization.ScalarExtensionTransport
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Order.Preorder.Finite
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClosedImmersionAnnihilatorAdjunction
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClosedImmersionDerivedHomSections
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LocallyFreeDualTensorHom
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.Module
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineRegularImmersionKoszulModel
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineKoszulAugmentationRestriction
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SignedHomOpenRestrictionComposition

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry CategoryTheory.Pretriangulated

universe u

namespace SchemeFoundations.RegularEmbeddingDualizingSheaf

open Specs.SchemeFoundations.RegularEmbeddingDualizingSheaf
open Specs.SchemeFoundations.DerivedSheafHom
open _root_.AdvCommAlg.Koszul
open _root_.AdvCommAlg.Koszul.SelfDuality
open _root_.Specs.DerivedFormalization.ScalarExtensionTransport (cochainAdjunction)

noncomputable section

-- Check the large dependent comparisons sequentially to limit peak elaboration memory.
set_option Elab.async false
set_option linter.style.haveILetI false

attribute [local instance] HasDerivedCategory.standard

private theorem orientation_wedge {R : Type u} [CommRing R] (x : List R) :
    (orientation x).symm 1 =
      exteriorPower.ιMulti R x.length (Pi.basisFun R (Fin x.length)) := by
  have h := orientation_top_basis x
  have hEmb :
      ⇑(Set.powersetCard.ofFinEmbEquiv.symm (topSubset x)) = id :=
    (Set.powersetCard.ofFinEmbEquiv.symm (topSubset x)).strictMono.eq_id
  have hWedge : listBasis x x.length (topSubset x) =
      exteriorPower.ιMulti R x.length (Pi.basisFun R (Fin x.length)) := by
    rw [listBasis, exteriorPower.coe_basis, exteriorPower.ιMulti_family, hEmb, Function.comp_id]
  apply (orientation x).injective
  rw [← hWedge, LinearEquiv.apply_symm_apply, h]

private theorem orientation_on_wedges {R : Type u} [CommRing R] (x : List R)
    (v : Fin x.length → Fin x.length → R) :
    orientation x (exteriorPower.ιMulti R x.length v) =
      (Pi.basisFun R (Fin x.length)).det v := by
  let b := Pi.basisFun R (Fin x.length)
  let q := (orientation x).toLinearMap.compAlternatingMap (exteriorPower.ιMulti R x.length)
  have h : q b = 1 := by
    change orientation x (exteriorPower.ιMulti R x.length b) = 1
    rw [← orientation_wedge, LinearEquiv.apply_symm_apply]
  change q v = b.det v
  rw [AlternatingMap.eq_smul_basis_det b q, h, one_smul]

private theorem exterior_cast_wedge {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    {m n : ℕ} (h : m = n) (v : Fin m → M) :
    (LinearEquiv.ofEq (⋀[R]^m M) (⋀[R]^n M)
      (congrArg (fun q => ⋀[R]^q M) h)) (exteriorPower.ιMulti R m v) =
      exteriorPower.ιMulti R n (fun j => v (Fin.cast h.symm j)) := by
  subst n
  rfl

theorem generatorDeterminant : generatorDeterminantType.{u} := by
  intro R _ x y h a _ M _ _ v C
  have hWedge :
      (LinearEquiv.ofEq (⋀[R]^x.length (Fin y.length → R)) _ (congrArg
        (fun q => ⋀[R]^q (Fin y.length → R)) h))
        (exteriorPower.map x.length a ((orientation x).symm 1)) =
      C.det • (orientation y).symm 1 := by
    apply (orientation y).injective
    rw [orientation_wedge, exteriorPower.map_apply_ιMulti, exterior_cast_wedge h,
      orientation_on_wedges, LinearEquiv.map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul,
      mul_one, Module.Basis.det_apply]
    have hC : (Pi.basisFun R (Fin y.length)).toMatrix
        (fun s => a (Pi.single (Fin.cast h.symm s) 1)) =
        Matrix.reindex (Fin.castOrderIso h).toEquiv (Fin.castOrderIso h).toEquiv C := by
      ext r s
      change a (Pi.single (Fin.cast h.symm s) 1) r =
        a (Pi.single (Fin.cast h.symm s) 1) (Fin.cast h (Fin.cast h.symm r))
      simp
    simp only [Function.comp_apply, Pi.basisFun_apply]
    rw [hC, Matrix.det_reindex_self]
  change v ((LinearEquiv.ofEq _ _ _) (exteriorPower.map x.length a ((orientation x).symm 1))) = _
  rw [hWedge, map_smul]

/-- Exact closed pushforward gives a bounded-below injective model by
applying the sectionwise right adjoint to each term. -/
theorem rightComplex_injective {Z P : Scheme.{u}} {i : Z ⟶ P}
    (A : ClosedAdjunction i) (I : InjectiveComplex P) :
    injectivePlus Z ((rightComplex A).obj I.obj) := by
  letI := A.additiveRight
  refine ⟨?_, fun r => A.adj.map_injective _ (I.property.2 r)⟩
  obtain ⟨n, hn⟩ := I.property.1
  exact ⟨n, inferInstance⟩

private abbrev counitOfComplex {Z P : Scheme.{u}} {i : Z ⟶ P} (A : ClosedAdjunction i)
    (K : Complex P) : (pushComplex i).obj ((rightComplex A).obj K) ⟶ K :=
  letI := A.additiveRight
  (cochainAdjunction A.adj).counit.app K

private def derivedCounit {Z P : Scheme.{u}} {i : Z ⟶ P} (A : ClosedAdjunction i)
    (K : Complex P) :
    (pushDerived A).obj (DerivedCategory.Q.obj ((rightComplex A).obj K)) ⟶
      DerivedCategory.Q.obj K :=
  letI := A.exactPush
  ((push i).mapDerivedCategoryFactors.hom.app _) ≫ DerivedCategory.Q.map (counitOfComplex A K)

/-- Transpose in the direction given by the counit, now in homotopy classes. -/
private def homotopyTranspose {Z P : Scheme.{u}} {i : Z ⟶ P} (A : ClosedAdjunction i)
    (K : Complex Z) (J : Complex P) :
    ((HomotopyCategory.quotient Z.Modules (.up ℤ)).obj K ⟶
      (HomotopyCategory.quotient Z.Modules (.up ℤ)).obj ((rightComplex A).obj J)) ≃
    ((HomotopyCategory.quotient P.Modules (.up ℤ)).obj ((pushComplex i).obj K) ⟶
      (HomotopyCategory.quotient P.Modules (.up ℤ)).obj J) := by
  letI := A.additiveRight
  let qZ := HomotopyCategory.quotient Z.Modules (.up ℤ)
  let qP := HomotopyCategory.quotient P.Modules (.up ℤ)
  let F := (push i).mapHomotopyCategory (.up ℤ)
  let G := A.right.mapHomotopyCategory (.up ℤ)
  let adj := cochainAdjunction A.adj
  refine
    { toFun := fun f => F.map f ≫ qP.map (adj.counit.app J)
      invFun := fun f => qZ.map (adj.unit.app K) ≫ G.map f
      left_inv := ?_
      right_inv := ?_ }
  · intro f
    obtain ⟨g, rfl⟩ := qZ.map_surjective f
    change qZ.map (adj.unit.app K) ≫
      G.map (qP.map ((pushComplex i).map g) ≫ qP.map (adj.counit.app J)) = qZ.map g
    rw [← qP.map_comp]
    change qZ.map (adj.unit.app K) ≫ qZ.map ((rightComplex A).map
      ((pushComplex i).map g ≫ adj.counit.app J)) = qZ.map g
    rw [← qZ.map_comp]
    exact congrArg qZ.map ((adj.homEquiv K J).right_inv g)
  · intro f
    obtain ⟨g, rfl⟩ := qP.map_surjective f
    change F.map (qZ.map (adj.unit.app K) ≫ qZ.map ((rightComplex A).map g)) ≫
      qP.map (adj.counit.app J) = qP.map g
    rw [← qZ.map_comp]
    change qP.map ((pushComplex i).map (adj.unit.app K ≫ (rightComplex A).map g)) ≫
      qP.map (adj.counit.app J) = qP.map g
    rw [← qP.map_comp]
    exact congrArg qP.map ((adj.homEquiv K J).left_inv g)

private def localizationHom {X : Scheme.{u}} (K J : Complex X) [J.IsKInjective] :
    ((HomotopyCategory.quotient X.Modules (.up ℤ)).obj K ⟶
      (HomotopyCategory.quotient X.Modules (.up ℤ)).obj J) ≃
      (DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj J) :=
  (Equiv.ofBijective DerivedCategory.Qh.map
    (CochainComplex.IsKInjective.Qh_map_bijective
      ((HomotopyCategory.quotient X.Modules (.up ℤ)).obj K) J)).trans
      (Iso.homCongr ((DerivedCategory.quotientCompQhIso X.Modules).app K)
        ((DerivedCategory.quotientCompQhIso X.Modules).app J))

private theorem localizationHom_map {X : Scheme.{u}} {K J : Complex X} [J.IsKInjective]
    (f : K ⟶ J) :
    localizationHom K J ((HomotopyCategory.quotient X.Modules (.up ℤ)).map f) =
      DerivedCategory.Q.map f := by
  change (DerivedCategory.quotientCompQhIso X.Modules).inv.app K ≫
    DerivedCategory.Qh.map ((HomotopyCategory.quotient X.Modules (.up ℤ)).map f) ≫
    (DerivedCategory.quotientCompQhIso X.Modules).hom.app J = _
  rw [DerivedCategory.quotientCompQhIso_hom_naturality]
  simp

private theorem derivedCounit_bijective_on_model {Z P : Scheme.{u}} {i : Z ⟶ P}
    (A : ClosedAdjunction i) (K : Complex Z) (I : InjectiveComplex P) :
    Function.Bijective (fun f : DerivedCategory.Q.obj K ⟶
        DerivedCategory.Q.obj ((rightComplex A).obj I.obj) =>
      (pushDerived A).map f ≫ derivedCounit A I.obj) := by
  letI := A.exactPush
  letI := A.additiveRight
  obtain ⟨a, ha⟩ := I.property.1
  obtain ⟨b, hb⟩ := (rightComplex_injective A I).1
  letI : ∀ n, Injective (I.obj.X n) := I.property.2
  letI : ∀ n, Injective (((rightComplex A).obj I.obj).X n) := (rightComplex_injective A I).2
  haveI : I.obj.IsKInjective := CochainComplex.isKInjective_of_injective I.obj a
  haveI : ((rightComplex A).obj I.obj).IsKInjective :=
    CochainComplex.isKInjective_of_injective _ b
  let s := localizationHom K ((rightComplex A).obj I.obj)
  let t := localizationHom ((pushComplex i).obj K) I.obj
  let h := homotopyTranspose A K I.obj
  let e := ((s.symm.trans h).trans t).trans
    (Iso.homCongr (((push i).mapDerivedCategoryFactors).app K).symm (Iso.refl _))
  have he (f : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj ((rightComplex A).obj I.obj)) :
      e f = (pushDerived A).map f ≫ derivedCounit A I.obj := by
    obtain ⟨g, rfl⟩ := s.surjective f
    obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient Z.Modules (.up ℤ)).map_surjective g
    have hs := localizationHom_map g
    change s ((HomotopyCategory.quotient Z.Modules (.up ℤ)).map g) = _ at hs
    simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply, Iso.homCongr_apply, Iso.symm_inv,
      Iso.refl_hom, Category.comp_id]
    rw [hs]
    have hh :
        h ((HomotopyCategory.quotient Z.Modules (.up ℤ)).map g) =
          (HomotopyCategory.quotient P.Modules (.up ℤ)).map
            ((pushComplex i).map g ≫ counitOfComplex A I.obj) := by
      change (HomotopyCategory.quotient P.Modules (.up ℤ)).map ((pushComplex i).map g) ≫
        (HomotopyCategory.quotient P.Modules (.up ℤ)).map (counitOfComplex A I.obj) = _
      rw [Functor.map_comp]
    rw [hh, show t _ = _ from localizationHom_map _, Functor.map_comp]
    exact ((push i).mapDerivedCategoryFactors_hom_naturality_assoc g _).symm
  exact (funext he) ▸ e.bijective

private theorem derivedCounit_bijective {Z P : Scheme.{u}} {i : Z ⟶ P}
    (A : ClosedAdjunction i) (B : DC Z) (I : InjectiveComplex P) :
    Function.Bijective (fun f : B ⟶ DerivedCategory.Q.obj ((rightComplex A).obj I.obj) =>
      (pushDerived A).map f ≫ derivedCounit A I.obj) := by
  let K := DerivedCategory.Q.objPreimage B
  let e : DerivedCategory.Q.obj K ≅ B := DerivedCategory.Q.objObjPreimageIso B
  let F := pushDerived A
  let lhs := Iso.homCongr e.symm (Iso.refl (DerivedCategory.Q.obj ((rightComplex A).obj I.obj)))
  let rhs := Iso.homCongr (F.mapIso e) (Iso.refl (DerivedCategory.Q.obj I.obj))
  have h := rhs.bijective.comp ((derivedCounit_bijective_on_model A K I).comp lhs.bijective)
  convert h using 1
  funext f
  change F.map f ≫ derivedCounit A I.obj =
    F.map e.inv ≫ (F.map (e.hom ≫ f ≫ 𝟙 _) ≫ derivedCounit A I.obj) ≫ 𝟙 _
  simp only [Category.comp_id, ← F.map_comp_assoc, Iso.inv_hom_id_assoc]

/-- A bijection induced by a counit in every unshifted Hom set also induces
the same bijection when both target objects are shifted. -/
private theorem shiftCounit_bijective {C D : Type*} [Category C] [Category D]
    [HasShift C ℤ] [HasShift D ℤ] (F : C ⥤ D) [F.CommShift ℤ]
    {J : C} {I : D} (ε : F.obj J ⟶ I)
    (h : ∀ B, Function.Bijective (fun f : B ⟶ J => F.map f ≫ ε))
    (B : C) (r : ℤ) :
    Function.Bijective (fun f : B ⟶ J⟦r⟧ =>
      F.map f ≫ (F.commShiftIso r).hom.app J ≫ (shiftFunctor D r).map ε) := by
  let E := shiftEquiv C r
  let X := E.inverse.obj B
  let u : (shiftFunctor C r).obj X ≅ B := E.counitIso.app B
  let v : (shiftFunctor D r).obj (F.obj X) ≅ F.obj B :=
    (F.commShiftIso r).symm.app X ≪≫ F.mapIso u
  let s : (X ⟶ J) ≃ (B ⟶ J⟦r⟧) :=
    E.fullyFaithfulFunctor.homEquiv.trans (Iso.homCongr u (Iso.refl _))
  let t : (F.obj X ⟶ I) ≃ (F.obj B ⟶ I⟦r⟧) :=
    (shiftEquiv D r).fullyFaithfulFunctor.homEquiv.trans (Iso.homCongr v (Iso.refl _))
  apply (Function.Bijective.of_comp_iff _ s.bijective).mp
  have hh := t.bijective.comp (h X)
  convert hh using 1
  funext f
  change F.map (u.inv ≫ (shiftFunctor C r).map f ≫ 𝟙 _) ≫
      (F.commShiftIso r).hom.app J ≫ (shiftFunctor D r).map ε =
    (F.map u.inv ≫ (F.commShiftIso r).hom.app X) ≫
      (shiftFunctor D r).map (F.map f ≫ ε) ≫ 𝟙 _
  simp only [Category.comp_id, Functor.map_comp, Category.assoc,
    Functor.commShiftIso_hom_naturality_assoc]

private def inverseDerivedHom {Z P : Scheme.{u}} {i : Z ⟶ P}
    (A : ClosedAdjunction i) (I : InjectiveComplex P) (B : DC Z) (r : ℤ) :
    (B ⟶ (DerivedCategory.Q.obj ((rightComplex A).obj I.obj))⟦r⟧) →+
      ((pushDerived A).obj B ⟶ (DerivedCategory.Q.obj I.obj)⟦r⟧) := by
  letI := A.exactPush
  refine
    { toFun := fun f => (pushDerived A).map f ≫ ((pushDerived A).commShiftIso r).hom.app _ ≫
        (shiftFunctor _ r).map (derivedCounit A I.obj)
      map_zero' := by simp
      map_add' := fun f g => by simp }

private def injectiveModel {Z P : Scheme.{u}} {i : Z ⟶ P}
    (A : ClosedAdjunction i) (I : InjectiveComplex P) : InjectiveAdjunction A I where
  injective := rightComplex_injective A I
  homEquiv B r :=
    letI := A.exactPush
    (AddEquiv.ofBijective (inverseDerivedHom A I B r)
      (shiftCounit_bijective (pushDerived A) (derivedCounit A I.obj)
        (fun B => derivedCounit_bijective A B I) B r)).symm
  inv_eq B r f := by
    letI := A.exactPush
    letI := A.additiveRight
    have he : counitOfComplex A I.obj =
        (Functor.mapHomologicalComplexCompIso (Iso.refl (A.right ⋙ push i)) (.up ℤ)).hom.app I.obj ≫
          (A.adj.counit.mapHomologicalComplex (.up ℤ)).app I.obj ≫
            (Functor.mapHomologicalComplexIdIso P.Modules (.up ℤ)).hom.app I.obj := by
      ext q
      simp [counitOfComplex, cochainAdjunction]
    change (pushDerived A).map f ≫ _ ≫ (shiftFunctor _ r).map (derivedCounit A I.obj) = _
    rw [derivedCounit, he]

/-- The shifted counit is compatible with composition by any derived
morphism, including morphisms represented by roofs. -/
theorem shiftedComposition {Z P : Scheme.{u}} {i : Z ⟶ P} {A : ClosedAdjunction i}
    {I : InjectiveComplex P} (L : InjectiveAdjunction A I) : ShiftedComposition L := by
  letI := A.exactPush
  intro B B' a r f g
  let F := pushDerived A
  let J := DerivedCategory.Q.obj ((rightComplex A).obj I.obj)
  let K := DerivedCategory.Q.obj I.obj
  let x : ShiftedHom B' B a := f
  let y : ShiftedHom B J r := L.homEquiv B r g
  let c : ShiftedHom (F.obj J) K (0 : ℤ) :=
    ShiftedHom.mk₀ 0 rfl (derivedCounit A I.obj)
  have he (T : DC Z) (m : ℤ) (v : ShiftedHom T J m) :
      (L.homEquiv T m).symm v = (v.map F).comp c (zero_add m) := by
    rw [ShiftedHom.comp_mk₀]
    rw [L.inv_eq]
    change F.map v ≫ (F.commShiftIso m).hom.app J ≫
      (shiftFunctor _ m).map _ = (F.map v ≫ (F.commShiftIso m).hom.app J) ≫
        (shiftFunctor _ m).map (derivedCounit A I.obj)
    rw [Category.assoc]
    congr 2
  have hy : g = (y.map F).comp c (zero_add r) := by
    rw [← he, AddEquiv.symm_apply_apply]
  apply (L.homEquiv B' (r+a)).symm.injective
  have hcomp {W V T : DC P} (f : ShiftedHom W V a) (g : ShiftedHom V T r) :
      shiftPrecomp f g = f.comp g rfl := by
    simp only [shiftPrecomp, ShiftedHom.comp, shiftFunctorAdd'_eq_shiftFunctorAdd]
  have hcompZ {W V T : DC Z} (f : ShiftedHom W V a) (g : ShiftedHom V T r) :
      shiftPrecomp f g = f.comp g rfl := by
    simp only [shiftPrecomp, ShiftedHom.comp, shiftFunctorAdd'_eq_shiftFunctorAdd]
  rw [hcomp, hcompZ, AddEquiv.symm_apply_apply]
  change (x.map F).comp g rfl = (L.homEquiv B' (r+a)).symm (x.comp y rfl)
  rw [he, ShiftedHom.map_comp, hy]
  exact (ShiftedHom.comp_assoc (x.map F) (y.map F) c rfl (zero_add r) (by simp)).symm

theorem injectiveAdjunction : injectiveAdjunctionType.{u} := by
  intro Z P i A I
  exact ⟨injectiveModel A I, shiftedComposition (injectiveModel A I)⟩

section Termwise

open LineBundleSpecs
open CochainComplex.HomComplex

set_option maxHeartbeats 1400000 in
/-- The signed internal Hom complex commutes with the closed-immersion
adjunction term by term. The degree maps are the local adjunction maps. -/
theorem signedClosedHomIso {Z P : Scheme.{u}} {i : Z ⟶ P} {A : ClosedAdjunction i}
    {H : InternalMaps.{u}} (F : ClosedHom A H) (S : SignedModel H)
    {I : InjectiveComplex P} (L : InjectiveAdjunction A I) (B : BoundedComplex Z) :
    ∃ e : (homModel S (pushBounded i B) I).obj ≅
        (pushComplex i).obj (homModel S B (asInjective L)).obj,
      ∀ (r : ℤ) (t : Triplet r),
        e.hom.f r ≫ (push i).map ((S.degreeIso B.obj (asInjective L).obj r).hom ≫ Pi.π _ t) =
          (S.degreeIso (pushBounded i B).obj I.obj r).hom ≫ Pi.π _ t ≫
            (F.iso (B.obj.X t.p) (I.obj.X t.q)).hom := by
  let A' : Complex P := (pushBounded i B).obj
  let J : Complex Z := (asInjective L).obj
  let R := totalObj S A' I.obj
  let T := totalObj S B.obj J
  let Q := (pushComplex i).obj T
  let PZ (r : ℤ) (t : Triplet r) := internalHom (B.obj.X t.p) (J.X t.q)
  let PP (r : ℤ) (t : Triplet r) := internalHom (A'.X t.p) (I.obj.X t.q)
  let πZ (r : ℤ) (t : Triplet r) := (S.degreeIso B.obj J r).hom ≫ Pi.π (PZ r) t
  let πP (r : ℤ) (t : Triplet r) := (S.degreeIso A' I.obj r).hom ≫ Pi.π (PP r) t
  let iso (r : ℤ) (t : Triplet r) : PP r t ≅ (push i).obj (PZ r t) :=
    F.iso (B.obj.X t.p) (I.obj.X t.q)
  let e (r : ℤ) : R.X r ≅ Q.X r :=
    S.degreeIso A' I.obj r ≪≫ Pi.mapIso (iso r) ≪≫
      (PreservesProduct.iso (push i) (PZ r)).symm ≪≫
        (push i).mapIso (S.degreeIso B.obj J r).symm
  have hπ (r : ℤ) (t : Triplet r) : (e r).hom ≫ (push i).map (πZ r t) =
      πP r t ≫ (iso r t).hom := by
    have hinv := (PreservesProduct.iso (push i) (PZ r)).inv_hom_id_assoc
      (Pi.π (fun a => (push i).obj (PZ r a)) t)
    rw [PreservesProduct.iso_hom, piComparison_comp_π] at hinv
    simp only [e, πP, πZ, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      Category.assoc, Functor.map_comp]
    rw [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp, hinv, Pi.mapIso_hom_π]
  change ∃ g : R ≅ Q, ∀ (r : ℤ) (t : Triplet r),
    g.hom.f r ≫ (push i).map (πZ r t) = πP r t ≫ (iso r t).hom
  refine ⟨HomologicalComplex.Hom.isoOfComponents e ?_, hπ⟩
  intro r s hrs
  have hrs' : r + 1 = s := hrs
  let e' := (push i).mapIso (S.degreeIso B.obj J s) ≪≫ PreservesProduct.iso (push i) (PZ s)
  apply (cancel_mono e'.hom).1
  apply Pi.hom_ext
  intro t
  rcases t with ⟨p, q, hpq⟩
  have ht : e'.hom ≫ Pi.π (fun a => (push i).obj (PZ s a)) ⟨p, q, hpq⟩ =
      (push i).map (πZ s ⟨p, q, hpq⟩) := by
    simp only [e', Iso.trans_hom, Functor.mapIso_hom, Category.assoc, PreservesProduct.iso_hom,
      piComparison_comp_π, πZ, Functor.map_comp]
  simp only [Category.assoc, ht]
  change (e r).hom ≫ (push i).map (T.d r s) ≫ (push i).map (πZ s ⟨p, q, hpq⟩) =
    R.d r s ≫ (e s).hom ≫ (push i).map (πZ s ⟨p, q, hpq⟩)
  rw [← Functor.map_comp, hπ]
  have h₁ := S.differential B.obj J r s hrs' p q hpq
  have h₂ := S.differential A' I.obj r s hrs' p q hpq
  change (e r).hom ≫ (push i).map (T.d r s ≫ πZ s ⟨p, q, hpq⟩) =
    (R.d r s ≫ πP s ⟨p, q, hpq⟩) ≫ (iso s ⟨p, q, hpq⟩).hom
  rw [show T.d r s ≫ πZ s ⟨p, q, hpq⟩ = _ from h₁,
    show R.d r s ≫ πP s ⟨p, q, hpq⟩ = _ from h₂]
  simp only [Functor.map_add, Functor.map_units_smul, Functor.map_comp, Preadditive.comp_add,
    Linear.comp_units_smul, Preadditive.add_comp, Linear.units_smul_comp, ← Category.assoc]
  change ((e r).hom ≫ (push i).map (πZ r _)) ≫ _ +
      s.negOnePow • (((e r).hom ≫ (push i).map (πZ r _)) ≫ _) = _
  rw [hπ, hπ]
  simp only [Category.assoc]
  refine congrArg₂ (· + ·) ?_ (congrArg (fun f => s.negOnePow • f) ?_)
  · let t₁ : Triplet r := ⟨p, p+r, rfl⟩
    let t₂ : Triplet s := ⟨p, q, hpq⟩
    have h := (F.naturality (𝟙 (B.obj.X p)) (I.obj.d (p+r) q)).symm
    rw [CategoryTheory.Functor.map_id] at h
    exact congrArg (fun f : PP r t₁ ⟶ (push i).obj (PZ s t₂) => πP r t₁ ≫ f) h
  · let t₁ : Triplet r := ⟨p+1, q, by omega⟩
    let t₂ : Triplet s := ⟨p, q, hpq⟩
    have h := (F.naturality (B.obj.d p (p+1)) (𝟙 (I.obj.X q))).symm
    rw [CategoryTheory.Functor.map_id] at h
    exact congrArg (fun f : PP r t₁ ⟶ (push i).obj (PZ s t₂) => πP r t₁ ≫ f) h

end Termwise

/-- The truncation isomorphism to a single cohomology sheaf, normalized by
the prescribed identification of that sheaf. -/
theorem singleComparison {X : Scheme.{u}} {K : Complex X} {M : X.Modules}
    {r : ℤ} (a : K.homology r ≅ M)
    (vanish : ∀ q : ℤ, q ≠ r → IsZero (K.homology q)) :
    ∃ e : DerivedCategory.Q.obj K ≅ (singleIn (X := X) r).obj M,
      RealizesHomology a e := by
  have hGE : (DerivedCategory.Q.obj K).IsGE r := by
    rw [DerivedCategory.isGE_iff]
    intro q hq
    exact (vanish q hq.ne).of_iso ((DerivedCategory.homologyFunctorFactors X.Modules q).app K)
  have hLE : (DerivedCategory.Q.obj K).IsLE r := by
    rw [DerivedCategory.isLE_iff]
    intro q hq
    exact (vanish q hq.ne').of_iso ((DerivedCategory.homologyFunctorFactors X.Modules q).app K)
  obtain ⟨N, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE
    (DerivedCategory.Q.obj K) r
  let F := DerivedCategory.homologyFunctor X.Modules r
  let G := singleIn (X := X) r
  let c := DerivedCategory.singleFunctorCompHomologyFunctorIso X.Modules r
  let h := (DerivedCategory.homologyFunctorFactors X.Modules r).app K ≪≫ a
  let b := (F.mapIso e ≪≫ c.app N).symm ≪≫ h
  refine ⟨e ≪≫ G.mapIso b, ?_⟩
  change F.map (e.hom ≫ G.map b.hom) ≫ c.hom.app M = h.hom
  rw [Functor.map_comp, Category.assoc]
  have hc : F.map (G.map b.hom) ≫ c.hom.app M = c.hom.app N ≫ b.hom :=
    c.hom.naturality b.hom
  rw [hc]
  exact (Iso.hom_inv_id_assoc (F.mapIso e ≪≫ c.app N) h.hom)

/-- Shifting the normalized concentration comparison gives the shift
`[d]` when the regular codimension is `n-d`. -/
theorem shiftedSingleComparison {X : Scheme.{u}} {K : Complex X} {M : X.Modules} {n d : ℕ}
    (hle : d ≤ n) (a : K.homology ((n-d : ℕ) : ℤ) ≅ M)
    (vanish : ∀ q : ℤ, q ≠ ((n-d : ℕ) : ℤ) → IsZero (K.homology q)) :
    ∃ (e : DerivedCategory.Q.obj K ≅ (singleIn (X := X) ((n-d : ℕ) : ℤ)).obj M)
      (s : (DerivedCategory.Q.obj K)⟦(n : ℤ)⟧ ≅ ((single X).obj M)⟦(d : ℤ)⟧),
      RealizesHomology a e ∧ s = (shiftFunctor _ (n : ℤ)).mapIso e ≪≫ concentratedShift hle M := by
  obtain ⟨e, he⟩ := singleComparison a vanish
  exact ⟨e, _, he, rfl⟩

section Empty
open private homOn_ext from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

open LineBundleSpecs

/-- Every sheaf of modules on an empty scheme is zero. -/
theorem isZero_module_of_empty {X : Scheme.{u}} [IsEmpty X] (N : X.Modules) : IsZero N := by
  let F := SheafOfModules.toSheaf.{u} X.ringCatSheaf
  have h : IsZero (F.obj N) :=
    (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).2 fun x => isEmptyElim x
  rw [IsZero.iff_id_eq_zero]
  apply F.map_injective
  exact h.eq_of_src _ _

private lemma isZero_complex_of_terms {X : Scheme.{u}} (K : Complex X)
    (h : ∀ r, IsZero (K.X r)) : IsZero K := by
  rw [IsZero.iff_id_eq_zero]
  apply HomologicalComplex.hom_ext
  intro r
  exact (h r).eq_of_src _ _

private lemma isZero_internalHom_of_source {X : Scheme.{u}} {M N : X.Modules}
    (h : IsZero M) : IsZero (internalHom M N) := by
  rw [IsZero.iff_id_eq_zero]
  apply Scheme.Modules.hom_ext
  intro U
  apply AddCommGrpCat.ext
  intro s
  letI : IsIso (homToSheaf M N) := LineBundles.homSections X M N
  let e := (PresheafOfModules.evaluation X.ringCatSheaf.obj (op U)).mapIso
    (asIso (homToSheaf M N))
  obtain ⟨v, rfl⟩ : ∃ v : HomOn M N U, e.hom v = s := e.toLinearEquiv.surjective s
  have hv : v = 0 := by
    apply homOn_ext
    intro V t
    have ht : t = 0 := by
      have ht' := congrArg (fun f : M ⟶ M => f.app V.left t)
        (h.eq_of_src (𝟙 M) (0 : M ⟶ M))
      simpa using ht'
    subst t
    let a : Γ(M, V.left) ⟶ Γ(N, V.left) := v.val.app (op V)
    let b : Γ(M, V.left) ⟶ Γ(N, V.left) := (0 : HomOn M N U).val.app (op V)
    exact a.hom.map_zero.trans b.hom.map_zero.symm
  subst v
  let f : (homPresheaf M N).obj (op U) ⟶ (internalHom M N).val.obj (op U) := e.hom
  change f 0 = 0
  exact f.hom.map_zero

/-- The injective model and the shared signed sheaf Hom have zero objects
for an empty source, with no restriction on the two dimensions. -/
theorem emptyModel {Z P : Scheme.{u}} [IsEmpty Z] {i : Z ⟶ P} {A : ClosedAdjunction i}
    {H : InternalMaps.{u}} {S : SignedModel H} (D : DerivedModel H S)
    {I : InjectiveComplex P} (L : InjectiveAdjunction A I) (E : Z.Modules) :
    IsZero (DerivedCategory.Q.obj (asInjective L).obj) ∧
      IsZero (DerivedCategory.Plus.ι.obj
        (rHomModel D (pushBounded i ((singleBounded Z 0).obj E)) I)) := by
  let B := (singleBounded Z 0).obj E
  let T := homModel S (pushBounded i B) I
  let e := DerivedCategory.Plus.ι.mapIso ((D.model P).app (op (pushBounded i B), I)) ≪≫
    (DerivedCategory.Plus.QCompιIso P.Modules).app T
  refine ⟨DerivedCategory.Q.map_isZero
    (isZero_complex_of_terms _ fun _ => isZero_module_of_empty _), ?_⟩
  apply (DerivedCategory.Q.map_isZero (isZero_complex_of_terms T.obj ?_)).of_iso e
  intro r
  let P' (t : CochainComplex.HomComplex.Triplet r) :=
    internalHom (((pushBounded i B).obj).X t.p) (I.obj.X t.q)
  refine IsZero.of_iso (Y := ∏ᶜ P') ?_ (S.degreeIso (pushBounded i B).obj I.obj r)
  rw [IsZero.iff_id_eq_zero]
  apply Pi.hom_ext
  intro t
  exact (isZero_internalHom_of_source
    ((push i).map_isZero (isZero_module_of_empty (B.obj.X t.p)))).eq_of_tgt _ _

end Empty

section GlobalHomology

/-- Global sections of a complex on the closed subscheme are the global
sections of its pushforward, before passing to homology. -/
def globalSectionsPushIso {Z P : Scheme.{u}} (i : Z ⟶ P) (K : Complex Z) :
    (underlyingSections (⊤ : P.Opens)).obj ((pushComplex i).obj K) ≅
      (underlyingSections (⊤ : Z.Opens)).obj K := by
  let j : (⊤ : Z.Opens) ≅ i ⁻¹ᵁ (⊤ : P.Opens) := eqToIso (by simp)
  refine HomologicalComplex.Hom.isoOfComponents (fun r => (K.X r).presheaf.mapIso j.op) ?_
  intro r s hrs
  change (K.X r).presheaf.map j.hom.op ≫ (K.d r s).app ⊤ =
    (K.d r s).app (i ⁻¹ᵁ (⊤ : P.Opens)) ≫ (K.X s).presheaf.map j.hom.op
  exact (K.d r s).mapPresheaf.naturality j.hom.op

/-- After deriving sections, the signed-model comparison still induces
the specified map on cohomology of the section complexes. -/
theorem hypercohomologyOfModelIso {Z P : Scheme.{u}} {i : Z ⟶ P} {A : ClosedAdjunction i}
    {H : InternalMaps.{u}} {S : SignedModel H} {D : DerivedModel H S}
    (C : SectionsComparison D) {I : InjectiveComplex P} (L : InjectiveAdjunction A I)
    (B : BoundedComplex Z) (e : (homModel S (pushBounded i B) I).obj ≅
        (pushComplex i).obj (homModel S B (asInjective L)).obj) (r : ℤ) :
    ∃ h : AddCommGrpCat.of ((hypercohomology (⊤ : P.Opens) r).obj
        (rHomModel D (pushBounded i B) I)) ≅
        AddCommGrpCat.of ((hypercohomology (⊤ : Z.Opens) r).obj
          (rHomModel D B (asInjective L))),
      ∀ x : ((moduleSections (⊤ : P.Opens)).obj
          (homModel S (pushBounded i B) I).obj).homology r,
        let eP := (((moduleSections (⊤ : P.Opens)).obj
          (homModel S (pushBounded i B) I).obj).sc r).mapHomologyIso (forget₂ _ AddCommGrpCat)
        let eZ := (((moduleSections (⊤ : Z.Opens)).obj
          (homModel S B (asInjective L)).obj).sc r).mapHomologyIso (forget₂ _ AddCommGrpCat)
        let m := (underlyingSections (⊤ : P.Opens)).map e.hom ≫
          (globalSectionsPushIso i (homModel S B (asInjective L)).obj).hom
        h.hom (modelSectionMap D ⊤ (pushBounded i B) I r x) =
          modelSectionMap D ⊤ B (asInjective L) r
            (eZ.hom (HomologicalComplex.homologyMap m r (eP.inv x))) := by
  let F := forget₂ (ModuleCat Γ(P, ⊤)) AddCommGrpCat
  let G := forget₂ (ModuleCat Γ(Z, ⊤)) AddCommGrpCat
  let R := (moduleSections (⊤ : P.Opens)).obj (homModel S (pushBounded i B) I).obj
  let T := (moduleSections (⊤ : Z.Opens)).obj (homModel S B (asInjective L)).obj
  let eP := (R.sc r).mapHomologyIso F
  let eZ := (T.sc r).mapHomologyIso G
  let m := (underlyingSections (⊤ : P.Opens)).mapIso e ≪≫
    globalSectionsPushIso i (homModel S B (asInjective L)).obj
  haveI : IsIso (modelSectionMap D ⊤ (pushBounded i B) I r) :=
    C.computesOnModel ⊤ (pushBounded i B) I r
  haveI : IsIso (modelSectionMap D ⊤ B (asInjective L) r) :=
    C.computesOnModel ⊤ B (asInjective L) r
  let hP := F.mapIso (asIso (modelSectionMap D ⊤ (pushBounded i B) I r))
  let hZ := G.mapIso (asIso (modelSectionMap D ⊤ B (asInjective L) r))
  refine ⟨hP.symm ≪≫ eP.symm ≪≫ HomologicalComplex.homologyMapIso m r ≪≫ eZ ≪≫ hZ, ?_⟩
  intro x
  have hx : hP.inv (hP.hom x) = x := by
    exact congrArg (fun f : F.obj (R.homology r) ⟶ F.obj (R.homology r) => f x)
      hP.hom_inv_id
  change hZ.hom (eZ.hom (HomologicalComplex.homologyMap m.hom r
    (eP.inv (hP.inv (hP.hom x))))) = _
  rw [hx]
  rfl

end GlobalHomology


/-- The inclusion of the generated ideals lifts to free generator modules. -/
theorem exists_generator_map {R : Type u} [CommRing R] (x y : List R)
    (h : listIdeal x ≤ listIdeal y) :
    ∃ a : (Fin x.length → R) →ₗ[R] (Fin y.length → R), (listForm y).comp a = listForm x := by
  exact redundant_lift y x (fun _ ht => h (Ideal.subset_span ht))

/-- A generator comparison acts as the identity on the coefficient of
the Koszul degree-zero term, so it commutes with a common augmentation. -/
theorem generator_map_augmentation {R : Type u} [CommRing R] (x y : List R)
    (a : (Fin x.length → R) →ₗ[R] (Fin y.length → R)) (ha : (listForm y).comp a = listForm x)
    {M : Type u} [AddCommGroup M] [Module R M] (q : R →ₗ[R] M) :
    (chainMap (listForm x) (listForm y) a ha).f 0 ≫
      ModuleCat.ofHom (q.comp (exteriorPower.zeroEquiv R (Fin y.length → R)).toLinearMap) =
    ModuleCat.ofHom (q.comp (exteriorPower.zeroEquiv R (Fin x.length → R)).toLinearMap) := by
  apply ModuleCat.hom_ext
  change (q.comp (exteriorPower.zeroEquiv R (Fin y.length → R)).toLinearMap).comp
    (exteriorPower.map 0 a) = _
  rw [LinearMap.comp_assoc, exteriorPower.zeroEquiv_naturality]
  rfl

/-- The cohomology comparison given by an augmentation and a coefficient resolution. -/
def signedHomRoof {X : Scheme.{u}} {H : InternalMaps.{u}} (S : SignedModel H)
    {K A N I : Complex X} (a : K ⟶ A) (b : N ⟶ I)
    [QuasiIso (totalMap S a (𝟙 I))] [QuasiIso (totalMap S (𝟙 K) b)] (r : ℤ) :
    (totalObj S K N).homology r ≅ (totalObj S A I).homology r :=
  asIso (HomologicalComplex.homologyMap (totalMap S (𝟙 K) b) r) ≪≫
    (asIso (HomologicalComplex.homologyMap (totalMap S a (𝟙 I)) r)).symm

/-- Refining an augmented Koszul complex induces the same cohomology
identification, through the induced map of signed duals. -/
theorem signedHomRoof_naturality {X : Scheme.{u}} {H : InternalMaps.{u}} (S : SignedModel H)
    {K₁ K₂ A N I : Complex X} (a₁ : K₁ ⟶ A) (a₂ : K₂ ⟶ A) (b : N ⟶ I)
    [QuasiIso (totalMap S a₁ (𝟙 I))] [QuasiIso (totalMap S a₂ (𝟙 I))]
    [QuasiIso (totalMap S (𝟙 K₁) b)] [QuasiIso (totalMap S (𝟙 K₂) b)]
    (v : K₁ ⟶ K₂) (hv : v ≫ a₂ = a₁) (r : ℤ) :
    HomologicalComplex.homologyMap (totalMap S v (𝟙 N)) r ≫ (signedHomRoof S a₁ b r).hom =
      (signedHomRoof S a₂ b r).hom := by
  have square : totalMap S v (𝟙 N) ≫ totalMap S (𝟙 K₁) b =
      totalMap S (𝟙 K₂) b ≫ totalMap S v (𝟙 I) := by
    simp only [totalMap, ← Functor.map_comp]
    congr 1
  have triangle : totalMap S a₂ (𝟙 I) ≫ totalMap S v (𝟙 I) =
      totalMap S a₁ (𝟙 I) := by
    simp only [totalMap, ← Functor.map_comp]
    congr 1
    change ((a₂.op ≫ v.op), ((𝟙 I) ≫ 𝟙 I)) = (a₁.op, 𝟙 I)
    simp only [Category.id_comp, ← op_comp, hv]
  let E₁ := asIso (HomologicalComplex.homologyMap (totalMap S a₁ (𝟙 I)) r)
  let E₂ := asIso (HomologicalComplex.homologyMap (totalMap S a₂ (𝟙 I)) r)
  have htri : E₂.hom ≫ HomologicalComplex.homologyMap (totalMap S v (𝟙 I)) r = E₁.hom := by
    dsimp only [E₁, E₂, asIso_hom]
    rw [← HomologicalComplex.homologyMap_comp, triangle]
  have hsq :
      HomologicalComplex.homologyMap (totalMap S v (𝟙 N)) r ≫
        HomologicalComplex.homologyMap (totalMap S (𝟙 K₁) b) r =
      HomologicalComplex.homologyMap (totalMap S (𝟙 K₂) b) r ≫
        HomologicalComplex.homologyMap (totalMap S v (𝟙 I)) r := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, square]
  change HomologicalComplex.homologyMap (totalMap S v (𝟙 N)) r ≫
      HomologicalComplex.homologyMap (totalMap S (𝟙 K₁) b) r ≫ E₁.inv =
    HomologicalComplex.homologyMap (totalMap S (𝟙 K₂) b) r ≫ E₂.inv
  rw [← Category.assoc, hsq, Category.assoc]
  congr 1
  rw [← cancel_mono E₁.hom, Category.assoc, E₁.inv_hom_id, Category.comp_id, ← htri]
  simp

open Specs.SchemeFoundations.SignedHomOpenRestrictionComposition (roofIso)
open Specs.SchemeFoundations.AffineRegularImmersionKoszulModel in
private theorem affineKoszulFirst_quasiIso {X Z : Scheme.{u}} {i : Z ⟶ X}
    {U : X.affineOpens} {H : InternalMaps.{u}} {S : SignedModel H}
    {B : Presentation i U} {a : Augmentation B}
    {N : X.Modules} {I : InjectiveComplex X} {ρ : singleZero N ⟶ I.obj}
    (b : ResolutionComparison B a S ρ) :
    QuasiIso (SchemeFoundations.SignedHomOpenRestrictionComposition.affineKoszulFirst b) := by
  letI := b.precompose
  unfold SchemeFoundations.SignedHomOpenRestrictionComposition.affineKoszulFirst
  infer_instance


open Specs.SchemeFoundations.AffineRegularImmersionKoszulModel in
private def normalizedAffineRoof {X Z : Scheme.{u}} {i : Z ⟶ X}
    {U : X.affineOpens} {H : InternalMaps.{u}} {S : SignedModel H}
    {B : Presentation i U} {a : Augmentation B}
    {N : X.Modules} {I : InjectiveComplex X} {ρ : singleZero N ⟶ I.obj}
    (b : ResolutionComparison B a S ρ) (r : ℤ) :
    (signedDual S B N).homology r ≅
      ((restrictComplex U).obj (totalObj S (singleZero (closedUnit i)) I.obj)).homology r := by
  letI := affineKoszulFirst_quasiIso b
  letI := b.postcompose
  exact roofIso (totalMap S (𝟙 (koszul B)) b.coefficients)
    (SchemeFoundations.SignedHomOpenRestrictionComposition.affineKoszulFirst b) r

private def restrictedSignedRoof {X : Scheme.{u}} {H : InternalMaps.{u}} (S : SignedModel H)
    {K A N I T : Complex X} (a : K ⟶ A) (b : N ⟶ I) (e : T ≅ totalObj S A I)
    [QuasiIso (totalMap S a (𝟙 I))] [QuasiIso (totalMap S (𝟙 K) b)] (r : ℤ) :
    (totalObj S K N).homology r ≅ T.homology r :=
  roofIso (totalMap S (𝟙 K) b) (e.hom ≫ totalMap S a (𝟙 I)) r

open HomologicalComplex in
/-- Include the source comparison isomorphism in the first arrow of the roof. -/
private theorem roofHom_paste {V : Type*} [Category V] [Abelian V]
    {A A' B T : CochainComplex V ℤ} (e : A ≅ A') (a : A' ⟶ T) (b : B ⟶ T)
    (q : A ⟶ T) [QuasiIso a] [QuasiIso b] [QuasiIso q] (hq : q = e.hom ≫ a) (r : ℤ)
    {Q Q' : V} (j : A.homology r ≅ Q) (v : Q ≅ Q') :
    ((asIso (homologyMap b r) ≪≫ (asIso (homologyMap a r)).symm) ≪≫
      homologyMapIso e.symm r ≪≫ j ≪≫ v).hom =
    (asIso (homologyMap b r) ≪≫ (asIso (homologyMap q r)).symm).hom ≫ j.hom ≫ v.hom := by
  have hi : inv (homologyMap q r) = inv (homologyMap a r) ≫ homologyMap e.inv r := by
    apply IsIso.inv_eq_of_hom_inv_id
    have hm := congrArg (fun f => homologyMap f r) hq
    rw [hm, homologyMap_comp, Category.assoc, IsIso.hom_inv_id_assoc,
      ← homologyMap_comp, e.hom_inv_id, homologyMap_id]
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, homologyMapIso_hom, hi,
    Category.assoc]


private theorem restrictedSignedRoof_hom {X : Scheme.{u}} {H : InternalMaps.{u}} (S : SignedModel H)
    {K A N I T : Complex X} (a : K ⟶ A) (b : N ⟶ I) (e : T ≅ totalObj S A I)
    [QuasiIso (totalMap S a (𝟙 I))] [QuasiIso (totalMap S (𝟙 K) b)] (r : ℤ) :
    (restrictedSignedRoof S a b e r).hom =
      (signedHomRoof S a b r).hom ≫ HomologicalComplex.homologyMap e.inv r := by
  simpa only [restrictedSignedRoof, signedHomRoof, roofIso, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, asIso_hom, asIso_inv, HomologicalComplex.homologyMapIso_hom,
    Category.comp_id, Category.assoc] using
    (roofHom_paste e (totalMap S a (𝟙 I)) (totalMap S (𝟙 K) b) _ rfl r
      (Iso.refl _) (Iso.refl _)).symm

private theorem restrictedSignedRoof_naturality {X : Scheme.{u}}
    {H : InternalMaps.{u}} (S : SignedModel H)
    {K K' A N I T : Complex X} (a : K ⟶ A) (a' : K' ⟶ A)
    (b : N ⟶ I) (b' : N ⟶ I) (e : T ≅ totalObj S A I)
    [QuasiIso (totalMap S a (𝟙 I))] [QuasiIso (totalMap S a' (𝟙 I))]
    [QuasiIso (totalMap S (𝟙 K) b)] [QuasiIso (totalMap S (𝟙 K') b')]
    (f : (totalObj S K' N) ⟶ totalObj S K N) (r : ℤ)
    (h : HomologicalComplex.homologyMap f r ≫ (signedHomRoof S a b r).hom =
      (signedHomRoof S a' b' r).hom) :
    HomologicalComplex.homologyMap f r ≫ (restrictedSignedRoof S a b e r).hom =
      (restrictedSignedRoof S a' b' e r).hom := by
  rw [restrictedSignedRoof_hom, restrictedSignedRoof_hom, ← Category.assoc, h]

/-- A closed-source module vanishes when its direct image vanishes on
ambient charts covering the image. -/
theorem isZero_of_chart_pushforward {Z P : Scheme.{u}} {i : Z ⟶ P} [IsClosedImmersion i]
    {c : ℕ} {M : Z.Modules}
    (cover : ∀ z : Z, ∃ B : RegularChart i c, i z ∈ B.U.1)
    (localZero : ∀ B : RegularChart i c, IsZero ((chartRestriction B).obj ((push i).obj M))) :
    IsZero M := by
  let F : TopCat.Sheaf AddCommGrpCat.{u} Z := ⟨M.presheaf, M.isSheaf⟩
  have hF : IsZero F := (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero F).2 (by
    intro z
    obtain ⟨B, hz⟩ := cover z
    have hr : i z ∈ Set.range B.U.2.fromSpec := by
      rw [B.U.2.range_fromSpec]
      exact hz
    obtain ⟨x, hx⟩ := hr
    let N := (push i).obj M
    let e := (Scheme.Modules.restrictStalkNatIso B.U.2.fromSpec x).app N
    have hlocal : IsZero (((chartRestriction B).obj N).presheaf.stalk x) :=
      ((Scheme.Modules.toPresheaf _ ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map_isZero (localZero B))
    have hN : IsZero (N.presheaf.stalk (i z)) := by
      rw [← hx]
      exact hlocal.of_iso e.symm
    haveI := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
      AddCommGrpCat.{u} (IsClosedImmersion.isClosedEmbedding i).isInducing M.presheaf z
    exact hN.of_iso (asIso (M.presheaf.stalkPushforward AddCommGrpCat.{u} i.base z)).symm)
  apply (IsZero.iff_id_eq_zero M).mpr
  apply Scheme.Modules.hom_ext
  intro U
  have heq : (𝟙 F : F ⟶ F) = 0 := hF.eq_of_src _ _
  exact congrArg (fun f : F ⟶ F => f.hom.app (op U)) heq


section ClosedAdjunctionAssembly

open LineBundleSpecs
open private homUnitIso_onHomOn from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHomCochains

theorem closedAdjunction : closedAdjunctionType.{u} := by
  intro Z P i hi
  obtain ⟨A⟩ := ClosedImmersionAnnihilatorAdjunction.closedAdjunction i
  refine ⟨⟨A.right, A.adj, A.exactPush, A.additiveRight, A.counitInjective, A.counitImage⟩, ?_⟩
  intro H
  let H' : Specs.SchemeFoundations.DerivedSheafHomCochains.InternalMaps.{u} :=
    ⟨H.map, H.app⟩
  obtain ⟨F⟩ := ClosedImmersionAnnihilatorAdjunction.sheafHom A H'
  exact ⟨⟨F.iso, F.onSections, F.naturality, F.unitIso, F.unitIso_counit⟩⟩

private theorem closedHom_unit_eq {Z P : Scheme.{u}} {i : Z ⟶ P}
    {A : ClosedAdjunction i} {H : InternalMaps.{u}} (F : ClosedHom A H) (N : P.Modules) :
    (F.iso (unit Z) N).hom ≫ (push i).map (LineBundles.homUnitIso (A.right.obj N)).hom =
      (F.unitIso N).hom := by
  apply Scheme.Modules.hom_ext
  intro U
  ext a
  let T := (push i).obj (unit Z)
  haveI : IsIso (homToSheaf T N) := LineBundles.homSections P T N
  let e := (PresheafOfModules.evaluation P.ringCatSheaf.obj (op U)).mapIso
    (asIso (homToSheaf T N))
  obtain ⟨v, rfl⟩ : ∃ v : HomOn T N U, (homToSheaf T N).app (op U) v = a :=
    e.toLinearEquiv.surjective a
  obtain ⟨w, hw, hsec⟩ := F.onSections (unit Z) N U v
  apply A.counitInjective N U
  change (A.adj.counit.app N).app U
    ((LineBundles.homUnitIso (A.right.obj N)).hom.app (i ⁻¹ᵁ U)
      ((F.iso (unit Z) N).hom.app U ((homToSheaf _ _).app (op U) v))) =
    (A.adj.counit.app N).app U ((F.unitIso N).hom.app U ((homToSheaf _ _).app (op U) v))
  rw [hw, homUnitIso_onHomOn]
  exact (hsec (Over.mk (𝟙 U)) (1 : Γ(Z, i ⁻¹ᵁ U))).trans (F.unitIso_counit N U v).symm

private def exactDerivedIso {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    {F G : C ⥤ D} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] (e : F ≅ G) :
    F.mapDerivedCategory ≅ G.mapDerivedCategory :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    (F.mapHomologicalComplex _ ⋙ DerivedCategory.Q)
    (G.mapHomologicalComplex _ ⋙ DerivedCategory.Q) _ _
    (Functor.isoWhiskerRight (NatIso.mapHomologicalComplex e _) _)

private def topRestrictionEquivalence (X : Scheme.{u}) :
    X.Modules ≌ (⊤ : X.Opens).toScheme.Modules := by
  let U : X.Opens := ⊤
  let G := Scheme.Modules.restrictFunctor X.topIso.inv
  exact CategoryTheory.Equivalence.mk (onOpen U) G
    ((Scheme.Modules.restrictFunctorId (X := X)).symm ≪≫
      Scheme.Modules.restrictFunctorCongr (Scheme.toIso_inv_ι X).symm ≪≫
      Scheme.Modules.restrictFunctorComp X.topIso.inv U.ι)
    ((Scheme.Modules.restrictFunctorComp U.ι X.topIso.inv).symm ≪≫
      Scheme.Modules.restrictFunctorCongr (Scheme.ι_toIso_inv X) ≪≫
      Scheme.Modules.restrictFunctorId (X := U.toScheme))

private def topDerivedEquivalence (X : Scheme.{u}) :
    DC X ≌ DC (⊤ : X.Opens).toScheme := by
  let e := topRestrictionEquivalence X
  let F := onOpen (⊤ : X.Opens)
  let G := e.inverse
  haveI : G.IsEquivalence := inferInstanceAs e.inverse.IsEquivalence
  haveI : PreservesBinaryBiproducts G := preservesBinaryBiproducts_of_preservesBinaryProducts G
  haveI : G.Additive := Functor.additive_of_preservesBinaryBiproducts G
  have hu : 𝟭 X.Modules ≅ F ⋙ G := e.unitIso
  have hc : G ⋙ F ≅ 𝟭 (⊤ : X.Opens).toScheme.Modules := e.counitIso
  exact CategoryTheory.Equivalence.mk F.mapDerivedCategory G.mapDerivedCategory
    ((Functor.mapDerivedCategoryIdIso X.Modules).symm ≪≫ exactDerivedIso hu ≪≫
      (F.mapDerivedCategoryCompIso G).symm)
    (G.mapDerivedCategoryCompIso F ≪≫ exactDerivedIso hc ≪≫
      Functor.mapDerivedCategoryIdIso (⊤ : X.Opens).toScheme.Modules)

private def topShiftEquiv {X : Scheme.{u}} (B K : DC X) (r : ℤ) :
    (B ⟶ K⟦r⟧) ≃ ((onOpenDerived (⊤ : X.Opens)).obj B ⟶
      ((onOpenDerived (⊤ : X.Opens)).obj K)⟦r⟧) :=
  (topDerivedEquivalence X).fullyFaithfulFunctor.homEquiv.trans
    (Iso.homCongr (Iso.refl _) (((onOpenDerived (⊤ : X.Opens)).commShiftIso r).app K))

private theorem topShiftEquiv_apply {X : Scheme.{u}} {B K : DC X} (r : ℤ) (v : B ⟶ K⟦r⟧) :
    topShiftEquiv B K r v = restrictMorph ⊤ r v := by
  change (𝟙 _) ≫ (onOpenDerived (⊤ : X.Opens)).map v ≫ _ = _
  rw [Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
theorem homAdjunction : homAdjunctionType.{u} := by
  classical
  intro Z P i A H F S D C I L
  letI := A.additiveRight
  letI := A.exactPush
  choose e he using signedClosedHomIso F S L
  choose q hq using fun (B : BoundedComplex Z) (r : ℤ) =>
    hypercohomologyOfModelIso C L B (e B) r
  let J := asInjective L
  let B₀ := (singleBounded Z 0).obj (unit Z)
  let row := LocallyFreeDualTensorHom.unitSingleHomModel S J.obj
  let rowIso := row.iso ≪≫ (Functor.mapHomologicalComplexIdIso Z.Modules (.up ℤ)).app J.obj
  refine ⟨{
    complexIso := e
    component := he
    unitComplexIso := e B₀ ≪≫ (pushComplex i).mapIso rowIso
    unitComponent := ?_
    hyperIso := q
    hyperOnModel := ?_
    compares := ?_
  }⟩
  · intro r
    let K := (pushComplex i).obj (shapeSingle Z (unit Z))
    let t : CochainComplex.HomComplex.Triplet r := ⟨0, r, zero_add r⟩
    let πZ := (S.degreeIso B₀.obj J.obj r).hom ≫ Pi.π _ t
    let πP := (S.degreeIso K I.obj r).hom ≫ Pi.π _ t
    let a := (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (unit Z)).inv
    let mZ := H.map a (𝟙 (J.obj.X r))
    let mP := H.map ((push i).map a) (𝟙 (I.obj.X r))
    let uP := (F.iso (B₀.obj.X 0) (I.obj.X r)).hom
    let v := (LineBundles.homUnitIso (J.obj.X r)).hom
    have hr : rowIso.hom.f r = (πZ ≫ mZ) ≫ v := by
      have hrow := row.component r
      change row.iso.hom.f r ≫ (LineBundles.homUnitIso (J.obj.X r)).inv = πZ ≫ mZ at hrow
      change row.iso.hom.f r ≫ 𝟙 _ = _
      calc
        _ = (row.iso.hom.f r ≫ (LineBundles.homUnitIso (J.obj.X r)).inv) ≫ v := by
          rw [Category.assoc, show (LineBundles.homUnitIso (J.obj.X r)).inv ≫ v = 𝟙 _ from
            (LineBundles.homUnitIso (J.obj.X r)).inv_hom_id]
          rfl
        _ = _ := by rw [hrow]
    have hn := F.naturality a (𝟙 (I.obj.X r))
    rw [A.right.map_id] at hn
    change mP ≫ (F.iso (unit Z) (I.obj.X r)).hom = uP ≫ (push i).map mZ at hn
    have hproj : (e B₀).hom.f r ≫ (push i).map πZ = πP ≫ uP := he B₀ r t
    have hmap : (push i).map (rowIso.hom.f r) =
        (push i).map πZ ≫ (push i).map mZ ≫ (push i).map v := by
      rw [hr, Functor.map_comp, Functor.map_comp, Category.assoc]
    change (e B₀).hom.f r ≫ (push i).map (rowIso.hom.f r) =
      πP ≫ mP ≫ (F.unitIso (I.obj.X r)).hom
    calc
      _ = ((e B₀).hom.f r ≫ (push i).map πZ) ≫
          (push i).map mZ ≫ (push i).map v := by rw [hmap, Category.assoc]
      _ = πP ≫ (uP ≫ (push i).map mZ) ≫ (push i).map v := by
          rw [hproj]
          simp only [Category.assoc]
      _ = _ := by
        rw [← hn, Category.assoc, Category.assoc]
        have hunit : (F.iso (unit Z) (I.obj.X r)).hom ≫ (push i).map v =
            (F.unitIso (I.obj.X r)).hom := closedHom_unit_eq F (I.obj.X r)
        rw [hunit]
        simp only [πP, Category.assoc]
  · intro B r
    exact ⟨globalSectionsPushIso i (homModel S B J).obj, fun _ _ => rfl, hq B r⟩
  · intro B r f x
    dsimp only
    intro hx
    let eB := (push i).mapDerivedCategoryFactors.app B.obj
    let eI := injectiveQIso I
    let eJ := injectiveQIso J
    let Fd := pushDerived A
    let sZ := shiftFunctor (DC Z) r
    let sP := shiftFunctor (DC P) r
    let hZ := C.comparison ⊤ ((boundedQ Z).obj B) ((injectiveQ Z).obj J) r
      ((q B r).hom x)
    obtain ⟨z, hz⟩ :=
      (topShiftEquiv (DerivedCategory.Q.obj B.obj)
        (DerivedCategory.Plus.ι.obj ((injectiveQ Z).obj J)) r).surjective hZ
    let v : DerivedCategory.Q.obj B.obj ⟶ (DerivedCategory.Q.obj J.obj)⟦r⟧ :=
      z ≫ sZ.map eJ.hom
    have hv : v ≫ sZ.map eJ.inv = z := by
      change (z ≫ sZ.map eJ.hom) ≫ sZ.map eJ.inv = z
      rw [Category.assoc, ← sZ.map_comp, Iso.hom_inv_id, sZ.map_id, Category.comp_id]
    have hZ' : hZ = restrictMorph ⊤ r (v ≫ sZ.map eJ.inv) := by
      rw [hv]
      exact hz.symm.trans (topShiftEquiv_apply r z)
    have hP := ClosedImmersionDerivedHomSections.compares i A.right A.adj C I
      L.injective B r F.iso F.onSections (e B) (he B)
      (globalSectionsPushIso i (homModel S B J).obj) (fun _ _ => rfl)
      (q B r) (hq B r) x v hZ'
    have hP' :
        C.comparison ⊤ ((boundedQ P).obj (pushBounded i B)) ((injectiveQ P).obj I) r x =
        restrictMorph ⊤ r (eB.inv ≫ (L.homEquiv (DerivedCategory.Q.obj B.obj) r).symm v ≫
          sP.map eI.inv) := by
      let d := (push i).mapDerivedCategoryFactors.hom.app J.obj ≫
        DerivedCategory.Q.map
          (Specs.SchemeFoundations.ClosedImmersionDerivedHomSections.complexCounit A.adj I.obj)
      let shiftIso := (Fd.commShiftIso r).hom.app (DerivedCategory.Q.obj J.obj)
      have hc : C.comparison ⊤ ((boundedQ P).obj (pushBounded i B)) ((injectiveQ P).obj I) r x =
          restrictMorph ⊤ r (eB.inv ≫ Fd.map v ≫ shiftIso ≫ sP.map (d ≫ eI.inv)) := by
        change _ = restrictMorph ⊤ r (eB.inv ≫ Fd.map v ≫ shiftIso ≫
          sP.map ((push i).mapDerivedCategoryFactors.hom.app J.obj ≫
            DerivedCategory.Q.map
              (Specs.SchemeFoundations.ClosedImmersionDerivedHomSections.complexCounit A.adj I.obj) ≫
            eI.inv)) at hP
        simpa only [d, Category.assoc] using hP
      rw [L.inv_eq]
      change _ = restrictMorph ⊤ r (eB.inv ≫ (Fd.map v ≫ shiftIso ≫ sP.map d) ≫ sP.map eI.inv)
      rw [sP.map_comp d eI.inv] at hc
      simpa only [Category.assoc] using hc
    have heq : f = (L.homEquiv (DerivedCategory.Q.obj B.obj) r).symm v := by
      apply (cancel_mono (sP.map eI.inv)).mp
      apply (cancel_epi eB.inv).mp
      have ht := (topShiftEquiv (DerivedCategory.Q.obj (pushBounded i B).obj)
        (DerivedCategory.Plus.ι.obj ((injectiveQ P).obj I)) r).injective
      apply ht
      rw [topShiftEquiv_apply, topShiftEquiv_apply]
      simpa only [Category.assoc] using hx.symm.trans hP'
    have h' : L.homEquiv (DerivedCategory.Q.obj B.obj) r f = v := by
      rw [heq, AddEquiv.apply_symm_apply]
    rw [h']
    exact hZ'

end ClosedAdjunctionAssembly


section DualizingAssembly

open LineBundleSpecs
open Specs.SchemeFoundations.SmoothEmbeddingAdjunction

private abbrev locallyFreeTensorData {X : Scheme.{u}} (H : InternalMaps.{u})
    (E : X.Modules) (hE : IsFiniteLocallyFree E) :=
  SchemeFoundations.LocallyFreeDualTensorHom.dualTensor H E hE

/-- Express the finite locally free tensor comparison in the dualizing interface. -/
private def dualTensorComparison {X : Scheme.{u}} (H : InternalMaps.{u})
    (E : X.Modules) (hE : IsFiniteLocallyFree E) : DualTensor H E :=
  let O := locallyFreeTensorData H E hE
  { homFunctor := O.homFunctor
    additive := O.additive
    objIso := O.comparison.objIso
    homMap := O.comparison.homMap
    exactLimits := O.exactLimits
    exactColimits := O.exactColimits
    iso := fun N => O.tensorIso.app N ≪≫ O.comparison.objIso N
    evaluates := O.evaluates }

private abbrev dualTensorRow {X : Scheme.{u}} {H : InternalMaps.{u}} (S : SignedModel H)
    (E : X.Modules) (hE : IsFiniteLocallyFree E) (J : Complex X) :=
  let O := locallyFreeTensorData H E hE
  letI := O.additive
  SchemeFoundations.LocallyFreeDualTensorHom.singleHomModel S E O.homFunctor O.comparison J

set_option maxHeartbeats 800000 in
/-- Apply the exact Hom from a finite locally free coefficient sheaf to the
dualizing complex and transport the result through the signed Hom model. -/
private def dualizingComparisonOfShift
    {Z P T : Scheme.{u}} {i : Z ⟶ P} {p : P ⟶ T}
    {A : ClosedAdjunction i} {H : InternalMaps.{u}} (F : ClosedHom A H)
    {S : SignedModel H} {D : DerivedModel H S} {C : SectionsComparison D}
    {I : InjectiveComplex P} {L : InjectiveAdjunction A I}
    (G : HomAdjunction F C L) (n d : ℕ)
    (s : (DerivedCategory.Q.obj (asInjective L).obj)⟦(n : ℤ)⟧ ≅
      ((single Z).obj (ωZ i p d))⟦(d : ℤ)⟧) :
    DualizingComparison (p := p) F G n d := by
  refine {
    shifted := s
    compare := ?_
    dualTensor := dualTensorComparison H
    tensorModel := fun E hE =>
      letI := (locallyFreeTensorData H E hE).additive
      (dualTensorRow S E hE (asInjective L).obj).iso
    tensorModel_component := fun E hE =>
      letI := (locallyFreeTensorData H E hE).additive
      (dualTensorRow S E hE (asInjective L).obj).component
    compare_eq := ?_
    empty := fun h E => letI := h; emptyModel D L E }
  · intro E hE
    let B := (singleBounded Z 0).obj E
    let O := dualTensorComparison H E hE
    letI := O.additive
    letI := O.exactLimits
    letI := O.exactColimits
    letI := A.exactPush
    let e₁ := DerivedCategory.Plus.ι.mapIso ((D.model P).app (op (pushBounded i B), I)) ≪≫
      (DerivedCategory.Plus.QCompιIso P.Modules).app (homModel S (pushBounded i B) I)
    letI := (locallyFreeTensorData H E hE).additive
    let e₂ := DerivedCategory.Q.mapIso (G.complexIso B ≪≫
      (pushComplex i).mapIso (dualTensorRow S E hE (asInjective L).obj).iso)
    let J := (asInjective L).obj
    let JQ := DerivedCategory.Q.obj J
    let U := (single Z).obj (ωZ i p d)
    let e₃ := ((push i).mapDerivedCategoryFactors.app
      ((O.homFunctor.mapHomologicalComplex (.up ℤ)).obj J)).symm ≪≫
      (pushDerived A).mapIso (O.homFunctor.mapDerivedCategoryFactors.app J).symm
    let e₄ := (((pushDerived A).commShiftIso (n : ℤ)).symm.app
      (O.homFunctor.mapDerivedCategory.obj JQ)) ≪≫
      (pushDerived A).mapIso ((O.homFunctor.mapDerivedCategory.commShiftIso (n : ℤ)).symm.app JQ)
    let e₅ := (pushDerived A).mapIso (O.homFunctor.mapDerivedCategory.mapIso s)
    let e₆ := (pushDerived A).mapIso (((O.homFunctor.mapDerivedCategory.commShiftIso (d : ℤ)).app U) ≪≫
      (shiftFunctor _ (d : ℤ)).mapIso
        ((O.homFunctor.mapDerivedCategorySingleFunctor 0).app (ωZ i p d) ≪≫
          (single Z).mapIso (O.objIso (ωZ i p d) ≪≫ (O.iso (ωZ i p d)).symm)))
    let e₇ := ((pushDerived A).commShiftIso (d : ℤ)).app
        ((single Z).obj (tensor (dual E) (ωZ i p d))) ≪≫
      (shiftFunctor _ (d : ℤ)).mapIso (viaPushSingle A (tensor (dual E) (ωZ i p d)))
    exact (shiftFunctor _ (n : ℤ)).mapIso (e₁ ≪≫ e₂ ≪≫ e₃) ≪≫
      e₄ ≪≫ e₅ ≪≫ e₆ ≪≫ e₇
  · intro E hE
    rfl

/-- Given the regular-immersion cohomology calculation, normalize the shift
and assemble the derived comparison, including the empty-source case. -/
theorem dualizingComparisonOfPurity
    {Z P T : Scheme.{u}} {i : Z ⟶ P} [IsClosedImmersion i] {p : P ⟶ T}
    {A : ClosedAdjunction i} {H : InternalMaps.{u}} {F : ClosedHom A H}
    {S : SignedModel H} {D : DerivedModel H S} {C : SectionsComparison D}
    {I : InjectiveComplex P} {L : InjectiveAdjunction A I}
    (G : HomAdjunction F C L) (n d : ℕ) (ρ : shapeSingle P (ωP p n) ⟶ I.obj)
    (purity : Nonempty Z → Nonempty (RegularPurity (p := p) F G n d ρ)) :
    ∃ K : DualizingComparison (p := p) F G n d,
      ∀ (_ : Nonempty Z), ∃ R : RegularPurity (p := p) F G n d ρ,
        ∃ e : DerivedCategory.Q.obj (asInjective L).obj ≅
            (singleIn (X := Z) ((n-d : ℕ) : ℤ)).obj (ωZ i p d),
          RealizesHomology (R.quotientIso ≪≫ R.topForm) e ∧
          K.shifted = (shiftFunctor _ (n : ℤ)).mapIso e ≪≫
            concentratedShift R.dim_le (ωZ i p d) := by
  by_cases hZ : Nonempty Z
  · obtain ⟨R⟩ := purity hZ
    obtain ⟨e, s, he, hs⟩ :=
      shiftedSingleComparison R.dim_le (R.quotientIso ≪≫ R.topForm) R.vanish
    exact ⟨dualizingComparisonOfShift F G n d s, fun _ => ⟨R, e, he, hs⟩⟩
  · letI : IsEmpty Z := not_nonempty_iff.mp hZ
    have hJ := (emptyModel D L (unit Z)).1
    have hω := (single Z).map_isZero (isZero_module_of_empty (ωZ i p d))
    let s := ((shiftFunctor _ (n : ℤ)).map_isZero hJ).iso
      ((shiftFunctor _ (d : ℤ)).map_isZero hω)
    exact ⟨dualizingComparisonOfShift F G n d s, fun h => (hZ h).elim⟩

end DualizingAssembly


section DeterminantTopForm

open LineBundleSpecs
open Specs.SchemeFoundations.SmoothEmbeddingAdjunction
open Specs.SchemeFoundations.RelativeDifferentialSheaf
open Specs.SchemeFoundations.ConormalDifferentialSequence

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

private def determinantTopForm {Z P T : Scheme.{u}} {i : Z ⟶ P} [IsClosedImmersion i]
    {p : P ⟶ T} {n d : ℕ} {q : ConormalSequence i p}
    (a : DeterminantComparison i p q n d)
    (e : dual (exteriorPower (conormal i) (n-d)) ≅ exteriorPower (dual (conormal i)) (n-d)) :
    determinantLine i p n (n-d) ≅ ωZ i p d :=
  LineBundles.tensorIso a.pullbackForms e ≪≫ a.cancelConormal

private theorem determinantTopForm_section {Z P T : Scheme.{u}} {i : Z ⟶ P} [IsClosedImmersion i]
    {p : P ⟶ T} {n d : ℕ} {q : ConormalSequence i p}
    (a : DeterminantComparison i p q n d)
    (e : dual (exteriorPower (conormal i) (n-d)) ≅ exteriorPower (dual (conormal i)) (n-d))
    (U : Z.Opens) (s : Γ((Scheme.Modules.pullback i).obj (ωP p n), U))
    (t : Γ(dual (exteriorPower (conormal i) (n-d)), U)) :
    (determinantTopForm a e).hom.app U (tensorSection _ _ U s t) =
      a.cancelConormal.hom.app U (tensorSection _ _ U (a.pullbackForms.hom.app U s)
        (e.hom.app U t)) := by
  change a.cancelConormal.hom.app U
       ((LineBundles.tensorMap a.pullbackForms.hom e.hom).app U (tensorSection _ _ U s t)) = _
  rw [LineBundles.tensorMap_section] <;> rfl

end DeterminantTopForm


section ExteriorDual

open Module LineBundleSpecs
open Specs.SchemeFoundations.RelativeDifferentialSheaf
open private shrinkFrame topBasis homSectionIso dualSectionsEquiv dualSectionsEquiv_apply
  dualSectionsEquiv_restrict dualFrame wedgeEquiv wedgeEquiv_apply restrict_wedge evaluateDual
  exteriorLinearEquiv CoverLinearEquiv CoverLinearEquiv.mk gluedHom isIso_gluedHom gluedValue
  gluedValue_restrict coverPart coverPartInclusion coverPart_covers restrict_homToSheaf eval_restrict
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DeterminantExactSequence

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {X : Scheme.{u}} {M : X.Modules} {U : X.Opens} {n : ℕ}

private def determinantFrame (b : LocalFrame M U n) : LocalFrame (exteriorPower M n) U 1 :=
  Classical.choose (SchemeFoundations.exteriorPower_hasDeterminantFrame
    M U n b)

private theorem determinantFrame_top (b : LocalFrame M U n) :
    topBasis (determinantFrame b) 0 = exteriorProduct M n U (topBasis b) :=
  Classical.choose_spec
    (SchemeFoundations.exteriorPower_hasDeterminantFrame M U n b)
    (Over.mk (𝟙 U))

private theorem exteriorProduct_spans (b : LocalFrame M U n) (s : Γ(exteriorPower M n, U)) :
    ∃ r : Γ(X, U), s = r • exteriorProduct M n U (topBasis b) := by
  let B := topBasis (determinantFrame b)
  refine ⟨B.repr s 0, ?_⟩
  rw [← determinantFrame_top b]
  simpa only [Fin.sum_univ_one] using (B.sum_repr s).symm

private theorem dualSections_apply_eq (b b' : LocalFrame M U n)
    (a : Γ(dual M, U)) :
    dualSectionsEquiv b a = dualSectionsEquiv b' a := by
  obtain ⟨l, hl⟩ := (homSectionIso M (unit X) U).toLinearEquiv.surjective a
  change (homToSheaf M (unit X)).app (op U) l = a at hl
  rw [← hl, dualSectionsEquiv_apply, dualSectionsEquiv_apply]

private theorem dualExterior_ext (b : LocalFrame M U n)
    (g h : Γ(dual (exteriorPower M n), U))
    (e : dualSectionsEquiv (determinantFrame b) g (exteriorProduct M n U (topBasis b)) =
      dualSectionsEquiv (determinantFrame b) h (exteriorProduct M n U (topBasis b))) : g = h := by
  apply (dualSectionsEquiv (determinantFrame b)).injective
  apply (topBasis (determinantFrame b)).ext
  intro j
  have hj : j = 0 := Subsingleton.elim _ _
  rw [hj, determinantFrame_top]
  exact e

private def exteriorPairingEquiv (b : LocalFrame M U n) :
    (⋀[Γ(X, U)]^n (Module.Dual Γ(X, U) Γ(M, U))) ≃ₗ[Γ(X, U)]
      Module.Dual Γ(X, U) (⋀[Γ(X, U)]^n Γ(M, U)) := by
  letI := Module.Free.of_basis (topBasis b)
  letI := Module.Finite.of_basis (topBasis b)
  exact LinearEquiv.ofBijective _ (_root_.exteriorPower.bijective_pairingDual (R := Γ(X, U))
    (M := Γ(M, U)) (n := n))

private def exteriorDualLocal (b : LocalFrame M U n) :
    Γ(exteriorPower (dual M) n, U) ≃ₗ[Γ(X, U)] Γ(dual (exteriorPower M n), U) :=
  (wedgeEquiv (dualFrame b)).symm ≪≫ₗ
    exteriorLinearEquiv n (dualSectionsEquiv b) ≪≫ₗ
    exteriorPairingEquiv b ≪≫ₗ (wedgeEquiv b).symm.dualMap ≪≫ₗ
    (dualSectionsEquiv (determinantFrame b)).symm

private theorem exteriorDualLocal_value (b : LocalFrame M U n)
    (a : Fin n → Γ(dual M, U)) (v : Fin n → Γ(M, U)) :
    dualSectionsEquiv (determinantFrame b)
        (exteriorDualLocal b (exteriorProduct (dual M) n U a)) (exteriorProduct M n U v) =
      (Matrix.of (fun j k : Fin n ↦ dualSectionsEquiv b (a j) (v k))).det := by
  rw [← wedgeEquiv_apply (dualFrame b) a, ← wedgeEquiv_apply b v]
  simp only [exteriorDualLocal, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.symm_apply_apply, LinearEquiv.dualMap_apply]
  change _root_.exteriorPower.pairingDual _ _ _
    (_root_.exteriorPower.map n (dualSectionsEquiv b).toLinearMap
      (_root_.exteriorPower.ιMulti _ _ a)) (_root_.exteriorPower.ιMulti _ _ v) = _
  rw [_root_.exteriorPower.map_apply_ιMulti, _root_.exteriorPower.pairingDual_ιMulti_ιMulti]
  exact Matrix.det_transpose (Matrix.of (fun j k ↦ dualSectionsEquiv b (a j) (v k)))

private theorem exteriorDualLocal_agree (b b' : LocalFrame M U n)
    (s : Γ(exteriorPower (dual M) n, U)) :
    exteriorDualLocal b s = exteriorDualLocal b' s := by
  obtain ⟨r, rfl⟩ := exteriorProduct_spans (dualFrame b) s
  rw [(exteriorDualLocal b).map_smul, (exteriorDualLocal b').map_smul]
  apply congrArg (fun z : Γ(dual (exteriorPower M n), U) => r • z)
  apply dualExterior_ext b
  rw [exteriorDualLocal_value b,
    dualSections_apply_eq (determinantFrame b) (determinantFrame b'), exteriorDualLocal_value b']
  rfl

private theorem determinant_restrict {V : X.Opens} (i : V ⟶ U)
    (b : LocalFrame M U n) (c : LocalFrame M V n)
    (a : Fin n → Γ(dual M, U)) (v : Fin n → Γ(M, U)) :
    (Matrix.of (fun j k : Fin n ↦ dualSectionsEquiv c
      ((dual M).val.map i.op (a j)) (M.val.map i.op (v k)))).det =
    X.presheaf.map i.op (Matrix.of (fun j k : Fin n ↦ dualSectionsEquiv b (a j) (v k))).det := by
  rw [RingHom.map_det]
  congr 1
  ext j k
  exact dualSectionsEquiv_restrict i b c (a j) (v k)

private theorem exteriorDualLocal_restrict {V : X.Opens} (i : V ⟶ U)
    (b : LocalFrame M U n) (c : LocalFrame M V n)
    (s : Γ(exteriorPower (dual M) n, U)) :
    (dual (exteriorPower M n)).val.map i.op (exteriorDualLocal b s) =
      exteriorDualLocal c ((exteriorPower (dual M) n).val.map i.op s) := by
  obtain ⟨r, rfl⟩ := exteriorProduct_spans (dualFrame b) s
  let a := topBasis (dualFrame b)
  change (dual (exteriorPower M n)).presheaf.map i.op
      (exteriorDualLocal b (r • exteriorProduct (dual M) n U a)) =
    exteriorDualLocal c ((exteriorPower (dual M) n).presheaf.map i.op
      (r • exteriorProduct (dual M) n U a))
  rw [(exteriorDualLocal b).map_smul, (dual (exteriorPower M n)).map_smul i,
    (exteriorPower (dual M) n).map_smul i, (exteriorDualLocal c).map_smul]
  apply congrArg (fun z : Γ(dual (exteriorPower M n), V) => X.presheaf.map i.op r • z)
  change (dual (exteriorPower M n)).val.map i.op
      (exteriorDualLocal b (exteriorProduct (dual M) n U a)) =
    exteriorDualLocal c ((exteriorPower (dual M) n).val.map i.op (exteriorProduct (dual M) n U a))
  rw [restrict_wedge]
  let c' := shrinkFrame b (leOfHom i)
  apply dualExterior_ext c'
  let j : (Over.mk i : Over U) ⟶ Over.mk (𝟙 U) := Over.homMk i
  have hv : (fun k ↦ M.val.map i.op (topBasis b k)) = topBasis c' := by
    funext k
    exact b.map_basis j k
  rw [← hv, ← restrict_wedge i n (topBasis b), dualSectionsEquiv_restrict i (determinantFrame b)]
  rw [restrict_wedge, exteriorDualLocal_value b,
    dualSections_apply_eq (determinantFrame c') (determinantFrame c), exteriorDualLocal_value c]
  exact (determinant_restrict i b c a (topBasis b)).symm

private def exteriorDualOpen (h : IsLocallyFreeOfRank M n) (x : X) : X.Opens :=
  Classical.choose (h x)

private def exteriorDualFrame (h : IsLocallyFreeOfRank M n) (x : X) :
    LocalFrame M (exteriorDualOpen h x) n :=
  Classical.choice (Classical.choose_spec (h x)).2

private def exteriorDualCover (h : IsLocallyFreeOfRank M n) :
    CoverLinearEquiv (exteriorPower (dual M) n) (dual (exteriorPower M n)) :=
  CoverLinearEquiv.mk (exteriorDualOpen h) (fun x => (Classical.choose_spec (h x)).1)
    (fun x _ hV => exteriorDualLocal (shrinkFrame (exteriorDualFrame h x) hV))
    (fun _ _ _ _ _ s => exteriorDualLocal_restrict _ _ _ s)
    (fun _ _ _ _ _ s => exteriorDualLocal_agree _ _ s)

private theorem exteriorDualComparison (h : IsLocallyFreeOfRank M n) :
    ∃ e : dual (exteriorPower M n) ≅ exteriorPower (dual M) n,
      ∀ (V : X.Opens) (v : Fin n → Γ(M, V)) (a : Fin n → HomOn M (unit X) V),
        ∃ b : HomOn (exteriorPower M n) (unit X) V,
          e.inv.app V (exteriorProduct (dual M) n V
            (fun j => (homToSheaf _ _).app (op V) (a j))) =
              (homToSheaf _ _).app (op V) b ∧
          b.val.apply (Over.mk (𝟙 V)) (exteriorProduct M n V v) =
            (show Matrix (Fin n) (Fin n) Γ(X, V) from
              fun j k => (a j).val.apply (Over.mk (𝟙 V)) (v k)).det := by
  let D := exteriorDualCover h
  let f := gluedHom D
  have : IsIso f := isIso_gluedHom D
  refine ⟨(asIso f).symm, ?_⟩
  intro V v a
  let a' (j : Fin n) := (homToSheaf M (unit X)).app (op V) (a j)
  let w := exteriorProduct (dual M) n V a'
  obtain ⟨b, hb⟩ := (homSectionIso (exteriorPower M n) (unit X) V).toLinearEquiv.surjective
    (f.app V w)
  change (homToSheaf _ _).app (op V) b = f.app V w at hb
  refine ⟨b, hb.symm, ?_⟩
  let d : Matrix (Fin n) (Fin n) Γ(X, V) := Matrix.of (fun j k ↦ evaluateDual M V (a j) (v k))
  change evaluateDual (exteriorPower M n) V b (exteriorProduct M n V v) = d.det
  apply TopCat.Sheaf.eq_of_locally_eq' ((SheafOfModules.toSheaf X.ringCatSheaf).obj (unit X))
    (coverPart D V) V (coverPartInclusion D V) (coverPart_covers D V)
  intro x
  let W := coverPart D V x
  let i : W ⟶ V := coverPartInclusion D V x
  let c := shrinkFrame (exteriorDualFrame h x) (V := W) inf_le_right
  let k := exteriorDualLocal c
  have hh := gluedValue_restrict D i x inf_le_right w
  change (dual (exteriorPower M n)).val.map i.op (f.app V w) =
    k ((exteriorPower (dual M) n).val.map i.op w) at hh
  rw [← hb, restrict_homToSheaf, show w = exteriorProduct (dual M) n V a' from rfl,
    restrict_wedge] at hh
  change X.presheaf.map i.op
    (evaluateDual (exteriorPower M n) V b (exteriorProduct M n V v)) =
    X.presheaf.map i.op d.det
  rw [← eval_restrict, restrict_wedge (M := M), RingHom.map_det]
  rw [← dualSectionsEquiv_apply (determinantFrame c), hh]
  refine (exteriorDualLocal_value c (fun j ↦ (dual M).val.map i.op (a' j))
    (fun j ↦ M.val.map i.op (v j))).trans ?_
  apply congrArg Matrix.det
  ext j k
  change dualSectionsEquiv c ((dual M).val.map i.op (a' j)) (M.val.map i.op (v k)) =
    X.presheaf.map i.op (evaluateDual M V (a j) (v k))
  rw [show a' j = (homToSheaf _ _).app (op V) (a j) from rfl, restrict_homToSheaf,
    dualSectionsEquiv_apply]
  exact eval_restrict i (a j) (v k)

end ExteriorDual


section TensorFrameSections

open SchemeFoundations.LineBundleSpecs
open Specs.SchemeFoundations.RelativeDifferentialSheaf (LocalFrame)
open Module MonoidalCategory
open scoped TensorProduct

open private CommModules extendPresheaf extendPresheaf_fac sheafifyAdj isIso_sectionMap_iff
  sectionMap_top sectionOnOpen_tensor from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

set_option backward.isDefEq.respectTransparency false in
private theorem tensorUnitRight_section {X : Scheme.{u}} (A : X.Modules) (U : X.Opens)
    (s : Γ(A, U)) (r : Γ(X, U)) :
    (LineBundles.tensorUnitRight A).hom.app U (tensorSection A (unit X) U s r) = r • s := by
  letI : MonoidalCategory (CommModules X) :=
    PresheafOfModulesOfCommRing.monoidalCategory (R := X.presheaf)
  let a : tensorPresheaf A (unit X) ⟶ A.val := (ρ_ (show CommModules X from A.val)).hom
  have h : (LineBundles.tensorUnitRight A).hom = extendPresheaf a :=
    (Adjunction.homEquiv_counit (sheafifyAdj X) (tensorPresheaf A (unit X)) A a).symm
  have hfac := extendPresheaf_fac a
  rw [h]
  exact congr($(hfac).app (op U) (s ⊗ₜ[Γ(X, U)] r))

set_option backward.isDefEq.respectTransparency false in
private theorem frame_isIso_sectionMap {X : Scheme.{u}} {B : X.Modules} {U : X.Opens}
    (b : LocalFrame B U 1) : IsIso (sectionMap (b.basis (Over.mk (𝟙 U)) 0)) := by
  apply (isIso_sectionMap_iff _).mpr
  intro V h
  have hr : restrictSection (homOfLE h) (b.basis (Over.mk (𝟙 U)) 0) =
      b.basis (Over.mk (homOfLE h)) 0 :=
    b.map_basis (Over.homMk (homOfLE h) :
      Over.mk (homOfLE h) ⟶ Over.mk (𝟙 U)) 0
  simp only [hr]
  let q := b.basis (Over.mk (homOfLE h))
  let e : Γ(X, V) ≃ₗ[Γ(X, V)] Γ(B, V) :=
    (LinearEquiv.funUnique (Fin 1) Γ(X, V) Γ(X, V)).symm ≪≫ₗ q.equivFun.symm
  have he (r : Γ(X, V)) : e r = r • q 0 := by
    change q.equivFun.symm (fun _ ↦ r) = _
    rw [Basis.equivFun_symm_apply, Fin.sum_univ_one]
  change Function.Bijective (fun r : Γ(X, V) ↦ r • q 0)
  simpa only [← he] using e.bijective

private theorem sectionOnOpen_bijective {X : Scheme.{u}} {M : X.Modules} {U : X.Opens} :
    Function.Bijective (sectionOnOpen (M := M) (U := U)) := by
  let h : U.ι ''ᵁ (⊤ : U.toScheme.Opens) = U := by simp
  let e := M.presheaf.mapIso (eqToIso h).op ≪≫ (M.restrictAppIso U.ι ⊤).symm
  exact ConcreteCategory.bijective_of_isIso e.hom

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
private theorem tensorWithFrame_bijective {X : Scheme.{u}} {A B : X.Modules} {U : X.Opens}
    (b : LocalFrame B U 1) :
    Function.Bijective (fun s : Γ(A, U) ↦ tensorSection A B U s (b.basis (Over.mk (𝟙 U)) 0)) := by
  let t : Γ(B, U) := b.basis (Over.mk (𝟙 U)) 0
  let eB := @asIso _ _ _ _ (sectionMap t) (frame_isIso_sectionMap b)
  let AR := A.restrict U.ι
  let c := LineBundles.tensorUnitRight AR
  let e := c.symm ≪≫ LineBundles.tensorIso (Iso.refl AR) eB ≪≫
    (LineBundles.tensorRestrictIso U.ι A B).symm
  have hc (s : Γ(AR, (⊤ : U.toScheme.Opens))) :
      c.inv.app ⊤ s = tensorSection AR (unit U.toScheme) ⊤ s (1 : Γ(U.toScheme, ⊤)) := by
    apply (ConcreteCategory.bijective_of_isIso (c.hom.app ⊤)).injective
    change (c.inv ≫ c.hom).app ⊤ s = _
    rw [c.inv_hom_id, tensorUnitRight_section, Scheme.Modules.Hom.id_app,
      ConcreteCategory.id_apply, one_smul]
  have he (s : Γ(A, U)) :
      e.hom.app ⊤ (sectionOnOpen s) = sectionOnOpen (tensorSection A B U s t) := by
    change (LineBundles.tensorRestrictIso U.ι A B).inv.app ⊤
      ((LineBundles.tensorMap (𝟙 AR) (sectionMap t)).app ⊤
        (c.inv.app ⊤ (sectionOnOpen s))) = _
    rw [hc, LineBundles.tensorMap_section, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply,
      sectionMap_top]
    exact sectionOnOpen_tensor s t
  have hcomp : Function.Bijective (fun s : Γ(A, U) ↦
      sectionOnOpen (tensorSection A B U s t)) := by
    have h := (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).comp
      (sectionOnOpen_bijective (M := A) (U := U))
    exact (show (⇑(e.hom.app ⊤) ∘ sectionOnOpen) =
        (fun s : Γ(A, U) ↦ sectionOnOpen (tensorSection A B U s t)) from funext he) ▸ h
  refine ⟨fun a b hab ↦ hcomp.injective (congrArg sectionOnOpen hab), fun y ↦ ?_⟩
  obtain ⟨s, hs⟩ := hcomp.surjective (sectionOnOpen y)
  exact ⟨s, (sectionOnOpen_bijective (M := tensor A B) (U := U)).injective hs⟩

/-- A frame of the second factor identifies the sections of its tensor product
with the sections of the first factor. -/
private def tensorWithFrameSections {X : Scheme.{u}} {A B : X.Modules} {U : X.Opens}
    (b : LocalFrame B U 1) : Γ(A, U) ≃ₗ[Γ(X, U)] Γ(tensor A B, U) :=
  let f : Γ(A, U) →ₗ[Γ(X, U)] Γ(tensor A B, U) :=
    ((tensorToSheaf A B).app (op U)).hom.comp ((TensorProduct.mk Γ(X, U) Γ(A, U) Γ(B, U)).flip
      (b.basis (Over.mk (𝟙 U)) 0))
  LinearEquiv.ofBijective f (tensorWithFrame_bijective (A := A) b)

private theorem tensorWithFrameSections_apply {X : Scheme.{u}} {A B : X.Modules} {U : X.Opens}
    (b : LocalFrame B U 1) (s : Γ(A, U)) :
    tensorWithFrameSections b s = tensorSection A B U s (b.basis (Over.mk (𝟙 U)) 0) := rfl

end TensorFrameSections

section Geometry

open Specs.SchemeFoundations.SmoothEmbeddingAdjunction
open Specs.SchemeFoundations.RelativeDifferentialSheaf
open _root_.SchemeFoundations.LineBundleSpecs

set_option maxHeartbeats 800000

theorem regularChartCover (k : Type u) [Field k] (n d : ℕ)
    {Z : Scheme.{u}} (i : Z ⟶ (projective k n).left) [IsClosedImmersion i]
    [Smooth (i ≫ (projective k n).hom)] [Nonempty Z] (h : PureDimension Z d) :
    d ≤ n ∧ ∀ z : Z, ∃ B : RegularChart i (n-d), i z ∈ B.U.1 := by
  obtain ⟨hd, hcharts⟩ := SchemeFoundations.SmoothEmbeddingAdjunction.regularEmbedding k n d i h
  refine ⟨hd, fun z => ?_⟩
  obtain ⟨U, hz, f, hlen, hideal, hreg⟩ := hcharts z
  exact ⟨⟨U, f, hlen, hideal, hreg⟩, hz⟩

/-- A rank-one frame trivializes a module by its value at the single basis vector. -/
theorem isLineBundle_of_rankOne {X : Scheme.{u}} {M : X.Modules}
    (h : IsLocallyFreeOfRank M 1) : IsLineBundle M := by
  intro x
  obtain ⟨U, hx, ⟨b⟩⟩ := h x
  exact ⟨U, hx, ⟨(@asIso _ _ _ _ _ (frame_isIso_sectionMap b)).symm⟩⟩

theorem isFiniteLocallyFree_of_isLineBundle {X : Scheme.{u}} {M : X.Modules}
    (h : IsLineBundle M) : IsFiniteLocallyFree M := by
  intro x
  obtain ⟨U, hx, ⟨e⟩⟩ := h x
  exact ⟨U, hx, 1,
    ⟨e ≪≫ (coproductUniqueIso (fun _ : ULift.{u} (Fin 1) => unit U.toScheme)).symm⟩⟩

theorem projectiveTopForm_isLineBundle (k : Type u) [Field k] (n : ℕ) :
    IsLineBundle (ωP (projective k n).hom n) :=
  isLineBundle_of_rankOne
    (SchemeFoundations.exteriorPower_isLocallyFreeOfRank_one
      (SchemeFoundations.TopExteriorPullback.projectiveDifferentialsRank k n))

theorem projectiveTopForm_isFiniteLocallyFree (k : Type u) [Field k] (n : ℕ) :
    IsFiniteLocallyFree (ωP (projective k n).hom n) :=
  isFiniteLocallyFree_of_isLineBundle (projectiveTopForm_isLineBundle k n)

theorem determinantLine_isLineBundle (k : Type u) [Field k] (n d : ℕ)
    {Z : Scheme.{u}} (i : Z ⟶ (projective k n).left) [IsClosedImmersion i]
    [Smooth (i ≫ (projective k n).hom)] (h : PureDimension Z d) :
    IsLineBundle (determinantLine i (projective k n).hom n (n-d)) :=
  LineBundles.tensorIsLineBundle _ _ _
    (LineBundles.pullbackIsLineBundle i _ (projectiveTopForm_isLineBundle k n))
    (LineBundles.dualIsLineBundle _ _ (isLineBundle_of_rankOne
      (SchemeFoundations.exteriorPower_isLocallyFreeOfRank_one
        (SchemeFoundations.SmoothEmbeddingAdjunction.conormalRank k n d i h))))

end Geometry


section FlatCoefficients

open SchemeFoundations.LineBundleSpecs
open Specs.SchemeFoundations.ConormalAffineSections
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option linter.style.haveILetI false

/-- Convert the chosen finite-free charts to the library's local generator data. -/
theorem isLocallyFree_of_isFiniteLocallyFree {X : Scheme.{u}} {M : X.Modules}
    (h : IsFiniteLocallyFree M) : M.IsLocallyFree := by
  classical
  choose U hx n he using h
  let e (x : X) := (he x).some
  let D (x : X) := Scheme.Modules.overEquiv (U x)
  let E (x : X) : SheafOfModules.free (R := X.ringCatSheaf.over (U x))
      (ULift.{u} (Fin (n x))) ≅ M.over (U x) := by
    apply (D x).fullyFaithfulFunctor.preimageIso
    exact (SheafOfModules.mapFreeIso (D x).functor _
       ((U x).sheafOfModulesEquivOverUnit X.ringCatSheaf).symm).symm ≪≫
      (e x).symm ≪≫ ((Scheme.Modules.overFunctorEquiv (U x)).app M).symm
  let C : M.LocalGeneratorsData :=
    { I := X
      X := U
      coversTop := (Opens.coversTop_iff X U).mpr (top_unique (fun x _ => (le_iSup U x) (hx x)))
      generators := fun x => (SheafOfModules.free.generatingSections _).ofEpi (E x).hom }
  letI : C.IsLocallyFreeData := by
    constructor
    intro x
    change IsIso (((SheafOfModules.free.generatingSections _).ofEpi (E x).hom).π)
    rw [SheafOfModules.GeneratingSections.ofEpi_π, SheafOfModules.free.generatingSections_π]
    infer_instance
  exact C.isLocallyFree

/-- Finite local frames pull back to free modules over the spectrum of a local ring. -/
private theorem free_pullback_over_local {R : CommRingCat.{u}} [IsLocalRing R]
    {X : Scheme.{u}} {M : X.Modules} (h : IsFiniteLocallyFree M)
    (f : Spec R ⟶ X) :
    ∃ n : ℕ, Nonempty ((Scheme.Modules.pullback f).obj M ≅
      SheafOfModules.free (R := (Spec R).ringCatSheaf) (ULift.{u} (Fin n))) := by
  obtain ⟨W, hW, n, ⟨e⟩⟩ := h (f (IsLocalRing.closedPoint R))
  have htop : f ⁻¹ᵁ W = ⊤ := (IsLocalRing.closedPoint_mem_iff (f ⁻¹ᵁ W)).mp hW
  have hrange : Set.range f ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change x ∈ f ⁻¹ᵁ W
    rw [htop]
    exact trivial
  let g := IsOpenImmersion.lift W.ι f hrange
  have hg : g ≫ W.ι = f := IsOpenImmersion.lift_fac _ _ _
  let freeChart := ((Scheme.Modules.restrictFunctorIsoPullback W.ι).app M).symm ≪≫ e
  exact ⟨n, ⟨((Scheme.Modules.pullbackCongr hg).app M).symm ≪≫
    ((Scheme.Modules.pullbackComp g W.ι).app M).symm ≪≫
    (Scheme.Modules.pullback g).mapIso freeChart ≪≫
    SheafOfModules.pullbackObjFreeIso g.toRingCatSheafHom (ULift.{u} (Fin n))⟩⟩

set_option linter.unusedVariables false in
/-- Sections of a finite locally free module on an affine chart are flat over its ring. -/
theorem flat_affineSections_of_isFiniteLocallyFree
    (k : Type u) [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    {M : X.Modules} (h : IsFiniteLocallyFree M)
    (chart : ∀ U : X.affineOpens, moduleSpecΓFunctor.obj (M.restrict U.2.fromSpec) ≅ sectionModule M U.1)
    (U : X.affineOpens) : Module.Flat Γ(X, U.1) Γ(M, U.1) := by
  let R := Γ(X, U.1)
  let f := U.2.fromSpec
  let F := M.restrict f
  let C := moduleSpecΓFunctor (R := R)
  let V := C.obj F
  letI := isLocallyFree_of_isFiniteLocallyFree h
  haveI : F.IsQuasicoherent := inferInstanceAs ((M.restrict f).IsQuasicoherent)
  suffices Module.Flat R V from Module.Flat.of_linearEquiv (chart U).symm.toLinearEquiv
  apply Module.flat_of_localized_maximal
  intro q hq
  let S := Localization.AtPrime q
  let S₀ := CommRingCat.of S
  let a : R ⟶ S₀ := CommRingCat.ofHom (algebraMap R S)
  let j := Spec.map a
  obtain ⟨n, ⟨freeIso⟩⟩ := free_pullback_over_local h (j ≫ f)
  let e := (Scheme.Modules.pullback j).mapIso ((Scheme.Modules.restrictFunctorIsoPullback f).app M) ≪≫
    (Scheme.Modules.pullbackComp j f).app M ≪≫ freeIso
  let d := (SchemeFoundations.AssociatedAffineSheaves.modulePullbackComparison R S₀ a).symm.app V ≪≫
    (Scheme.Modules.pullback j).mapIso (asIso F.fromTildeΓ)
  let D := moduleSpecΓFunctor (R := S₀)
  let J := ULift.{u} (Fin n)
  let B := (ModuleCat.extendScalars a.hom).obj V
  let t : B ≅ ModuleCat.of S (J →₀ S) :=
    (tilde.toTildeΓNatIso (R := S₀)).app B ≪≫ D.mapIso (d ≪≫ e ≪≫ (tildeFinsupp J).symm) ≪≫
    ((tilde.toTildeΓNatIso (R := S₀)).app (ModuleCat.of S (J →₀ S))).symm
  let S' := (ModuleCat.restrictScalars a.hom).obj (ModuleCat.of S S)
  letI : Module S S' := inferInstanceAs (Module S S)
  letI : IsScalarTower R S S' := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let e₀ : S ≃ₗ[S] S' := LinearEquiv.refl S S
  let e₁ : (S ⊗[R] V) ≃ₗ[S] ((ModuleCat.extendScalars a.hom).obj V) :=
    TensorProduct.AlgebraTensorModule.congr e₀ (LinearEquiv.refl R V)
  let loc := (IsLocalizedModule.isBaseChange q.primeCompl S (LocalizedModule.mkLinearMap q.primeCompl V)).equiv
  letI : Module.Flat S (J →₀ S) := Module.Flat.finsupp J
  haveI : Module.Flat S (LocalizedModule q.primeCompl V) :=
    Module.Flat.of_linearEquiv (loc.symm.trans (e₁.trans t.toLinearEquiv))
  exact Module.Flat.trans R S (LocalizedModule q.primeCompl V)

end FlatCoefficients


section CoefficientQuotients

open scoped TensorProduct Pointwise

variable {R S : Type u} [CommRing R] [CommRing S]

private def quotientKerLinearEquiv (f : R →+* S) (hf : Function.Surjective f) :
    letI : Module R S := Module.compHom S f
    (R ⧸ RingHom.ker f) ≃ₗ[R] S := by
  letI : Module R S := Module.compHom S f
  let e := RingHom.quotientKerEquivOfSurjective hf
  exact
    { e.toAddEquiv with
      map_smul' := fun r a => by
        change e (Ideal.Quotient.mk _ r * a) = f r * e a
        rw [map_mul]
        rfl }

/-- On an affine closed subscheme, extending coefficients agrees with the
quotient by the defining ideal. -/
def closedCoefficientQuotient (f : R →+* S) (hf : Function.Surjective f) (M : ModuleCat R) :
    (M ⧸ (RingHom.ker f • (⊤ : Submodule R M) : Submodule R M)) ≃ₗ[R]
      (show ModuleCat R from (ModuleCat.extendScalars f ⋙ ModuleCat.restrictScalars f).obj M) := by
  letI : Module R S := Module.compHom S f
  exact (TensorProduct.quotTensorEquivQuotSMul M (RingHom.ker f)).symm ≪≫ₗ
    TensorProduct.congr (quotientKerLinearEquiv f hf) (LinearEquiv.refl R M)

theorem closedCoefficientQuotient_mk (f : R →+* S) (hf : Function.Surjective f)
    (M : ModuleCat R) (s : M) :
    closedCoefficientQuotient f hf M (Submodule.Quotient.mk s) =
      ModuleCat.ExtendRestrictScalarsAdj.Unit.map f (X := M) s := by
  letI : Module R S := Module.compHom S f
  change TensorProduct.congr (quotientKerLinearEquiv f hf) (LinearEquiv.refl R M)
      ((TensorProduct.quotTensorEquivQuotSMul M (RingHom.ker f)).symm (Submodule.Quotient.mk s)) =
    (1 : S) ⊗ₜ[R] s
  rw [TensorProduct.quotTensorEquivQuotSMul_symm_mk,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply]
  change (RingHom.quotientKerEquivOfSurjective hf) 1 ⊗ₜ[R] s = _
  rw [map_one]

end CoefficientQuotients


set_option backward.isDefEq.respectTransparency false in
theorem isQuasicoherent_affine_restrict_pushforward {Z P : Scheme.{u}} (i : Z ⟶ P)
    [IsAffineHom i] (U : P.affineOpens) (M : Z.Modules) [M.IsQuasicoherent] :
    (((push i).obj M).restrict U.2.fromSpec).IsQuasicoherent := by
  obtain ⟨_, _, p, _⟩ := AffineModuleOperations.affine_chart_comparison i U.2
  let N := M.restrict (U.2.preimage i).fromSpec
  let f := Scheme.Modules.pushforward (Spec.map (i.app U.1))
  haveI : IsIso N.fromTildeΓ := (isQuasicoherent_iff_isIso_fromTildeΓ N).1
    (inferInstanceAs (M.restrict (U.2.preimage i).fromSpec).IsQuasicoherent)
  have h := (isQuasicoherent_iff_isIso_fromTildeΓ (f.obj N)).2
    (isIso_fromTildeΓ_pushforward (i.app U.1) N)
  exact (SheafOfModules.isQuasicoherent (Spec Γ(P, U.1)).ringCatSheaf).prop_of_iso
    (p.app M).symm h


section SheafGluing
open LineBundleSpecs
open private CoverLinearEquiv CoverLinearEquiv.mk gluedHom isIso_gluedHom gluedValue_restrict
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DeterminantExactSequence

private def localLinearEquiv {X : Scheme.{u}} {A B : X.Modules} {U : X.Opens}
    (f : HomOn A B U) (g : HomOn B A U) (V : Over U)
    (h₁ : ∀ s : Γ(A, V.left), g.val.apply V (f.val.apply V s) = s)
    (h₂ : ∀ t : Γ(B, V.left), f.val.apply V (g.val.apply V t) = t) :
    Γ(A, V.left) ≃ₗ[Γ(X, V.left)] Γ(B, V.left) where
  toFun := f.val.apply V
  invFun := g.val.apply V
  left_inv := h₁
  right_inv := h₂
  map_add' := (f.val.app (op V)).hom.map_add
  map_smul' := f.map_smul V

/-- Glue local module isomorphisms that agree on each common subopen. -/
private theorem exists_gluedIso {X : Scheme.{u}} {A B : X.Modules}
    (U : X → X.Opens) (hU : ∀ x, x ∈ U x)
    (f : ∀ x, HomOn A B (U x)) (g : ∀ x, HomOn B A (U x))
    (h₁ : ∀ x (V : Over (U x)) (s : Γ(A, V.left)), (g x).val.apply V ((f x).val.apply V s) = s)
    (h₂ : ∀ x (V : Over (U x)) (t : Γ(B, V.left)), (f x).val.apply V ((g x).val.apply V t) = t)
    (agree : ∀ x y (V : X.Opens) (hx : V ≤ U x) (hy : V ≤ U y) (s : Γ(A, V)),
      (f x).val.apply (Over.mk (homOfLE hx)) s = (f y).val.apply (Over.mk (homOfLE hy)) s) :
    ∃ e : A ≅ B, ∀ x (V : X.Opens) (h : V ≤ U x) (s : Γ(A, V)),
      e.hom.app V s = (f x).val.apply (Over.mk (homOfLE h)) s := by
  let E : CoverLinearEquiv A B :=
    CoverLinearEquiv.mk U hU
      (fun x _ h ↦ localLinearEquiv (f x) (g x) (Over.mk (homOfLE h)) (h₁ x _) (h₂ x _))
      (by
        intro x V W i h s
        let k : W ⟶ U x := homOfLE h
        exact (NatTrans.naturality_apply (f x).val
          (Over.homMk i : Over.mk (i ≫ k) ⟶ Over.mk k).op s).symm)
      agree
  let φ := gluedHom E
  have : IsIso φ := isIso_gluedHom E
  refine ⟨asIso φ, fun x V h s ↦ ?_⟩
  have hv := gluedValue_restrict E (𝟙 V) x h s
  change B.presheaf.map (𝟙 V).op (φ.app V s) =
    (f x).val.apply (Over.mk (homOfLE h)) (A.presheaf.map (𝟙 V).op s) at hv
  change φ.app V s = _
  have hid (M : X.Modules) (m : Γ(M, V)) : M.presheaf.map (𝟙 V).op m = m := by
    exact ConcreteCategory.congr_hom (M.presheaf.map_id (op V)) m
  rwa [hid B, hid A] at hv

end SheafGluing


section PushedModuleGluing

open LineBundleSpecs
open private emptySections from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClosedImmersionAnnihilatorAdjunction

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {Z P : Scheme.{u}} (i : Z ⟶ P) [IsClosedImmersion i]

private def closedComplement : P.Opens :=
  ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩

private theorem pushSections_subsingleton (M : Z.Modules)
    (V : P.Opens) (h : V ≤ closedComplement i) : Subsingleton Γ((push i).obj M, V) := by
  have hV : i ⁻¹ᵁ V = ⊥ :=
    bot_unique (fun z hz => False.elim ((h hz) ⟨z, rfl⟩))
  change Subsingleton Γ(M, i ⁻¹ᵁ V)
  rw [hV]
  exact emptySections M

/-- Glue comparisons for all supplied ambient charts covering the image of a
closed immersion. Over the open complement both section modules vanish. -/
private theorem gluePushedModules {M N : Z.Modules} {C : Type*}
    (U : C → P.Opens) (hU : ∀ z : Z, ∃ c, i z ∈ U c)
    (f : ∀ c, HomOn ((push i).obj M) ((push i).obj N) (U c))
    (g : ∀ c, HomOn ((push i).obj N) ((push i).obj M) (U c))
    (h₁ : ∀ c (V : Over (U c)) (s : Γ((push i).obj M, V.left)),
      (g c).val.apply V ((f c).val.apply V s) = s)
    (h₂ : ∀ c (V : Over (U c)) (t : Γ((push i).obj N, V.left)),
      (f c).val.apply V ((g c).val.apply V t) = t)
    (agree : ∀ c d (V : P.Opens) (hc : V ≤ U c) (hd : V ≤ U d)
      (s : Γ((push i).obj M, V)),
      (f c).val.apply (Over.mk (homOfLE hc)) s = (f d).val.apply (Over.mk (homOfLE hd)) s) :
    ∃ a : (push i).obj M ≅ (push i).obj N,
      ∀ (c : C) (V : P.Opens) (h : V ≤ U c) (s : Γ((push i).obj M, V)),
        a.hom.app V s = (f c).val.apply (Over.mk (homOfLE h)) s := by
  classical
  let A := (push i).obj M
  let B := (push i).obj N
  have imgChart (x : P) (hx : x ∈ Set.range i) : ∃ c, x ∈ U c := by
    obtain ⟨z, rfl⟩ := hx
    exact hU z
  let index (x : P) : C ⊕ Unit :=
    if hx : x ∈ Set.range i then Sum.inl (Classical.choose (imgChart x hx)) else Sum.inr ()
  let W : C ⊕ Unit → P.Opens := fun
    | .inl c => U c
    | .inr _ => closedComplement i
  let F : ∀ d, HomOn A B (W d) := fun
    | .inl c => f c
    | .inr _ => 0
  let G : ∀ d, HomOn B A (W d) := fun
    | .inl c => g c
    | .inr _ => 0
  have mem (x : P) : x ∈ W (index x) := by
    by_cases hx : x ∈ Set.range i
    · simpa only [index, dite_eq_left hx, W] using Classical.choose_spec (imgChart x hx)
    · rw [show index x = Sum.inr () from dite_eq_right hx]
      exact hx
  have fg (d : C ⊕ Unit) (V : Over (W d)) (s : Γ(A, V.left)) :
      (G d).val.apply V ((F d).val.apply V s) = s := by
    cases d with
    | inl c => exact h₁ c V s
    | inr _ => exact (pushSections_subsingleton i M V.left (leOfHom V.hom)).elim _ _
  have gf (d : C ⊕ Unit) (V : Over (W d)) (t : Γ(B, V.left)) :
      (F d).val.apply V ((G d).val.apply V t) = t := by
    cases d with
    | inl c => exact h₂ c V t
    | inr _ => exact (pushSections_subsingleton i N V.left (leOfHom V.hom)).elim _ _
  have compatible (c d : C ⊕ Unit) (V : P.Opens) (hc : V ≤ W c) (hd : V ≤ W d)
      (s : Γ(A, V)) :
      (F c).val.apply (Over.mk (homOfLE hc)) s = (F d).val.apply (Over.mk (homOfLE hd)) s := by
    cases c with
    | inl c =>
      cases d with
      | inl d => exact agree c d V hc hd s
      | inr _ => exact (pushSections_subsingleton i N V hd).elim _ _
    | inr _ => exact (pushSections_subsingleton i N V hc).elim _ _
  obtain ⟨a, ha⟩ := exists_gluedIso (fun x => W (index x)) mem (fun x => F (index x))
    (fun x => G (index x)) (fun x => fg (index x)) (fun x => gf (index x))
    (fun x y => compatible (index x) (index y))
  refine ⟨a, ?_⟩
  intro c V h s
  let O (x : P) := V ⊓ W (index x)
  let j (x : P) : O x ⟶ V := homOfLE inf_le_left
  have hcover : V ≤ ⨆ x, O x := fun x hx => (le_iSup O x) ⟨hx, mem x⟩
  apply TopCat.Sheaf.eq_of_locally_eq' ((SheafOfModules.toSheaf P.ringCatSheaf).obj B)
    O V j hcover
  intro x
  let k : V ⟶ U c := homOfLE h
  let l : O x ⟶ U c := j x ≫ k
  have u := PresheafOfModules.naturality_apply a.hom.val (j x).op s
  have v := NatTrans.naturality_apply (f c).val
    (Over.homMk (j x) : Over.mk l ⟶ Over.mk k).op s
  change a.hom.app (O x) (A.presheaf.map (j x).op s) =
    B.presheaf.map (j x).op (a.hom.app V s) at u
  change (f c).val.apply (Over.mk l) (A.presheaf.map (j x).op s) =
    B.presheaf.map (j x).op ((f c).val.apply (Over.mk k) s) at v
  change B.presheaf.map (j x).op (a.hom.app V s) =
    B.presheaf.map (j x).op ((f c).val.apply (Over.mk k) s)
  rw [← u, ← v, ha x (O x) inf_le_right]
  exact compatible (index x) (Sum.inl c) (O x) inf_le_right (leOfHom l) _

end PushedModuleGluing


section ClosedPushforwardIsomorphisms

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

private theorem closedPushUnitIsIso {Z P : Scheme.{u}} {i : Z ⟶ P} [IsClosedImmersion i]
    (A : ClosedAdjunction i) : IsIso A.adj.unit := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro M
  rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
  intro V
  obtain ⟨W, hW, hV⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp V.isOpen
  let U : P.Opens := ⟨W, hW⟩
  have hU : i ⁻¹ᵁ U = V := Opens.ext hV
  rw [← hU]
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  let f := ((push i).map (A.adj.unit.app M)).app U
  let g := (A.adj.counit.app ((push i).obj M)).app U
  change Function.Bijective f
  have hgf : Function.LeftInverse g f := by
    intro s
    have h := congrArg (fun a => a.app U s) (A.adj.left_triangle_components M)
    exact h
  exact ⟨hgf.injective, fun s => ⟨g s, (A.counitInjective _ U) (hgf (g s))⟩⟩

/-- An isomorphism of pushed-forward modules descends with its original
pushforward morphism, for any closed adjunction in the comparison. -/
private theorem descendClosedPushIso {Z P : Scheme.{u}} {i : Z ⟶ P}
    [IsClosedImmersion i] (A : ClosedAdjunction i) {M N : Z.Modules}
    (e : (push i).obj M ≅ (push i).obj N) :
    ∃ d : M ≅ N, (push i).mapIso d = e := by
  have : IsIso A.adj.unit := closedPushUnitIsIso A
  exact (A.adj.fullyFaithfulLOfIsIsoUnit.isoEquiv).surjective e

end ClosedPushforwardIsomorphisms


section AffineLocalMaps

open LineBundleSpecs
open Specs.SchemeFoundations.ConormalAffineSections (chartSections)
open Specs.SchemeFoundations.ConormalAmbientCharts (chartImageTop)
open private restrictHomOn restrictHomOn_bijective overPost_surjective from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private globalHomOn from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineRegularImmersionKoszulModel

set_option backward.isDefEq.respectTransparency false in
private theorem exists_homOn_of_restrictIso {X Y : Scheme.{u}} {M N : Y.Modules}
    (f : X ⟶ Y) [IsOpenImmersion f] (e : M.restrict f ≅ N.restrict f)
    (U : Y.Opens) (hU : f ''ᵁ (⊤ : X.Opens) = U) :
    ∃ a : HomOn M N U, ∃ b : HomOn N M U,
      (∀ (V : Over U) (s : Γ(M, V.left)), b.val.apply V (a.val.apply V s) = s) ∧
      (∀ (V : Over U) (t : Γ(N, V.left)), a.val.apply V (b.val.apply V t) = t) ∧
      ∀ (s : Γ(M.restrict f, ⊤)),
        a.val.apply (Over.mk (𝟙 U)) ((M.restrictAppIso f ⊤ ≪≫
          M.presheaf.mapIso (eqToIso hU.symm).op).hom s) =
        (N.restrictAppIso f ⊤ ≪≫ N.presheaf.mapIso (eqToIso hU.symm).op).hom
          (e.hom.app ⊤ s) := by
  subst U
  let F := Over.post (X := (⊤ : X.Opens)) f.opensFunctor
  obtain ⟨a, ha⟩ := (restrictHomOn_bijective f M N ⊤).surjective (globalHomOn e.hom)
  obtain ⟨b, hb⟩ := (restrictHomOn_bijective f N M ⊤).surjective (globalHomOn e.inv)
  have hap (V : Over (⊤ : X.Opens)) (s : Γ(M.restrict f, V.left)) :
      a.val.apply (F.obj V) s = e.hom.app V.left s :=
    congrArg (fun v : HomOn (M.restrict f) (N.restrict f) ⊤ ↦ v.val.apply V s) ha
  have hbp (V : Over (⊤ : X.Opens)) (s : Γ(N.restrict f, V.left)) :
      b.val.apply (F.obj V) s = e.inv.app V.left s :=
    congrArg (fun v : HomOn (N.restrict f) (M.restrict f) ⊤ ↦ v.val.apply V s) hb
  refine ⟨a, b, ?_, ?_, ?_⟩
  · intro V s
    obtain ⟨W, rfl⟩ := overPost_surjective f (⊤ : X.Opens) V
    change b.val.apply (F.obj W) (a.val.apply (F.obj W) s) = s
    rw [hap W s, hbp]
    exact congrArg (fun k : M.restrict f ⟶ M.restrict f ↦ k.app W.left s) e.hom_inv_id
  · intro V s
    obtain ⟨W, rfl⟩ := overPost_surjective f (⊤ : X.Opens) V
    change a.val.apply (F.obj W) (b.val.apply (F.obj W) s) = s
    rw [hbp W s, hap]
    exact congrArg (fun k : N.restrict f ⟶ N.restrict f ↦ k.app W.left s) e.inv_hom_id
  · intro s
    have htop : F.obj (Over.mk (𝟙 (⊤ : X.Opens))) =
        Over.mk (𝟙 (f ''ᵁ (⊤ : X.Opens))) := by
      change Over.mk (f.opensFunctor.map (𝟙 _)) = _
      exact congrArg Over.mk (Subsingleton.elim _ _)
    have hs := hap (Over.mk (𝟙 (⊤ : X.Opens))) s
    change a.val.apply (F.obj (Over.mk (𝟙 (⊤ : X.Opens)))) s = e.hom.app ⊤ s at hs
    simp only [eqToIso_refl, Iso.op_refl, Functor.mapIso_refl, Iso.trans_refl]
    exact hs

private theorem exists_homOn_of_chartIso {X : Scheme.{u}} {M N : X.Modules}
    (U : X.affineOpens) (e : M.restrict U.2.fromSpec ≅ N.restrict U.2.fromSpec) :
    ∃ a : HomOn M N U.1, ∃ b : HomOn N M U.1,
      (∀ (V : Over U.1) (s : Γ(M, V.left)), b.val.apply V (a.val.apply V s) = s) ∧
      (∀ (V : Over U.1) (t : Γ(N, V.left)), a.val.apply V (b.val.apply V t) = t) ∧
      ∀ (s : Γ(M.restrict U.2.fromSpec, ⊤)),
        a.val.apply (Over.mk (𝟙 U.1)) ((chartSections U M).hom s) =
          (chartSections U N).hom (e.hom.app ⊤ s) :=
  exists_homOn_of_restrictIso U.2.fromSpec e U.1 (chartImageTop U)

end AffineLocalMaps


section AffineChartModels

open LineBundleSpecs CochainComplex.HomComplex
open Specs.SchemeFoundations.ConormalAffineSections
open Specs.SchemeFoundations.ConormalDifferentialSequence
open Specs.SchemeFoundations.RelativeDifferentialSheaf
open _root_.Specs.SchemeFoundations.AffineRegularImmersionKoszulModel
  (Presentation Augmentation ResolutionComparison SignedComparison TopQuotient coefficientQuotient quotientEvaluation)
open scoped Pointwise

namespace ChartModels

open private chartRightAdjoint singleTargetFactor homIso restrictTotal
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineRegularImmersionKoszulModel

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 750000
set_option maxRecDepth 1500
set_option linter.style.haveILetI false

variable {Z P T : Scheme.{u}} {i : Z ⟶ P} {c n : ℕ}

abbrev presentation (B : RegularChart i c) : Presentation i B.U :=
  ⟨B.generators, B.ideal_eq, B.regular⟩

structure LocalComparison {H : InternalMaps.{u}} (S : SignedModel H) (B : RegularChart i c)
    {N : P.Modules} {I : InjectiveComplex P} (ρ : shapeSingle P N ⟶ I.obj) where
  augmentation : Augmentation
    (presentation B)
  resolution : ResolutionComparison
    (presentation B) augmentation S ρ
  signed : SignedComparison
    S (presentation B) N
  top : TopQuotient (presentation B) N

theorem localComparison_nonempty [IsClosedImmersion i] {H : InternalMaps.{u}}
    (S : SignedModel H) (B : RegularChart i c) {N : P.Modules} {I : InjectiveComplex P}
    (ρ : shapeSingle P N ⟶ I.obj) (hρ : QuasiIso ρ) [N.IsQuasicoherent]
    [Module.Flat (chartRing B) Γ(N, B.U.1)] : Nonempty (LocalComparison S B ρ) := by
  obtain ⟨a⟩ := _root_.SchemeFoundations.AffineRegularImmersionKoszulModel.augmentation i B.U (presentation B)
  obtain ⟨b⟩ := _root_.SchemeFoundations.AffineRegularImmersionKoszulModel.resolutionComparison
    (presentation B) a S I ρ hρ
  obtain ⟨s⟩ := _root_.SchemeFoundations.AffineRegularImmersionKoszulModel.signedComparison (presentation B) S N
  obtain ⟨q⟩ := _root_.SchemeFoundations.AffineRegularImmersionKoszulModel.topQuotient (presentation B) N
  exact ⟨⟨a, b, s, q⟩⟩

def chart {H : InternalMaps.{u}} (S : SignedModel H) (B : RegularChart i c)
    {N : P.Modules} {I : InjectiveComplex P} {ρ : shapeSingle P N ⟶ I.obj}
    (a : Augmentation (presentation B)) (b : ResolutionComparison (presentation B) a S ρ)
    (s : SignedComparison S (presentation B) N) (q : TopQuotient (presentation B) N) :
    ChartComparison B S ρ where
  augmentation := a.map
  quotientIso := a.quotientIso
  sourceZero := HomologicalComplex.extendXIso _ _ rfl
  targetZero := (chartRestriction B).mapIso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 _)
  sourceZero_eq := rfl
  targetZero_eq := rfl
  augmentation_zero := a.map_zero
  quotient_formula := a.quotient_formula
  augmentation_quasiIso := a.quasiIso
  localCoefficients := b.coefficients
  localCoefficients_zero := b.coefficients_zero
  compareFirst := b.precompose
  compareSecond := b.postcompose
  vanish r hr := (q.vanish r (fun e => hr (e.trans (congrArg Int.ofNat B.length_eq)))).of_iso
    (HomologicalComplex.homologyMapIso s.iso r).symm

open Specs.SchemeFoundations.AffineRegularImmersionKoszulModel (restrict)

private def signedUnitRestriction {H : InternalMaps.{u}} (S : SignedModel H)
    (I : InjectiveComplex P) (U : P.affineOpens) :
    ((restrict U).mapHomologicalComplex (.up ℤ)).obj (unitSignedComplex i S I) ≅
      totalObj S (((restrict U).mapHomologicalComplex (.up ℤ)).obj
        (shapeSingle P ((push i).obj (unit Z))))
        (((restrict U).mapHomologicalComplex (.up ℤ)).obj I.obj) :=
  SchemeFoundations.SignedHomOpenRestrictionComposition.restrictSignedHom
    S U.2.fromSpec (shapeSingle P ((push i).obj (unit Z))) I.obj

def restrictionOfModel {H : InternalMaps.{u}} (S : SignedModel H) (B : RegularChart i c)
    {N : P.Modules} {I : InjectiveComplex P} {ρ : shapeSingle P N ⟶ I.obj}
    {a : Augmentation (presentation B)} (_b : ResolutionComparison (presentation B) a S ρ) :
    (restrictComplex B).obj (unitSignedComplex i S I) ≅
      totalObj S ((restrictComplex B).obj (shapeSingle P ((push i).obj (unit Z))))
        ((restrictComplex B).obj I.obj) :=
  signedUnitRestriction (i := i) S I B.U

instance chartRestrictionLimits (B : RegularChart i c) : PreservesFiniteLimits (chartRestriction B) := by
  letI : (chartRestriction B).IsRightAdjoint := chartRightAdjoint B.U
  infer_instance

instance chartRestrictionColimits (B : RegularChart i c) : PreservesFiniteColimits (chartRestriction B) :=
  inferInstanceAs (PreservesFiniteColimits (Scheme.Modules.restrictFunctor B.U.2.fromSpec))

def topDualTerm {H : InternalMaps.{u}} (S : SignedModel H) (B : RegularChart i c) (N : P.Modules) :
    (chartDual S B N).X (c : ℤ) ≅
      internalHom (tilde ((listComplex B.generators).X B.generators.length))
        ((chartRestriction B).obj N) :=
  let K := chartKoszul B
  let N' := (chartRestriction B).obj N
  let a : K.X (-(c : ℤ)) ≅ tilde ((listComplex B.generators).X B.generators.length) :=
    HomologicalComplex.extendXIso _ _
      (show -(B.generators.length : ℤ) = -(c : ℤ) by rw [B.length_eq])
  singleTargetFactor S K N' c (-(c : ℤ)) (by omega) ≪≫
    homIso H a.symm (HomologicalComplex.singleObjXSelf (.up ℤ) 0 N')

theorem topDualTerm_hom {H : InternalMaps.{u}} (S : SignedModel H) (B : RegularChart i c)
    (N : P.Modules) :
    let k := chartKoszul B
    let m := (chartRestriction B).obj N
    let n₀ := shapeSingle (chartScheme B) m
    let t : Triplet (c : ℤ) := ⟨-(c : ℤ), 0, by omega⟩
    let a : k.X t.p ≅ tilde ((listComplex B.generators).X B.generators.length) :=
      HomologicalComplex.extendXIso _ _
        (show -(B.generators.length : ℤ) = -(c : ℤ) by rw [B.length_eq])
    let b := HomologicalComplex.singleObjXSelf (.up ℤ) 0 m
    let π := (S.degreeIso k n₀ (c : ℤ)).hom ≫ Pi.π
      (fun v : Triplet (c : ℤ) => internalHom (k.X v.p) (n₀.X v.q)) t
    (topDualTerm S B N).hom = π ≫ H.map a.inv b.hom := rfl

set_option backward.isDefEq.respectTransparency false in
theorem topDualTerm_formula {H : InternalMaps.{u}} (S : SignedModel H) (B : RegularChart i c)
    (N : P.Modules) (s : SignedComparison S (presentation B) N)
    (f : (_root_.AdvCommAlg.Koszul.SelfDuality.determinantLine B.generators) →ₗ[chartRing B]
        Γ(N, B.U.1)) :
    ∃ g : HomOn (tilde ((listComplex B.generators).X B.generators.length))
        ((chartRestriction B).obj N) ⊤,
      ((topAlgebraicTerm B N).inv ≫ s.iso.hom.f (c : ℤ) ≫ (topDualTerm S B N).hom).app ⊤
        (tilde.toOpen _ ⊤ f) = (homToSheaf _ _).app (op ⊤) g ∧
      ∀ v : (listComplex B.generators).X B.generators.length,
        g.val.apply (Over.mk (𝟙 (⊤ : (chartScheme B).Opens))) (tilde.toOpen _ ⊤ v) =
          s.coefficientIso.hom.app ⊤ (tilde.toOpen _ ⊤ (f v)) := by
  obtain ⟨U, l, rfl, hgen, hreg⟩ := B
  rw [topDualTerm_hom]
  exact s.top_formula f

variable {A₀ : ClosedAdjunction i} {H : InternalMaps.{u}} {F : ClosedHom A₀ H}
  {S : SignedModel H} {D : DerivedModel H S} {C : SectionsComparison D}
  {I : InjectiveComplex P} {L : InjectiveAdjunction A₀ I}
  (G : HomAdjunction F C L)

private def cohomologyTail (U : P.affineOpens) (r : ℤ) :
    (((restrict U).mapHomologicalComplex (.up ℤ)).obj (unitSignedComplex i S I)).homology r ≅
      (restrict U).obj ((push i).obj ((asInjective L).obj.homology r)) := by
  letI := SchemeFoundations.SignedHomOpenRestrictionComposition.exactRestriction U.2.fromSpec
  exact Specs.SchemeFoundations.SignedHomOpenRestrictionComposition.cohomologyIso
    U.2.fromSpec (unitSignedComplex i S I) r ≪≫ (restrict U).mapIso (unitSignedCohomology G r)

set_option backward.isDefEq.respectTransparency false in
def cohomologyComparison (B : RegularChart i c) {N : P.Modules}
    {ρ : shapeSingle P N ⟶ I.obj} (b : ChartComparison B S ρ)
    (e : (restrictComplex B).obj (unitSignedComplex i S I) ≅
      totalObj S ((restrictComplex B).obj (shapeSingle P ((push i).obj (unit Z))))
        ((restrictComplex B).obj I.obj))
    (r : ℤ) :
    (chartDual S B N).homology r ≅
      (chartRestriction B).obj ((push i).obj ((asInjective L).obj.homology r)) := by
  letI := b.compareFirst
  letI := b.compareSecond
  exact restrictedSignedRoof S b.augmentation b.localCoefficients e r ≪≫ cohomologyTail G B.U r

theorem cohomologyComparison_hom (B : RegularChart i c) {N : P.Modules}
    {ρ : shapeSingle P N ⟶ I.obj} (b : ChartComparison B S ρ)
    (e : (restrictComplex B).obj (unitSignedComplex i S I) ≅
      totalObj S ((restrictComplex B).obj (shapeSingle P ((push i).obj (unit Z))))
        ((restrictComplex B).obj I.obj))
    (r : ℤ) :
    ChartCohomologyFormula B G b e (chartRestrictionLimits B) (chartRestrictionColimits B)
      r (cohomologyComparison G B b e r) := by
  simp only [ChartCohomologyFormula, cohomologyComparison, restrictedSignedRoof, cohomologyTail,
    Specs.SchemeFoundations.SignedHomOpenRestrictionComposition.cohomologyIso, roofIso,
    Iso.trans_hom, Iso.symm_hom, asIso_hom, Functor.mapIso_hom, Category.assoc]

include G in
theorem pushCohomologyZero (B : RegularChart i c) {N : P.Modules}
    {ρ : shapeSingle P N ⟶ I.obj} (b : ChartComparison B S ρ)
    (e : (restrictComplex B).obj (unitSignedComplex i S I) ≅
      totalObj S ((restrictComplex B).obj (shapeSingle P ((push i).obj (unit Z))))
        ((restrictComplex B).obj I.obj))
    (r : ℤ) (hr : r ≠ (c : ℤ)) :
    IsZero ((chartRestriction B).obj ((push i).obj ((asInjective L).obj.homology r))) :=
  (b.vanish r hr).of_iso (cohomologyComparison G B b e r).symm

include G in
theorem LocalComparison.pushCohomologyZero (B : RegularChart i c) {N : P.Modules}
    {ρ : shapeSingle P N ⟶ I.obj} (m : LocalComparison S B ρ) (r : ℤ) (hr : r ≠ (c : ℤ)) :
    IsZero ((chartRestriction B).obj ((push i).obj ((asInjective L).obj.homology r))) :=
  ChartModels.pushCohomologyZero G B (chart S B m.augmentation m.resolution m.signed m.top)
    (restrictionOfModel S B m.resolution) r hr

section

open Specs.SchemeFoundations.AffineRegularImmersionKoszulModel (signedDual)

variable {U : P.affineOpens} {N : P.Modules} {ρ : shapeSingle P N ⟶ I.obj}

private def cohomologyComparisonOfResolution (B : Presentation i U)
    {b : Augmentation B} (m : ResolutionComparison B b S ρ) (r : ℤ) :
    (signedDual S B N).homology r ≅
      (restrict U).obj ((push i).obj ((asInjective L).obj.homology r)) := by
  -- Use the same signed restriction roof as the chart comparison.
  letI := m.precompose
  letI := m.postcompose
  exact restrictedSignedRoof S b.map m.coefficients (signedUnitRestriction (i := i) S I U) r ≪≫
    cohomologyTail G U r

private theorem cohomologyComparisonOfResolution_hom {U : P.affineOpens}
    (B : Presentation i U) {N : P.Modules} {ρ : shapeSingle P N ⟶ I.obj} {b : Augmentation B}
    (m : ResolutionComparison B b S ρ) (r : ℤ) :
    (cohomologyComparisonOfResolution G B m r).hom =
      (normalizedAffineRoof m r).hom ≫ (cohomologyTail G U r).hom :=
  rfl

private theorem cohomologyComparisonOfResolution_hom_assoc {U : P.affineOpens}
    (B : Presentation i U) {N : P.Modules} {ρ : shapeSingle P N ⟶ I.obj} {b : Augmentation B}
    (m : ResolutionComparison B b S ρ) (r : ℤ) :
    letI := SchemeFoundations.SignedHomOpenRestrictionComposition.exactRestriction U.2.fromSpec
    (cohomologyComparisonOfResolution G B m r).hom = (normalizedAffineRoof m r).hom ≫
      (Specs.SchemeFoundations.SignedHomOpenRestrictionComposition.cohomologyIso
        U.2.fromSpec (unitSignedComplex i S I) r).hom ≫
      (restrict U).map (unitSignedCohomology G r).hom :=
  cohomologyComparisonOfResolution_hom G B m r

end

section QuotientModel

open Specs.SchemeFoundations.AffineRegularImmersionKoszulModel (algebraicDual)

private def gradedAlgebraicQuotient {U : P.affineOpens} (B : Presentation i U)
    (N : P.Modules) (q : TopQuotient B N) (r : ℕ) (hr : B.generators.length = r) :
    (algebraicDual B N).homology (r : ℤ) ≅ tilde (coefficientQuotient B N) := by
  subst r
  exact q.iso

private theorem algebraicTopNextZero {U : P.affineOpens} (B : Presentation i U)
    (N : P.Modules) (q : TopQuotient B N) (r : ℕ) (hr : B.generators.length = r) :
    IsZero ((algebraicDual B N).X ((r : ℤ) + 1)) := by
  subst r
  exact q.nextZero

private theorem algebraicTopQuotient_evaluation {U : P.affineOpens} (B : Presentation i U)
    (N : P.Modules) (q : TopQuotient B N) (r : ℕ) (hr : B.generators.length = r)
    (z : IsZero ((algebraicDual B N).X ((r : ℤ) + 1))) :
    let t : (algebraicDual B N).X (r : ℤ) ≅
        tilde ((SelfDuality.cochainComplex Γ(N, U.1) B.generators).X B.generators.length) :=
      HomologicalComplex.extendXIso _ _ (congrArg Int.ofNat hr)
    topClass (r : ℤ) z ≫ (gradedAlgebraicQuotient B N q r hr).hom =
      t.hom ≫ (tilde.functor Γ(P, U.1)).map (quotientEvaluation B N) := by
  subst r
  exact q.evaluation

private theorem quotientEvaluation_comp {V : Type*} [Category V]
    {A A' H Q M : V} (t : A ≅ A') (z : A ⟶ H) (q : H ≅ Q) (v : A' ⟶ Q)
    (e : H ⟶ M) (h : z ≫ q.hom = t.hom ≫ v) :
    t.inv ≫ z ≫ e = v ≫ q.inv ≫ e := by
  have eq := congrArg (fun f => t.inv ≫ f ≫ q.inv ≫ e) h
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc] using eq

private def quotientModelWith {N : P.Modules} {ρ : shapeSingle P N ⟶ I.obj}
    (compare : ∀ (B : RegularChart i c) (_b : LocalComparison S B ρ),
    (chartDual S B N).homology (c : ℤ) ≅
      (chartRestriction B).obj ((push i).obj ((asInjective L).obj.homology (c : ℤ))))
    (B : RegularChart i c) (b : LocalComparison S B ρ) :
    tilde (coefficientQuotient (presentation B) N) ≅
      (chartRestriction B).obj ((push i).obj ((asInjective L).obj.homology (c : ℤ))) :=
  (gradedAlgebraicQuotient (presentation B) N b.top c B.length_eq).symm ≪≫
    HomologicalComplex.homologyMapIso b.signed.iso (c : ℤ) ≪≫ compare B b

private abbrev signedCohomologyToPush (B : RegularChart i c)
    {N : P.Modules} {ρ : shapeSingle P N ⟶ I.obj} (m : LocalComparison S B ρ) :
    (chartDual S B N).homology (c : ℤ) ≅
      (chartRestriction B).obj ((push i).obj ((asInjective L).obj.homology (c : ℤ))) :=
  cohomologyComparisonOfResolution G (presentation B) m.resolution (c : ℤ)

def quotientModel (B : RegularChart i c) {N : P.Modules} {ρ : shapeSingle P N ⟶ I.obj}
    (a : Augmentation (presentation B)) (b : ResolutionComparison (presentation B) a S ρ)
    (s : SignedComparison S (presentation B) N) (q : TopQuotient (presentation B) N) :
    tilde (coefficientQuotient (presentation B) N) ≅
      (chartRestriction B).obj ((push i).obj ((asInjective L).obj.homology (c : ℤ))) :=
  quotientModelWith (fun B m => signedCohomologyToPush G B m) B ⟨a, b, s, q⟩

theorem quotientModel_evaluation (B : RegularChart i c) {N : P.Modules}
    {ρ : shapeSingle P N ⟶ I.obj}
    (a : Augmentation (presentation B)) (b : ResolutionComparison (presentation B) a S ρ)
    (s : SignedComparison S (presentation B) N) (q : TopQuotient (presentation B) N) :
    ∃ h : IsZero ((chartAlgebraicDual B N).X ((c : ℤ)+1)),
      (topAlgebraicTerm B N).inv ≫ topClass (c : ℤ) h ≫
        (HomologicalComplex.homologyMapIso s.iso (c : ℤ)).hom ≫
        (cohomologyComparisonOfResolution G (presentation B) b (c : ℤ)).hom =
      (tilde.functor (chartRing B)).map (quotientEvaluation (presentation B) N) ≫
        (quotientModel G B a b s q).hom := by
  let z := algebraicTopNextZero (presentation B) N q c B.length_eq
  refine ⟨z, ?_⟩
  let e := (HomologicalComplex.homologyMapIso s.iso (c : ℤ)).hom ≫
    (cohomologyComparisonOfResolution G (presentation B) b (c : ℤ)).hom
  exact quotientEvaluation_comp (topAlgebraicTerm B N) (topClass (c : ℤ) z)
    (gradedAlgebraicQuotient (presentation B) N q c B.length_eq) _ e
    (algebraicTopQuotient_evaluation (presentation B) N q c B.length_eq z)


private lemma quotientEvaluation_section (B : RegularChart i c) (N : P.Modules)
    (f : (_root_.AdvCommAlg.Koszul.SelfDuality.determinantLine B.generators) →ₗ[chartRing B]
        Γ(N, B.U.1)) :
    ((tilde.functor (chartRing B)).map (quotientEvaluation (presentation B) N)).app ⊤
      (tilde.toOpen _ ⊤ f) =
    tilde.toOpen (coefficientQuotient (presentation B) N) ⊤
      ((RingHom.ker (i.app B.U.1).hom • (⊤ : Submodule (chartRing B) Γ(N, B.U.1))).mkQ
        (f ((orientation B.generators).symm 1))) := by
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (tilde.toOpen_map_app (quotientEvaluation (presentation B) N) ⊤)) f

private abbrev normalizedChartQuotientSection [IsClosedImmersion i] {p : P ⟶ T}
    (B : RegularChart i c) {ρ : shapeSingle P (ωP p n) ⟶ I.obj}
    (m : LocalComparison S B ρ)
    (e : (asInjective L).obj.homology (c : ℤ) ≅ determinantLine i p n c)
    (t : Γ(ωP p n, B.U.1)) : Γ((push i).obj (determinantLine i p n c), B.U.1) :=
  (chartSections B.U ((push i).obj (determinantLine i p n c))).hom
    (((quotientModel G B m.augmentation m.resolution m.signed m.top).hom ≫
      (chartRestriction B).map ((push i).map e.hom)).app ⊤
        (tilde.toOpen (coefficientQuotient (presentation B) (ωP p n)) ⊤
          ((RingHom.ker (i.app B.U.1).hom • (⊤ : Submodule (chartRing B) Γ(ωP p n, B.U.1))).mkQ t)))

private theorem chartQuotientFormula [IsClosedImmersion i] {p : P ⟶ T} (B : RegularChart i c)
    {ρ : shapeSingle P (ωP p n) ⟶ I.obj} (m : LocalComparison S B ρ)
    (e : (asInjective L).obj.homology (c : ℤ) ≅ determinantLine i p n c)
    (w : HomOn (exteriorPower (conormal i) c) (unit Z) (i ⁻¹ᵁ B.U.1))
    (he : ∀ t : Γ(ωP p n, B.U.1),
      normalizedChartQuotientSection (p := p) (n := n) G B m e t =
      tensorSection ((Scheme.Modules.pullback i).obj (ωP p n))
        (dual (exteriorPower (conormal i) c)) (i ⁻¹ᵁ B.U.1)
        (pullSection i (ωP p n) B.U.1 t)
        ((homToSheaf _ _).app (op (i ⁻¹ᵁ B.U.1)) w))
    (z : IsZero ((chartAlgebraicDual B (ωP p n)).X ((c : ℤ) + 1)))
    (k : (chartDual S B (ωP p n)).homology (c : ℤ) ≅
      (chartRestriction B).obj ((push i).obj ((asInjective L).obj.homology (c : ℤ))))
    (htop : (topAlgebraicTerm B (ωP p n)).inv ≫ topClass (c : ℤ) z ≫
        (HomologicalComplex.homologyMapIso m.signed.iso (c : ℤ)).hom ≫ k.hom =
      (tilde.functor (chartRing B)).map (quotientEvaluation (presentation B) (ωP p n)) ≫
        (quotientModel G B m.augmentation m.resolution m.signed m.top).hom) :
    ChartQuotientEvaluation (p := p) (n := n) (S := S) (L := L) B m.signed.iso z w k e := by
  intro f
  let N := ωP p n
  let W := (push i).obj (determinantLine i p n c)
  let D₀ := tilde ((SelfDuality.cochainComplex Γ(N, B.U.1) B.generators).X B.generators.length)
  let q := (quotientModel G B m.augmentation m.resolution m.signed m.top).hom
  let f' : _ ⟶ (chartRestriction B).obj W := (chartRestriction B).map ((push i).map e.hom)
  let ev (φ : D₀ ⟶ (chartRestriction B).obj W) : Γ(W, B.U.1) :=
    (chartSections B.U W).hom (φ.app ⊤ (tilde.toOpen _ ⊤ f))
  let step := (tilde.functor (chartRing B)).map (quotientEvaluation (presentation B) N)
  have hm : (topAlgebraicTerm B N).inv ≫ topClass (c : ℤ) z ≫
        (HomologicalComplex.homologyMapIso m.signed.iso (c : ℤ)).hom ≫ k.hom ≫ f' =
      step ≫ q ≫ f' := by
    simpa only [Category.assoc] using congrArg (fun φ => φ ≫ f') htop
  change ev ((topAlgebraicTerm B N).inv ≫ topClass (c : ℤ) z ≫
    (HomologicalComplex.homologyMapIso m.signed.iso (c : ℤ)).hom ≫ k.hom ≫ f') = _
  refine (congrArg ev hm).trans ?_
  let ev' (v : Γ(tilde (coefficientQuotient (presentation B) N), ⊤)) : Γ(W, B.U.1) :=
    (chartSections B.U W).hom ((q ≫ f').app ⊤ v)
  exact (congrArg ev' (quotientEvaluation_section B N f)).trans (he (f ((orientation B.generators).symm 1)))

private theorem chartCohomologyFormula_ofResolution (B : RegularChart i c) {N : P.Modules}
    {ρ : shapeSingle P N ⟶ I.obj} (m : LocalComparison S B ρ) (r : ℤ) :
    let b := chart S B m.augmentation m.resolution m.signed m.top
    let j := restrictionOfModel S B m.resolution
    ChartCohomologyFormula B G b j (chartRestrictionLimits B) (chartRestrictionColimits B) r
      (cohomologyComparisonOfResolution G (presentation B) m.resolution r) :=
  cohomologyComparison_hom G B (chart S B m.augmentation m.resolution m.signed m.top)
    (restrictionOfModel S B m.resolution) r

-- Apply the dependent constructor in stages so each comparison is checked at its own type.
private def chartPurityAlgebraic [IsClosedImmersion i] {p : P ⟶ T}
    (B : RegularChart i c) {ρ : shapeSingle P (ωP p n) ⟶ I.obj}
    (m : LocalComparison S B ρ)
    (e : (asInjective L).obj.homology (c : ℤ) ≅ determinantLine i p n c) :=
  ChartPurity.mk (B := B) (F := F) (G := G) (ρ := ρ) (e := e)
    (chart S B m.augmentation m.resolution m.signed m.top)
    m.signed.iso m.signed.coefficientIso m.signed.coefficient_formula

private def chartPurityTop [IsClosedImmersion i] {p : P ⟶ T}
    (B : RegularChart i c) {ρ : shapeSingle P (ωP p n) ⟶ I.obj}
    (m : LocalComparison S B ρ)
    (e : (asInjective L).obj.homology (c : ℤ) ≅ determinantLine i p n c) :=
  chartPurityAlgebraic G B m e (topDualTerm S B (ωP p n))
    (topDualTerm_hom S B (ωP p n)) (topDualTerm_formula S B (ωP p n) m.signed)

private def chartPurityRestriction [IsClosedImmersion i] {p : P ⟶ T}
    (B : RegularChart i c) {ρ : shapeSingle P (ωP p n) ⟶ I.obj}
    (m : LocalComparison S B ρ)
    (e : (asInjective L).obj.homology (c : ℤ) ≅ determinantLine i p n c)
    (z : IsZero ((chartAlgebraicDual B (ωP p n)).X ((c : ℤ) + 1)))
    (w : HomOn (exteriorPower (conormal i) c) (unit Z) (i ⁻¹ᵁ B.U.1))
    (hw : w.val.apply (Over.mk (𝟙 (i ⁻¹ᵁ B.U.1))) (conormalWedge B) =
      (1 : Γ(Z, i ⁻¹ᵁ B.U.1))) :=
  chartPurityTop G B m e z w hw (restrictionOfModel S B m.resolution)
    (SchemeFoundations.SignedHomOpenRestrictionComposition.restrictSignedHom_section
      S B.U.2.fromSpec (shapeSingle P ((push i).obj (unit Z))) I.obj)
    (chartRestrictionLimits B) (chartRestrictionColimits B)

private def chartPurityCohomology [IsClosedImmersion i] {p : P ⟶ T}
    (B : RegularChart i c) {ρ : shapeSingle P (ωP p n) ⟶ I.obj}
    (m : LocalComparison S B ρ)
    (e : (asInjective L).obj.homology (c : ℤ) ≅ determinantLine i p n c)
    (z : IsZero ((chartAlgebraicDual B (ωP p n)).X ((c : ℤ) + 1)))
    (w : HomOn (exteriorPower (conormal i) c) (unit Z) (i ⁻¹ᵁ B.U.1))
    (hw : w.val.apply (Over.mk (𝟙 (i ⁻¹ᵁ B.U.1))) (conormalWedge B) =
      (1 : Γ(Z, i ⁻¹ᵁ B.U.1))) :=
  chartPurityRestriction G B m e z w hw
    (cohomologyComparisonOfResolution G (presentation B) m.resolution (c : ℤ))
    (chartCohomologyFormula_ofResolution G B m (c : ℤ))

/-- Assemble the chart comparison from the signed model and its normalized quotient map. -/
def purityOfQuotient [IsClosedImmersion i] {p : P ⟶ T} (B : RegularChart i c)
    {ρ : shapeSingle P (ωP p n) ⟶ I.obj} (m : LocalComparison S B ρ)
    (e : (asInjective L).obj.homology (c : ℤ) ≅ determinantLine i p n c)
    (w : HomOn (exteriorPower (conormal i) c) (unit Z) (i ⁻¹ᵁ B.U.1))
    (hw : w.val.apply (Over.mk (𝟙 (i ⁻¹ᵁ B.U.1))) (conormalWedge B) =
      (1 : Γ(Z, i ⁻¹ᵁ B.U.1)))
    (he : ∀ t : Γ(ωP p n, B.U.1),
      normalizedChartQuotientSection (p := p) (n := n) G B m e t =
      tensorSection ((Scheme.Modules.pullback i).obj (ωP p n))
        (dual (exteriorPower (conormal i) c)) (i ⁻¹ᵁ B.U.1)
        (pullSection i (ωP p n) B.U.1 t)
        ((homToSheaf _ _).app (op (i ⁻¹ᵁ B.U.1)) w)) :
    ChartPurity B F G ρ e := by
  let htop := quotientModel_evaluation G B m.augmentation m.resolution m.signed m.top
  exact chartPurityCohomology G B m e htop.choose w hw
    (chartQuotientFormula G B m e w he htop.choose
      (cohomologyComparisonOfResolution G (presentation B) m.resolution (c : ℤ)) htop.choose_spec)

end QuotientModel
section ChangeOfGenerators

open Specs.SchemeFoundations.AffineRegularImmersionKoszulModel
open Specs.SchemeFoundations.ConormalAffineSections (chartSections)

private theorem tilde_hom_ext_top {R : CommRingCat.{u}} {M : ModuleCat R} {N : (Spec R).Modules}
    {f g : tilde M ⟶ N}
    (h : ∀ m : M, f.app ⊤ (tilde.toOpen M ⊤ m) = g.app ⊤ (tilde.toOpen M ⊤ m)) : f = g := by
  apply ((tilde.adjunction (R := R)).homEquiv M N).injective
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact h

private theorem tilde_map_top {R : CommRingCat.{u}} {M N : ModuleCat R} (u : M ⟶ N) (m : M) :
    ((tilde.functor R).map u).app ⊤ (tilde.toOpen M ⊤ m) = tilde.toOpen N ⊤ (u m) :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (tilde.toOpen_map_app u ⊤)) m

variable {Z P : Scheme.{u}} {i : Z ⟶ P} {U : P.affineOpens}
section Presentations

variable (B C : Presentation i U)

abbrev generatorMapType := (Fin B.generators.length → A U) →ₗ[A U] (Fin C.generators.length → A U)

/-- Exterior powers of a generator lift compare the sheafified Koszul complexes. -/
def compareKoszul (a : generatorMapType B C) (ha : (listForm C.generators).comp a = listForm B.generators) :
    koszul B ⟶ koszul C :=
  HomologicalComplex.extendMap
    (((tilde.functor (A U)).mapHomologicalComplex (.down ℕ)).map
      (chainMap (listForm B.generators) (listForm C.generators) a ha)) ComplexShape.embeddingDownNat

private abbrev sourceZero (B : Presentation i U) : (koszul B).X 0 ≅ tilde ((listComplex B.generators).X 0) :=
  HomologicalComplex.extendXIso _ _ rfl

private abbrev targetZero : ((restrictComplex U).obj (singleZero (closedUnit i))).X 0 ≅
    (restrict U).obj (closedUnit i) :=
  (restrict U).mapIso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 _)


/-- In degree `-k`, the comparison is the sheafification of the `k`th exterior power. -/
theorem compareKoszul_component (a : generatorMapType B C)
    (ha : (listForm C.generators).comp a = listForm B.generators) (k : ℕ) :
    (compareKoszul B C a ha).f (-(k : ℤ)) =
      (HomologicalComplex.extendXIso _ _ (i := k) (i' := -(k : ℤ)) rfl).hom ≫
        (tilde.functor (A U)).map (ModuleCat.ofHom (exteriorPower.map k a)) ≫
        (HomologicalComplex.extendXIso _ _ (i := k) (i' := -(k : ℤ)) rfl).inv :=
  HomologicalComplex.extendMap_f _ _ rfl

/-- The lift respects both augmentations to the actual closed subscheme, with their quotient maps. -/
theorem compareKoszul_augmentation (a : generatorMapType B C)
    (ha : (listForm C.generators).comp a = listForm B.generators)
    (b : Augmentation B) (c : Augmentation C) :
    compareKoszul B C a ha ≫ c.map = b.map := by
  let f := chainMap (listForm B.generators) (listForm C.generators) a ha
  let R := A U
  let f₀ : (listComplex B.generators).X 0 ⟶ (listComplex C.generators).X 0 := f.f 0
  have hamed : (tilde.functor R).map f₀ ≫ (tilde.functor R).map (augmentationZero C.generators) ≫
      c.quotientIso.hom = (tilde.functor R).map (augmentationZero B.generators) ≫ b.quotientIso.hom := by
    apply tilde_hom_ext_top
    intro x
    apply (ConcreteCategory.bijective_of_isIso (chartSections U (closedUnit i)).hom).injective
    change (chartSections U (closedUnit i)).hom
        (c.quotientIso.hom.app ⊤ (((tilde.functor R).map (augmentationZero C.generators)).app ⊤
          (((tilde.functor R).map f₀).app ⊤ (tilde.toOpen _ ⊤ x)))) =
      (chartSections U (closedUnit i)).hom
        (b.quotientIso.hom.app ⊤ (((tilde.functor R).map (augmentationZero B.generators)).app ⊤
          (tilde.toOpen _ ⊤ x)))
    rw [tilde_map_top f₀ x]
    rw [tilde_map_top (augmentationZero C.generators) (f₀ x)]
    rw [tilde_map_top (augmentationZero B.generators) x]
    change (chartSections U (closedUnit i)).hom
        (c.quotientIso.hom.app ⊤ (tilde.toOpen _ ⊤ (Ideal.Quotient.mk (listIdeal C.generators)
          (exteriorPower.zeroEquiv R _ (exteriorPower.map 0 a x))))) =
      (chartSections U (closedUnit i)).hom
        (b.quotientIso.hom.app ⊤ (tilde.toOpen _ ⊤ (Ideal.Quotient.mk (listIdeal B.generators)
          (exteriorPower.zeroEquiv R _ x))))
    rw [c.quotient_formula, b.quotient_formula]
    exact congrArg (i.app U.1) (LinearMap.congr_fun (exteriorPower.zeroEquiv_naturality a) x)
  apply HomologicalComplex.hom_ext
  intro r
  by_cases hr : r = 0
  · subst r
    apply (cancel_mono (targetZero (i := i) (U := U)).hom).mp
    change (compareKoszul B C a ha).f 0 ≫ c.map.f 0 ≫ (targetZero (i := i) (U := U)).hom =
      b.map.f 0 ≫ (targetZero (i := i) (U := U)).hom
    have hb : b.map.f 0 ≫ (targetZero (i := i) (U := U)).hom =
        (sourceZero B).hom ≫ (tilde.functor R).map (augmentationZero B.generators) ≫ b.quotientIso.hom :=
      b.map_zero
    have hc : c.map.f 0 ≫ (targetZero (i := i) (U := U)).hom =
        (sourceZero C).hom ≫ (tilde.functor R).map (augmentationZero C.generators) ≫ c.quotientIso.hom :=
      c.map_zero
    have hf : (compareKoszul B C a ha).f 0 =
        (sourceZero B).hom ≫ (tilde.functor R).map (f.f 0) ≫ (sourceZero C).inv :=
      HomologicalComplex.extendMap_f _ _ (show ComplexShape.embeddingDownNat.f 0 = 0 from rfl)
    rw [hb, hc, hf]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact congrArg (fun t => (sourceZero B).hom ≫ t) hamed
  · exact ((restrict U).map_isZero (HomologicalComplex.isZero_single_obj_X
      (.up ℤ) 0 (closedUnit i) r hr)).eq_of_tgt _ _


/-- The coefficient comparison is independent of the chosen regular presentation. -/
theorem resolutionCoefficients_eq {H : Specs.SchemeFoundations.DerivedSheafHom.InternalMaps.{u}}
    {S : Specs.SchemeFoundations.DerivedSheafHom.SignedModel H} {N : P.Modules}
    {I : Specs.SchemeFoundations.DerivedSheafHom.InjectiveComplex P}
    {ρ : singleZero N ⟶ I.obj} {b : Augmentation B} {c : Augmentation C}
    (m : ResolutionComparison B b S ρ) (n : ResolutionComparison C c S ρ) :
    m.coefficients = n.coefficients := by
  apply HomologicalComplex.hom_ext
  intro r
  by_cases hr : r = 0
  · subst r
    exact m.coefficients_zero.trans n.coefficients_zero.symm
  · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 ((restrict U).obj N) r hr).eq_of_src _ _


end Presentations

open private homComposition from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineRegularImmersionKoszulModel

/-- The top class morphism is natural for cochain maps when both next terms vanish. -/
theorem topClass_naturality {X : Scheme.{u}}
    {K L : Specs.SchemeFoundations.DerivedSheafHom.Complex X} (g : K ⟶ L) (r : ℤ)
    (hK : IsZero (K.X (r+1))) (hL : IsZero (L.X (r+1))) :
    Specs.SchemeFoundations.RegularEmbeddingDualizingSheaf.topClass r hK ≫
        HomologicalComplex.homologyMap g r =
      g.f r ≫ Specs.SchemeFoundations.RegularEmbeddingDualizingSheaf.topClass r hL := by
  simp only [Specs.SchemeFoundations.RegularEmbeddingDualizingSheaf.topClass, Category.assoc,
    HomologicalComplex.homologyπ_naturality]
  rw [← Category.assoc, HomologicalComplex.liftCycles_comp_cyclesMap]
  rw [← Category.assoc]
  congr 1
  apply (cancel_mono (L.iCycles r)).mp
  simp only [Category.assoc, HomologicalComplex.liftCycles_i, Category.id_comp, Category.comp_id]


/-- Evaluate naturality of the top class on a section of the source complex. -/
private theorem topClass_compareSections {X : Scheme.{u}} {K K' : Complex X}
    (f : K ⟶ K') (r : ℤ)
    (z : IsZero (K.X (r + 1))) (z' : IsZero (K'.X (r + 1)))
    {M : X.Modules} (k : K'.homology r ⟶ M) (k' : K.homology r ⟶ M)
    (h : HomologicalComplex.homologyMap f r ≫ k = k')
    (x : Γ(K.X r, ⊤)) :
    (Specs.SchemeFoundations.RegularEmbeddingDualizingSheaf.topClass r z' ≫ k).app ⊤
      ((f.f r).app ⊤ x) =
    (Specs.SchemeFoundations.RegularEmbeddingDualizingSheaf.topClass r z ≫ k').app ⊤ x := by
  let t := Specs.SchemeFoundations.RegularEmbeddingDualizingSheaf.topClass r z
  let t' := Specs.SchemeFoundations.RegularEmbeddingDualizingSheaf.topClass r z'
  have he : f.f r ≫ (t' ≫ k) = t ≫ k' := calc
    _ = (f.f r ≫ t') ≫ k := (Category.assoc _ _ _).symm
    _ = (t ≫ HomologicalComplex.homologyMap f r) ≫ k :=
      congrArg (· ≫ k) (topClass_naturality f r z z').symm
    _ = t ≫ (HomologicalComplex.homologyMap f r ≫ k) := Category.assoc _ _ _
    _ = _ := congrArg (t ≫ ·) h
  exact congrArg (fun m : K.X r ⟶ M => m.app ⊤ x) he


private abbrev chartOfList (U : P.affineOpens) (l : List (A U))
    (hl : l.length = c) (hI : Ideal.ofList l = RingHom.ker (i.app U.1).hom)
    (hR : RingTheory.Sequence.IsRegular (A U) l) : RegularChart i c :=
  ⟨U, l, hl, hI, hR⟩

section TopExteriorComparison

open scoped Pointwise

variable {Z P : Scheme.{u}} {i : Z ⟶ P} {U : P.affineOpens} {c : ℕ}
variable {H : InternalMaps.{u}} (S : SignedModel H) (N : P.Modules)
variable (x y : List (A U))
    (hx : x.length = c) (hy : y.length = c)
    (hxI : Ideal.ofList x = RingHom.ker (i.app U.1).hom)
    (hyI : Ideal.ofList y = RingHom.ker (i.app U.1).hom)
    (hxR : RingTheory.Sequence.IsRegular (A U) x)
    (hyR : RingTheory.Sequence.IsRegular (A U) y)

local notation "chartR" => A U

private abbrev castExterior {M : Type u} [AddCommGroup M] [Module chartR M]
    {a b : ℕ} (h : a = b) : (⋀[chartR]^a M) ≃ₗ[chartR] (⋀[chartR]^b M) :=
  LinearEquiv.ofEq _ _ (congrArg (fun q => ⋀[chartR]^q M) h)

private theorem castExterior_natural {R : Type u} [CommRing R]
    {M M' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    {q q' : ℕ} (h : q = q') (a : M →ₗ[R] M') (m : ⋀[R]^q M) :
    exteriorPower.map q' a
      ((LinearEquiv.ofEq _ _ (congrArg (fun j => ⋀[R]^j M) h)) m) =
    (LinearEquiv.ofEq _ _ (congrArg (fun j => ⋀[R]^j M') h))
      (exteriorPower.map q a m) := by
  subst q'
  rfl

private theorem castExterior_comp {R : Type u} [CommRing R]
    {M : Type u} [AddCommGroup M] [Module R M] {q q' q'' : ℕ}
    (h : q = q') (h' : q' = q'') (m : ⋀[R]^q M) :
    (LinearEquiv.ofEq _ _ (congrArg (fun j => ⋀[R]^j M) h'))
      ((LinearEquiv.ofEq _ _ (congrArg (fun j => ⋀[R]^j M) h)) m) =
    (LinearEquiv.ofEq _ _ (congrArg (fun j => ⋀[R]^j M) (h.trans h'))) m := by
  subst q'; subst q''
  rfl

private theorem extendNegativeDegree_hom {Z P : Scheme.{u}} {i : Z ⟶ P} {U : P.affineOpens}
    (E₀ : Presentation i U) {q q' : ℕ} {r : ℤ} (h : q = q') (hr : -(q : ℤ) = r) :
    (HomologicalComplex.extendXIso (i := q)
      (((tilde.functor (A U)).mapHomologicalComplex (.down ℕ)).obj (listComplex E₀.generators))
      ComplexShape.embeddingDownNat hr).hom ≫
      (tilde.functor (A U)).map (ModuleCat.ofHom (LinearEquiv.ofEq _ _
        (congrArg (fun j => ⋀[A U]^j (Fin E₀.generators.length → A U)) h)).toLinearMap) =
    (HomologicalComplex.extendXIso (i := q')
      (((tilde.functor (A U)).mapHomologicalComplex (.down ℕ)).obj (listComplex E₀.generators))
      ComplexShape.embeddingDownNat (show -(q' : ℤ) = r from h ▸ hr)).hom := by
  subst q'
  let e := HomologicalComplex.extendXIso (i := q)
    (((tilde.functor (A U)).mapHomologicalComplex (.down ℕ)).obj (listComplex E₀.generators))
    ComplexShape.embeddingDownNat hr
  change e.hom ≫ (tilde.functor (A U)).map (𝟙 ((listComplex E₀.generators).X q)) = e.hom
  exact (congrArg (fun f => e.hom ≫ f) ((tilde.functor (A U)).map_id _)).trans
    (Category.comp_id _)

private abbrev generatorMatrix (a : (Fin x.length → chartR) →ₗ[chartR] (Fin y.length → chartR)) :
    Matrix (Fin x.length) (Fin x.length) chartR :=
  fun r s => a (Pi.single s 1) (Fin.cast (hx.trans hy.symm) r)

private theorem compareOrderedWedge
    (a : (Fin x.length → chartR) →ₗ[chartR] (Fin y.length → chartR)) (ha : (listForm y).comp a = listForm x) :
    (castExterior (U := U) (M := Fin y.length → chartR) hy.symm)
      (exteriorPower.map c a ((castExterior (U := U) (M := Fin x.length → chartR) hx) ((orientation x).symm 1))) =
    (generatorMatrix x y hx hy a).det • (orientation y).symm 1 := by
  rw [castExterior_natural hx a, castExterior_comp hx hy.symm]
  exact generatorDeterminant x y (hx.trans hy.symm) a ha _ LinearMap.id

private def orderedKoszulTerm (a : (Fin x.length → chartR) →ₗ[chartR] (Fin y.length → chartR)) :
    (listComplex x).X x.length ⟶ (listComplex y).X y.length :=
  ModuleCat.ofHom (castExterior (U := U) (M := Fin x.length → chartR) hx).toLinearMap ≫
    ModuleCat.ofHom (exteriorPower.map c a) ≫
    ModuleCat.ofHom (castExterior (U := U) (M := Fin y.length → chartR) hy.symm).toLinearMap

private def topKoszulExtension (E : Presentation i U) (h : E.generators.length = c) :
    (koszul E).X (-(c : ℤ)) ≅ tilde ((listComplex E.generators).X E.generators.length) :=
  HomologicalComplex.extendXIso _ _
    (show -(E.generators.length : ℤ) = -(c : ℤ) by rw [h])

private theorem compareKoszul_topComponent (bx by' : Presentation i U)
    (hx : bx.generators.length = c) (hy : by'.generators.length = c)
    (a : generatorMapType bx by')
    (ha : (listForm by'.generators).comp a = listForm bx.generators) :
    (compareKoszul bx by' a ha).f (-(c : ℤ)) =
      (topKoszulExtension bx hx).hom ≫
        (tilde.functor chartR).map (orderedKoszulTerm bx.generators by'.generators hx hy a) ≫
        (topKoszulExtension by' hy).inv := by
  let x := bx.generators
  let y := by'.generators
  let t : Triplet (c : ℤ) := ⟨-(c : ℤ), 0, neg_add_cancel _⟩
  let ex := topKoszulExtension bx hx
  let ey := topKoszulExtension by' hy
  let tx : (listComplex x).X x.length ⟶ (listComplex x).X c :=
    ModuleCat.ofHom (castExterior (U := U) (M := Fin x.length → chartR) hx).toLinearMap
  let ty : (listComplex y).X c ⟶ (listComplex y).X y.length :=
    ModuleCat.ofHom (castExterior (U := U) (M := Fin y.length → chartR) hy.symm).toLinearMap
  let ea : (listComplex x).X c ⟶ (listComplex y).X c := ModuleCat.ofHom (exteriorPower.map c a)
  let j := (tilde.functor chartR).map (tx ≫ ea ≫ ty)
  change (compareKoszul bx by' a ha).f t.p = ex.hom ≫ j ≫ ey.inv
  rw [compareKoszul_component bx by' a ha c]
  let ex' : (koszul bx).X t.p ≅ tilde ((listComplex x).X c) :=
    HomologicalComplex.extendXIso _ _ (i := c) rfl
  let ey' : (koszul by').X t.p ≅ tilde ((listComplex y).X c) :=
    HomologicalComplex.extendXIso _ _ (i := c) rfl
  change ex'.hom ≫ (tilde.functor chartR).map ea ≫ ey'.inv = _
  have hx' : ex.hom ≫ (tilde.functor chartR).map tx = ex'.hom :=
    extendNegativeDegree_hom bx hx (show -(x.length : ℤ) = -(c : ℤ) by rw [hx])
  have hy' : ey'.hom ≫ (tilde.functor chartR).map ty = ey.hom :=
    extendNegativeDegree_hom by' hy.symm (rfl : -(c : ℤ) = -(c : ℤ))
  have hy'' : (tilde.functor chartR).map ty ≫ ey.inv = ey'.inv := by
    apply (cancel_epi ey'.hom).mp
    rw [← Category.assoc, hy', Iso.hom_inv_id, Iso.hom_inv_id]
  calc
    _ = (ex.hom ≫ (tilde.functor chartR).map tx) ≫ (tilde.functor chartR).map ea ≫
        ((tilde.functor chartR).map ty ≫ ey.inv) :=
      congrArg₂ (fun g h => g ≫ (tilde.functor chartR).map ea ≫ h) hx'.symm hy''.symm
    _ = _ := by simp only [j, Functor.map_comp, Category.assoc]

/-- A morphism into internal Hom computes on the corresponding local maps. -/
private theorem evaluateHomOn_precompose {X : Scheme.{u}} (H : InternalMaps.{u})
    {M M' N T : X.Modules} (j : M ⟶ M') (p : T ⟶ internalHom M N)
    (p' : T ⟶ internalHom M' N) (hp : p = p' ≫ H.map j (𝟙 N))
    (s : Γ(T, ⊤)) (v : HomOn M' N ⊤)
    (hv : p'.app ⊤ s = (homToSheaf M' N).app (op ⊤) v)
    (x : Γ(M, ⊤)) (y : Γ(M', ⊤)) (hy : j.app ⊤ x = y) :
    ∃ w : HomOn M N ⊤, p.app ⊤ s = (homToSheaf M N).app (op ⊤) w ∧
      w.val.apply (Over.mk (𝟙 (⊤ : X.Opens))) x =
      v.val.apply (Over.mk (𝟙 (⊤ : X.Opens))) y := by
  obtain ⟨w, hw, hw'⟩ := H.app j (𝟙 N) ⊤ v
  refine ⟨w, ?_, ?_⟩
  · have hs := congrArg (fun m : T ⟶ internalHom M N => m.app ⊤ s) hp
    exact hs.trans ((congrArg ((H.map j (𝟙 N)).app ⊤) hv).trans hw)
  · have hx := hw' (Over.mk (𝟙 (⊤ : X.Opens))) x
    exact hx.trans (congrArg (v.val.apply (Over.mk (𝟙 (⊤ : X.Opens)))) hy)

open Specs.SchemeFoundations.SignedHomOpenRestrictionComposition (projection)

private theorem signedProjection_naturality {X : Scheme.{u}}
    {H : InternalMaps.{u}} (S : SignedModel H)
    {K K' T : CochainComplex X.Modules ℤ} (f : K ⟶ K') (r : ℤ) (t : Triplet r)
    {M M' N : X.Modules} (ex : K.X t.p ≅ M) (ey : K'.X t.p ≅ M') (b : T.X t.q ≅ N)
    (j : M ⟶ M') (hf : f.f t.p = ex.hom ≫ j ≫ ey.inv) :
    (totalMap S f (𝟙 T)).f r ≫ (projection S K T r t ≫ H.map ex.inv b.hom) =
      (projection S K' T r t ≫ H.map ey.inv b.hom) ≫ H.map j (𝟙 N) := by
  let px := projection S K T r t
  let py := projection S K' T r t
  have hp : (totalMap S f (𝟙 T)).f r ≫ px =
      py ≫ H.map (f.f t.p) (𝟙 (T.X t.q)) := S.map_degree f (𝟙 T) r t
  have hl : H.map (f.f t.p) (𝟙 (T.X t.q)) ≫ H.map ex.inv b.hom =
      H.map (j ≫ ey.inv) b.hom := by
    simpa only [hf, Category.assoc, Category.id_comp, Iso.inv_hom_id_assoc] using
      homComposition H (f.f t.p) ex.inv (𝟙 (T.X t.q)) b.hom
  have hr : H.map ey.inv b.hom ≫ H.map j (𝟙 N) = H.map (j ≫ ey.inv) b.hom := by
    simpa only [Category.comp_id] using homComposition H ey.inv j b.hom (𝟙 N)
  calc
    _ = (py ≫ H.map (f.f t.p) (𝟙 (T.X t.q))) ≫ H.map ex.inv b.hom := by
      rw [← Category.assoc, hp]
    _ = py ≫ H.map (j ≫ ey.inv) b.hom :=
      (Category.assoc _ _ _).trans (congrArg (fun g => py ≫ g) hl)
    _ = _ := (congrArg (fun g => py ≫ g) hr.symm).trans (Category.assoc _ _ _).symm


private def signedTopProjection {Z P : Scheme.{u}} {i : Z ⟶ P} {U : P.affineOpens}
    {H : InternalMaps.{u}} (S : SignedModel H) (N : P.Modules)
    (B : Presentation i U) (c : ℕ) (h : B.generators.length = c) :
    (signedDual S B N).X (c : ℤ) ⟶
      internalHom (tilde ((listComplex B.generators).X B.generators.length)) ((restrict U).obj N) :=
  let T := singleZero ((restrict U).obj N)
  let t : Triplet (c : ℤ) := ⟨-(c : ℤ), 0, neg_add_cancel _⟩
  projection S (koszul B) T (c : ℤ) t ≫
    H.map (topKoszulExtension B h).inv (HomologicalComplex.singleObjXSelf (.up ℤ) 0 _).hom

/-- The signed comparison on the top term precomposes by the top Koszul map. -/
private theorem signedTopProjection_compare {Z P : Scheme.{u}} {i : Z ⟶ P} {U : P.affineOpens}
    {H : InternalMaps.{u}} (S : SignedModel H) (N : P.Modules)
    (B B' : Presentation i U) (c : ℕ) (h : B.generators.length = c)
    (h' : B'.generators.length = c)
    (a : generatorMapType B B') (ha : (listForm B'.generators).comp a = listForm B.generators) :
    (totalMap S (compareKoszul B B' a ha) (𝟙 (singleZero ((restrict U).obj N)))).f (c : ℤ) ≫
      signedTopProjection S N B c h =
      signedTopProjection S N B' c h' ≫ H.map
        ((tilde.functor (A U)).map (orderedKoszulTerm B.generators B'.generators h h' a))
        (𝟙 ((restrict U).obj N)) := by
  let T := singleZero ((restrict U).obj N)
  let s := HomologicalComplex.singleObjXSelf (.up ℤ) 0 ((restrict U).obj N)
  let t : Triplet (c : ℤ) := ⟨-(c : ℤ), 0, neg_add_cancel _⟩
  let ex := topKoszulExtension B h
  let ey := topKoszulExtension B' h'
  let f := compareKoszul B B' a ha
  let q := (tilde.functor (A U)).map (orderedKoszulTerm B.generators B'.generators h h' a)
  have hf : f.f t.p = ex.hom ≫ q ≫ ey.inv := compareKoszul_topComponent B B' h h' a ha
  exact signedProjection_naturality S f (c : ℤ) t ex ey s q hf

/-- On the ordered generator, the map of dual top terms evaluates at the determinant multiple. -/
private theorem signedOrderedEvaluation {Z P : Scheme.{u}} {i : Z ⟶ P} {U : P.affineOpens}
    {H : InternalMaps.{u}} (S : SignedModel H) (N : P.Modules)
    (B B' : Presentation i U) (c : ℕ) (h : B.generators.length = c)
    (h' : B'.generators.length = c)
    (a : generatorMapType B B') (ha : (listForm B'.generators).comp a = listForm B.generators)
    (s : Γ((signedDual S B' N).X (c : ℤ), ⊤))
    (v : HomOn (tilde ((listComplex B'.generators).X B'.generators.length)) ((restrict U).obj N) ⊤)
    (hv : (signedTopProjection S N B' c h').app ⊤ s = (homToSheaf _ _).app (op ⊤) v) :
    ∃ w : HomOn (tilde ((listComplex B.generators).X B.generators.length)) ((restrict U).obj N) ⊤,
      ((totalMap S (compareKoszul B B' a ha) (𝟙 (singleZero ((restrict U).obj N)))).f (c : ℤ) ≫
        signedTopProjection S N B c h).app ⊤ s = (homToSheaf _ _).app (op ⊤) w ∧
      w.val.apply (Over.mk (𝟙 (⊤ : (Specs.SchemeFoundations.AffineRegularImmersionKoszulModel.chart U).Opens)))
        (tilde.toOpen _ ⊤ ((orientation B.generators).symm 1)) =
      v.val.apply (Over.mk (𝟙 (⊤ : (Specs.SchemeFoundations.AffineRegularImmersionKoszulModel.chart U).Opens)))
        (tilde.toOpen _ ⊤ ((generatorMatrix B.generators B'.generators h h' a).det •
          (orientation B'.generators).symm 1)) := by
  let z := (orientation B.generators).symm 1
  let d := (generatorMatrix B.generators B'.generators h h' a).det
  let y := d • (orientation B'.generators).symm 1
  let q := orderedKoszulTerm B.generators B'.generators h h' a
  have hq : q z = y := compareOrderedWedge B.generators B'.generators h h' a ha
  have hw := (tilde_map_top q z).trans (congrArg (tilde.toOpen _ ⊤) hq)
  exact evaluateHomOn_precompose H _ _ _ (signedTopProjection_compare S N B B' c h h' a ha)
    s v hv (tilde.toOpen _ ⊤ z) (tilde.toOpen _ ⊤ y) hw

end TopExteriorComparison


open _root_.AdvCommAlg.Koszul.SelfDuality
section SameChartRoofs

variable {Z P : Scheme.{u}} {i : Z ⟶ P} {U : P.affineOpens} {B B' : Presentation i U}
variable {H : InternalMaps.{u}} {S : SignedModel H} {N : P.Modules}
variable {I : InjectiveComplex P} {ρ : singleZero N ⟶ I.obj}
variable {b : Augmentation B} {b' : Augmentation B'}
variable (m : ResolutionComparison B b S ρ) (m' : ResolutionComparison B' b' S ρ)

private theorem compareKoszul_roof (a : generatorMapType B B')
    (ha : (listForm B'.generators).comp a = listForm B.generators) (r : ℤ) :
    let N₀ := singleZero ((restrict U).obj N)
    let f := compareKoszul B B' a ha
    letI := m.precompose
    letI := m'.precompose
    letI := m.postcompose
    letI := m'.postcompose
    HomologicalComplex.homologyMap (totalMap S f (𝟙 N₀)) r ≫
        (signedHomRoof S b.map m.coefficients r).hom =
      (signedHomRoof S b'.map m'.coefficients r).hom := by
  dsimp only
  letI := m.precompose
  letI := m'.precompose
  letI := m.postcompose
  letI := m'.postcompose
  have hcoeff := resolutionCoefficients_eq B B' m m'
  let K := (Specs.SchemeFoundations.AffineRegularImmersionKoszulModel.restrictComplex U).obj I.obj
  letI : QuasiIso (totalMap S (𝟙 (koszul B')) m.coefficients) := hcoeff ▸ m'.postcompose
  have hv := signedHomRoof_naturality S b.map b'.map m.coefficients
    (compareKoszul B B' a ha) (compareKoszul_augmentation B B' a ha b b') r
  refine hv.trans ?_
  let u := asIso (HomologicalComplex.homologyMap (totalMap S b'.map (𝟙 K)) r)
  change HomologicalComplex.homologyMap (totalMap S (𝟙 (koszul B')) m.coefficients) r ≫ u.inv =
    HomologicalComplex.homologyMap (totalMap S (𝟙 (koszul B')) m'.coefficients) r ≫ u.inv
  exact congrArg (fun k => HomologicalComplex.homologyMap (totalMap S (𝟙 (koszul B')) k) r ≫ u.inv) hcoeff

end SameChartRoofs

section SignedTopEvaluation

variable {Z P : Scheme.{u}} {i : Z ⟶ P} {U : P.affineOpens}
variable {H : InternalMaps.{u}} {S : SignedModel H} {N : P.Modules}
variable (B : Presentation i U) (s : SignedComparison S B N) (q : TopQuotient B N)

include s q in
private theorem signedTopIsZero :
    IsZero ((signedDual S B N).X ((B.generators.length : ℤ) + 1)) :=
  q.nextZero.of_iso ((HomologicalComplex.eval _ _ ((B.generators.length : ℤ) + 1)).mapIso s.iso).symm

private theorem signedTopClass_eval
    (x : Γ((signedDual S B N).X (B.generators.length : ℤ), ⊤))
    (g : HomOn (tilde ((listComplex B.generators).X B.generators.length)) ((restrict U).obj N) ⊤)
    (hg : (topProjection S B N).app ⊤ x = (homToSheaf _ _).app (op ⊤) g) :
    (Specs.SchemeFoundations.AffineRegularImmersionKoszulModel.topClass _ (signedTopIsZero B s q) ≫
      (HomologicalComplex.homologyMapIso s.iso (B.generators.length : ℤ)).inv ≫ q.iso.hom).app ⊤ x =
    tilde.toOpen (coefficientQuotient B N) ⊤
      ((RingHom.ker (i.app U.1).hom • (⊤ : Submodule (A U) Γ(N, U.1))).mkQ
        ((chartSections U N).hom (g.val.apply (Over.mk (𝟙 (⊤ : (Specs.SchemeFoundations.AffineRegularImmersionKoszulModel.chart U).Opens)))
          (tilde.toOpen _ ⊤ ((orientation B.generators).symm 1))))) := by
  let r : ℤ := B.generators.length
  let j := (topTerm B N).symm ≪≫ (HomologicalComplex.eval _ _ r).mapIso s.iso
  let k := HomologicalComplex.homologyMapIso s.iso r
  obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso (j.hom.app ⊤)).surjective x
  obtain ⟨v, rfl⟩ := (ConcreteCategory.bijective_of_isIso (tilde.toOpen _ ⊤)).surjective y
  obtain ⟨g', hg', hgv'⟩ := s.top_formula v
  letI := SchemeFoundations.LineBundles.homSections (Specs.SchemeFoundations.AffineRegularImmersionKoszulModel.chart U)
    (tilde ((listComplex B.generators).X B.generators.length)) ((restrict U).obj N)
  have hgg : g = g' := by
    let e := (PresheafOfModules.evaluation (Specs.SchemeFoundations.AffineRegularImmersionKoszulModel.chart U).ringCatSheaf.obj (op ⊤)).mapIso
      (asIso (homToSheaf (tilde ((listComplex B.generators).X B.generators.length)) ((restrict U).obj N)))
    apply (ConcreteCategory.bijective_of_isIso e.hom).injective
    exact hg.symm.trans hg'
  subst g
  rw [hgv', s.coefficient_formula]
  let ev (f : tilde ((SelfDuality.cochainComplex Γ(N, U.1) B.generators).X B.generators.length) ⟶
      tilde (coefficientQuotient B N)) := f.app ⊤ (tilde.toOpen _ ⊤ v)
  let hS := signedTopIsZero B s q
  change ev (j.hom ≫ Specs.SchemeFoundations.AffineRegularImmersionKoszulModel.topClass r hS ≫
    k.inv ≫ q.iso.hom) = _
  have eq := topClass_naturality s.iso.hom r q.nextZero hS
  have h₁ : (topTerm B N).inv ≫ Specs.SchemeFoundations.AffineRegularImmersionKoszulModel.topClass r
      q.nextZero ≫ k.hom =
    j.hom ≫ Specs.SchemeFoundations.AffineRegularImmersionKoszulModel.topClass r hS := by
    change (topTerm B N).inv ≫ Specs.SchemeFoundations.AffineRegularImmersionKoszulModel.topClass r
      q.nextZero ≫ HomologicalComplex.homologyMap s.iso.hom r =
      ((topTerm B N).inv ≫ s.iso.hom.f r) ≫ Specs.SchemeFoundations.AffineRegularImmersionKoszulModel.topClass r hS
    exact (congrArg (fun f => (topTerm B N).inv ≫ f) eq).trans (Category.assoc _ _ _).symm
  have h₂ : j.hom ≫ Specs.SchemeFoundations.AffineRegularImmersionKoszulModel.topClass r hS ≫
      k.inv ≫ q.iso.hom = (tilde.functor (A U)).map (quotientEvaluation B N) := by
    rw [← Category.assoc, h₁.symm]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    exact (congrArg (fun f => (topTerm B N).inv ≫ f) q.evaluation).trans
      ((topTerm B N).inv_hom_id_assoc _)
  refine (congrArg ev h₂).trans ?_
  exact tilde_map_top (quotientEvaluation B N) v

private theorem signedTopClass_eval_comp {M : (Specs.SchemeFoundations.AffineRegularImmersionKoszulModel.chart U).Modules}
    (e : (signedDual S B N).homology (B.generators.length : ℤ) ≅ M)
    (x : Γ((signedDual S B N).X (B.generators.length : ℤ), ⊤))
    (g : HomOn (tilde ((listComplex B.generators).X B.generators.length)) ((restrict U).obj N) ⊤)
    (hg : (topProjection S B N).app ⊤ x = (homToSheaf _ _).app (op ⊤) g) :
    (Specs.SchemeFoundations.AffineRegularImmersionKoszulModel.topClass _ (signedTopIsZero B s q) ≫ e.hom).app ⊤ x =
      ((q.iso.symm ≪≫ HomologicalComplex.homologyMapIso s.iso (B.generators.length : ℤ) ≪≫ e).hom).app ⊤
        (tilde.toOpen (coefficientQuotient B N) ⊤
          ((RingHom.ker (i.app U.1).hom • (⊤ : Submodule (A U) Γ(N, U.1))).mkQ
            ((chartSections U N).hom (g.val.apply (Over.mk (𝟙 (⊤ : (Specs.SchemeFoundations.AffineRegularImmersionKoszulModel.chart U).Opens)))
              (tilde.toOpen _ ⊤ ((orientation B.generators).symm 1)))))) := by
  let t := Specs.SchemeFoundations.AffineRegularImmersionKoszulModel.topClass _ (signedTopIsZero B s q)
  let k := HomologicalComplex.homologyMapIso s.iso (B.generators.length : ℤ)
  let j := q.iso.symm ≪≫ k ≪≫ e
  have hc : (t ≫ k.inv ≫ q.iso.hom) ≫ j.hom = t ≫ e.hom := by
    simp only [j, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  have he := congrArg (fun f : _ ⟶ M => f.app ⊤ x) hc
  change j.hom.app ⊤ ((t ≫ k.inv ≫ q.iso.hom).app ⊤ x) = (t ≫ e.hom).app ⊤ x at he
  exact he.symm.trans (congrArg (j.hom.app ⊤) (signedTopClass_eval B s q x g hg))

end SignedTopEvaluation

private def AffineRoofCommutes {C : Type*} [Category C] {X Y T : C}
    (f : X ⟶ Y) (e : Y ≅ T) (e' : X ≅ T) : Prop :=
  f ≫ e.hom = e'.hom

private theorem composeIsoNaturality {C : Type*} [Category C] {X Y T W : C}
    (f : X ⟶ Y) (e : Y ≅ T) (e' : X ≅ T) (q : T ≅ W)
    (h : f ≫ e.hom = e'.hom) :
    AffineRoofCommutes f (e ≪≫ q) (e' ≪≫ q) :=
  (Category.assoc _ _ _).symm.trans (congrArg (fun g => g ≫ q.hom) h)

section

variable {Z P : Scheme.{u}} {i : Z ⟶ P} {U : P.affineOpens}
variable {A₀ : ClosedAdjunction i} {H : InternalMaps.{u}} {F : ClosedHom A₀ H}
  {S : SignedModel H} {D : DerivedModel H S} {C : SectionsComparison D}
  {I : InjectiveComplex P} {L : InjectiveAdjunction A₀ I}
variable (G : HomAdjunction F C L) {N : P.Modules} {ρ : shapeSingle P N ⟶ I.obj}

private theorem cohomologyComparisonOfResolution_compare {B B' : Presentation i U}
    {b : Augmentation B} {b' : Augmentation B'}
    (m : ResolutionComparison B b S ρ) (m' : ResolutionComparison B' b' S ρ)
    (a : generatorMapType B B') (ha : (listForm B'.generators).comp a = listForm B.generators)
    (r : ℤ) :
    AffineRoofCommutes
      (HomologicalComplex.homologyMap
        (totalMap S (compareKoszul B B' a ha) (𝟙 (singleZero ((restrict U).obj N)))) r)
      (cohomologyComparisonOfResolution G B m r)
      (cohomologyComparisonOfResolution G B' m' r) := by
  letI := m.precompose
  letI := m'.precompose
  letI := m.postcompose
  letI := m'.postcompose
  let e := signedUnitRestriction (i := i) S I U
  let q := restrictedSignedRoof S b.map m.coefficients e r
  let q' := restrictedSignedRoof S b'.map m'.coefficients e r
  exact composeIsoNaturality (HomologicalComplex.homologyMap _ r) q q' (cohomologyTail G U r)
    (restrictedSignedRoof_naturality S b.map b'.map m.coefficients m'.coefficients e _ r
      (compareKoszul_roof m m' a ha r))

end

private abbrev signedQuotientSection {Z P : Scheme.{u}} {i : Z ⟶ P} {U : P.affineOpens}
    {H : InternalMaps.{u}} {S : SignedModel H} {N M : P.Modules}
    (B : Presentation i U) (s : SignedComparison S B N) (q : TopQuotient B N)
    (c : ℕ) (h : B.generators.length = c)
    (e : (signedDual S B N).homology (c : ℤ) ≅ (restrict U).obj M)
    (t : Γ(N, U.1)) : Γ(M, U.1) :=
  (chartSections U M).hom
    ((((gradedAlgebraicQuotient B N q c h).symm ≪≫
      HomologicalComplex.homologyMapIso s.iso (c : ℤ) ≪≫ e).hom).app ⊤
      (tilde.toOpen (coefficientQuotient B N) ⊤
        ((RingHom.ker (i.app U.1).hom • (⊤ : Submodule (A U) Γ(N, U.1))).mkQ t)))


section SignedSection

open scoped Pointwise

variable {Z P : Scheme.{u}} {i : Z ⟶ P} {c : ℕ}
variable {A₀ : ClosedAdjunction i} {H : InternalMaps.{u}} {F : ClosedHom A₀ H}
  {S : SignedModel H} {D : DerivedModel H S} {C : SectionsComparison D}
  {I : InjectiveComplex P} {L : InjectiveAdjunction A₀ I}
variable (G : HomAdjunction F C L) {N : P.Modules} {ρ : shapeSingle P N ⟶ I.obj}

private theorem signedGradeNextZero {U : P.affineOpens} (B : Presentation i U)
    (s : SignedComparison S B N) (q : TopQuotient B N) (r : ℕ) (h : B.generators.length = r) :
    IsZero ((signedDual S B N).X ((r : ℤ)+1)) := by
  subst r
  exact signedTopIsZero B s q

private theorem signedNextZero (B : RegularChart i c) (b : LocalComparison S B ρ) :
    IsZero ((chartDual S B N).X ((c : ℤ)+1)) :=
  signedGradeNextZero (presentation B) b.signed b.top c B.length_eq

private abbrev quotientSection (B : RegularChart i c) (b : LocalComparison S B ρ)
    (t : Γ(N, B.U.1)) : Γ((push i).obj ((asInjective L).obj.homology (c : ℤ)), B.U.1) :=
  signedQuotientSection (presentation B) b.signed b.top c B.length_eq (signedCohomologyToPush G B b) t

end SignedSection

private theorem signedTopClass_eval_grade {Z P : Scheme.{u}} {i : Z ⟶ P} {U : P.affineOpens}
    {H : InternalMaps.{u}} {S : SignedModel H} {N M : P.Modules}
    (B : Presentation i U) (s : SignedComparison S B N) (q : TopQuotient B N)
    (c : ℕ) (h : B.generators.length = c) (z : IsZero ((signedDual S B N).X ((c : ℤ)+1)))
    (e : (signedDual S B N).homology (c : ℤ) ≅ (restrict U).obj M)
    (x : Γ((signedDual S B N).X (c : ℤ), ⊤))
    (g : HomOn (tilde ((listComplex B.generators).X B.generators.length)) ((restrict U).obj N) ⊤)
    (hg : (signedTopProjection S N B c h).app ⊤ x = (homToSheaf _ _).app (op ⊤) g) :
    (chartSections U M).hom ((Specs.SchemeFoundations.AffineRegularImmersionKoszulModel.topClass (c : ℤ) z ≫ e.hom).app ⊤ x) =
      signedQuotientSection B s q c h e ((chartSections U N).hom
        (g.val.apply (Over.mk (𝟙 (⊤ : (Specs.SchemeFoundations.AffineRegularImmersionKoszulModel.chart U).Opens)))
          (tilde.toOpen _ ⊤ ((orientation B.generators).symm 1)))) := by
  subst c
  exact congrArg (chartSections U M).hom (signedTopClass_eval_comp B s q e x g hg)

private theorem signedTopSection_evaluates {Z P : Scheme.{u}} {i : Z ⟶ P} {U : P.affineOpens}
    {H : InternalMaps.{u}} {S : SignedModel H} {N : P.Modules}
    (B : Presentation i U) (s : SignedComparison S B N) (c : ℕ) (h : B.generators.length = c)
    (v : (_root_.AdvCommAlg.Koszul.SelfDuality.determinantLine B.generators) →ₗ[A U] Γ(N, U.1)) :
    ∃ (x : Γ((signedDual S B N).X (c : ℤ), ⊤))
       (g : HomOn (tilde ((listComplex B.generators).X B.generators.length)) ((restrict U).obj N) ⊤),
       (signedTopProjection S N B c h).app ⊤ x = (homToSheaf _ _).app (op ⊤) g ∧
       ∀ w : (_root_.AdvCommAlg.Koszul.SelfDuality.determinantLine B.generators),
         (chartSections U N).hom (g.val.apply (Over.mk (𝟙 (⊤ : (Specs.SchemeFoundations.AffineRegularImmersionKoszulModel.chart U).Opens)))
           (tilde.toOpen _ ⊤ w)) = v w := by
  subst c
  let x := ((topTerm B N).inv ≫ s.iso.hom.f (B.generators.length : ℤ)).app ⊤ (tilde.toOpen _ ⊤ v)
  obtain ⟨g, hg, hval⟩ := s.top_formula v
  refine ⟨x, g, hg, fun w => ?_⟩
  exact (congrArg (chartSections U N).hom (hval w)).trans (s.coefficient_formula (v w))

/-- A generator lift acts on the normalized top quotient through its determinant. -/
private theorem signedQuotientSection_compare {Z P : Scheme.{u}} {i : Z ⟶ P} {U : P.affineOpens}
    {H : InternalMaps.{u}} {S : SignedModel H} {N M : P.Modules}
    (B B' : Presentation i U) (b : SignedComparison S B N) (b' : SignedComparison S B' N)
    (q : TopQuotient B N) (q' : TopQuotient B' N)
    (c : ℕ) (h : B.generators.length = c) (h' : B'.generators.length = c)
    (z : IsZero ((signedDual S B N).X ((c : ℤ)+1)))
    (z' : IsZero ((signedDual S B' N).X ((c : ℤ)+1)))
    (e : (signedDual S B N).homology (c : ℤ) ≅ (restrict U).obj M)
    (e' : (signedDual S B' N).homology (c : ℤ) ≅ (restrict U).obj M)
    (a : generatorMapType B B') (ha : (listForm B'.generators).comp a = listForm B.generators)
    (hc : HomologicalComplex.homologyMap
      (totalMap S (compareKoszul B B' a ha) (𝟙 (singleZero ((restrict U).obj N)))) (c : ℤ) ≫ e.hom =
        e'.hom)
    (t : Γ(N, U.1)) :
    signedQuotientSection B b q c h e ((generatorMatrix B.generators B'.generators h h' a).det • t) =
      signedQuotientSection B' b' q' c h' e' t := by
  let d := (generatorMatrix B.generators B'.generators h h' a).det
  let f := totalMap S (compareKoszul B B' a ha) (𝟙 (singleZero ((restrict U).obj N)))
  let w := (orientation B'.generators).symm 1
  let v := (orientation B'.generators).toLinearMap.smulRight t
  have ht : v w = t := by
    simp only [v, w, LinearMap.smulRight_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, one_smul]
  obtain ⟨x, g', hproj', hval⟩ := signedTopSection_evaluates B' b' c h' v
  obtain ⟨g, hproj, hdet⟩ := signedOrderedEvaluation S N B B' c h h' a ha x g' hproj'
  have hval' : (chartSections U N).hom (g.val.apply (Over.mk (𝟙 (⊤ : (Specs.SchemeFoundations.AffineRegularImmersionKoszulModel.chart U).Opens)))
      (tilde.toOpen _ ⊤ ((orientation B.generators).symm 1))) = d • t :=
    (congrArg (chartSections U N).hom hdet).trans
      ((hval (d • w)).trans ((v.map_smul d w).trans (congrArg (d • ·) ht)))
  have left := signedTopClass_eval_grade B b q c h z e ((f.f (c : ℤ)).app ⊤ x) g hproj
  have right := signedTopClass_eval_grade B' b' q' c h' z' e' x g' hproj'
  have left' := left.trans (congrArg (signedQuotientSection B b q c h e) hval')
  have right' := right.trans (congrArg (signedQuotientSection B' b' q' c h' e') ((hval w).trans ht))
  have hp := topClass_compareSections f (c : ℤ) z' z e.hom e'.hom hc x
  exact left'.symm.trans ((congrArg (chartSections U M).hom hp).trans right')

section QuotientChangeOfGenerators

variable {Z P : Scheme.{u}} {i : Z ⟶ P} {U : P.affineOpens}
variable {A₀ : ClosedAdjunction i} {H : InternalMaps.{u}} {F : ClosedHom A₀ H}
  {S : SignedModel H} {D : DerivedModel H S} {C : SectionsComparison D}
  {I : InjectiveComplex P} {L : InjectiveAdjunction A₀ I}
variable (G : HomAdjunction F C L) {N : P.Modules} {ρ : shapeSingle P N ⟶ I.obj}

private theorem quotientSection_compare {B B' : Presentation i U}
    {b : Augmentation B} {b' : Augmentation B'}
    (m : ResolutionComparison B b S ρ) (m' : ResolutionComparison B' b' S ρ)
    (s : SignedComparison S B N) (s' : SignedComparison S B' N)
    (q : TopQuotient B N) (q' : TopQuotient B' N)
    (r : ℕ) (h : B.generators.length = r) (h' : B'.generators.length = r)
    (a : generatorMapType B B') (ha : (listForm B'.generators).comp a = listForm B.generators)
    (t : Γ(N, U.1)) :
    signedQuotientSection B s q r h (cohomologyComparisonOfResolution G B m (r : ℤ))
      ((generatorMatrix B.generators B'.generators h h' a).det • t) =
    signedQuotientSection B' s' q' r h' (cohomologyComparisonOfResolution G B' m' (r : ℤ)) t :=
  signedQuotientSection_compare B B' s s' q q' r h h' (signedGradeNextZero B s q r h)
    (signedGradeNextZero B' s' q' r h') (cohomologyComparisonOfResolution G B m (r : ℤ))
    (cohomologyComparisonOfResolution G B' m' (r : ℤ)) a ha
    (cohomologyComparisonOfResolution_compare G m m' a ha (r : ℤ)) t

end QuotientChangeOfGenerators

end ChangeOfGenerators

end ChartModels


namespace ChartModels

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 550000
set_option maxRecDepth 1500
set_option linter.style.haveILetI false

private theorem orderedCotangentBasis {R : Type u} [CommRing R] (l : List R)
    (h : RingTheory.Sequence.IsRegular R l) (J : Ideal R) (hJ : Ideal.ofList l = J) :
    ∃ b : Module.Basis (Fin l.length) (R ⧸ J) J.Cotangent,
      ∀ j, b j = J.toCotangent ⟨l.get j, hJ ▸ Ideal.subset_span (List.get_mem _ _)⟩ := by
  subst J
  exact AdvCommAlg.RegularSequence.AssociatedGraded.conormalBasis l h

variable {Z P : Scheme.{u}} {i : Z ⟶ P} [IsClosedImmersion i] {c : ℕ}

private abbrev chartGenerator (B : RegularChart i c) (j : Fin c) :
    RingHom.ker (i.app B.U.1).hom :=
  ⟨B.generators.get (Fin.cast B.length_eq.symm j),
    B.ideal_eq ▸ Ideal.subset_span (List.get_mem _ _)⟩

private theorem conormalModuleBasis (B : RegularChart i c) :
    ∃ b : Module.Basis (Fin c) Γ(Z, i ⁻¹ᵁ B.U.1) (conormalModule i B.U),
      ∀ j, b j = (RingHom.ker (i.app B.U.1).hom).toCotangent (chartGenerator B j) := by
  let J := RingHom.ker (i.app B.U.1).hom
  let Q := Γ(Z, i ⁻¹ᵁ B.U.1)
  let M := conormalModule i B.U
  obtain ⟨b, hb⟩ := orderedCotangentBasis B.generators B.regular J B.ideal_eq
  let b₀ : Module.Basis (Fin c) (chartRing B ⧸ J) J.Cotangent :=
    b.reindex (finCongr B.length_eq)
  let e := quotientRingIso i B.U
  letI : Module Q J.Cotangent := M.isModule
  have hs (r : chartRing B ⧸ J) (m : J.Cotangent) : e r • m = r • m := by
    change e.symm (e r) • m = r • m
    rw [RingEquiv.symm_apply_apply]
  refine ⟨b₀.mapCoeffs e hs, fun j => ?_⟩
  exact (Module.Basis.mapCoeffs_apply b₀ e hs j).trans
    ((Module.Basis.reindex_apply b (finCongr B.length_eq) j).trans
      (hb (Fin.cast B.length_eq.symm j)))

private theorem tilde_toOpen_unit_one (R : CommRingCat.{u}) (W : (Spec R).Opens) :
    (tildeSelf (R := R)).inv.app W (1 : Γ(Spec R, W)) =
      tilde.toOpen (ModuleCat.of R R) W (1 : R) := by
  change (1 : Γ(Spec R, W)) = AlgebraicGeometry.StructureSheaf.toOpenₗ R R W 1
  rw [AlgebraicGeometry.StructureSheaf.toOpenₗ_eq_const,
    AlgebraicGeometry.StructureSheaf.const_one]

private theorem chartSections_top_one {X : Scheme.{u}} (U : X.affineOpens) {M : X.Modules}
    (a : unit (Spec Γ(X, U.1)) ⟶ M.restrict U.2.fromSpec)
    (he : U.2.fromSpec ''ᵁ (U.2.fromSpec ⁻¹ᵁ U.1) = U.1) :
    M.presheaf.map (eqToHom he.symm).op
      ((M.restrictAppIso U.2.fromSpec (U.2.fromSpec ⁻¹ᵁ U.1)).hom
        (a.app (U.2.fromSpec ⁻¹ᵁ U.1) (1 : Γ(Spec Γ(X, U.1), U.2.fromSpec ⁻¹ᵁ U.1)))) =
      (chartSections U M).hom (a.app ⊤ (1 : Γ(Spec Γ(X, U.1), ⊤))) := by
  have h := U.2.fromSpec_preimage_self
  generalize U.2.fromSpec ⁻¹ᵁ U.1 = V at h he ⊢
  subst V
  rfl

open private basisCofan basisCofanIsColimit changeCofan frameOfCofan frameOfCofan_apply
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.TopExteriorPullback

private theorem conormalFrame (B : RegularChart i c) :
    ∃ f : LocalFrame (conormal i) (i ⁻¹ᵁ B.U.1) c,
      ∀ j, f.basis (Over.mk (𝟙 (i ⁻¹ᵁ B.U.1))) j =
        conormalSection i B.U.1 (chartGenerator B j) := by
  obtain ⟨b, hb⟩ := conormalModuleBasis B
  let U := closedChart i B.U
  let R := Γ(Z, U.1)
  let g := U.2.fromSpec
  let E := SchemeFoundations.ConormalAffineSections.conormalAffineChartIso i B.U
  let a (j : Fin c) := (basisCofan b).inj j
  let k (j : Fin c) := (tildeSelf (R := R)).inv ≫ (tilde.functor R).map (a j) ≫ E.hom
  have hk : IsColimit (Cofan.mk ((conormal i).restrict g) k) :=
    changeCofan _ _ (tildeSelf (R := R)).symm E (fun _ ↦ rfl)
      (isColimitCofanMkObjOfIsColimit (tilde.functor R) _ _ (basisCofanIsColimit b))
  refine ⟨frameOfCofan g U.2.opensRange_fromSpec k hk, ?_⟩
  intro j
  rw [frameOfCofan_apply]
  have hU : g ''ᵁ (g ⁻¹ᵁ U.1) = U.1 := by
    rw [g.image_preimage_eq_opensRange_inf, U.2.opensRange_fromSpec, inf_idem]
  refine (chartSections_top_one U (k j) hU).trans ?_
  have h1 : (k j).app ⊤ (1 : Γ(Spec R, ⊤)) =
      E.hom.app ⊤ (tilde.toOpen (conormalModule i B.U) ⊤ (b j)) := by
    change E.hom.app ⊤ ((tilde.map (a j)).app ⊤ ((tildeSelf (R := R)).inv.app ⊤ (1 : Γ(Spec R, ⊤)))) = _
    rw [tilde_toOpen_unit_one]
    have hm := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (tilde.toOpen_map_app (a j) ⊤)) (1 : R)
    change (tilde.map (a j)).app ⊤ (tilde.toOpen _ ⊤ (1 : R)) = tilde.toOpen _ ⊤ ((a j) (1 : R)) at hm
    rw [hm]
    change E.hom.app ⊤ (tilde.toOpen _ ⊤ ((1 : R) • b j)) = _
    rw [one_smul]
  refine (congrArg ((chartSections U (conormal i)).hom) h1).trans ?_
  exact (congrArg (fun m => (chartSections U (conormal i)).hom
    (E.hom.app ⊤ (tilde.toOpen (conormalModule i B.U) ⊤ m))) (hb j)).trans
    (SchemeFoundations.ConormalAffineSections.conormalAffineChartIso_quotient i B.U (chartGenerator B j))

theorem closedWedgeFrame_exists (B : RegularChart i c) :
    ∃ d : LocalFrame (exteriorPower (conormal i) c) (i ⁻¹ᵁ B.U.1) 1,
      d.basis (Over.mk (𝟙 (i ⁻¹ᵁ B.U.1))) 0 = conormalWedge B := by
  obtain ⟨f, hf⟩ := conormalFrame B
  obtain ⟨d, hd⟩ := _root_.SchemeFoundations.exteriorPower_hasDeterminantFrame
    (conormal i) (i ⁻¹ᵁ B.U.1) c f
  refine ⟨d, (hd _).trans ?_⟩
  exact congrArg (exteriorProduct (conormal i) c (i ⁻¹ᵁ B.U.1)) (funext hf)

open private dualFrame shrinkFrame dualSectionsEquiv dualSectionsEquiv_apply homSectionIso evaluateDual
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DeterminantExactSequence

theorem closedWedgeDualFrame_exists (B : RegularChart i c) :
    ∃ d : LocalFrame (dual (exteriorPower (conormal i) c)) (i ⁻¹ᵁ B.U.1) 1,
      ∃ a : HomOn (exteriorPower (conormal i) c) (unit Z) (i ⁻¹ᵁ B.U.1),
        (homToSheaf _ _).app (op (i ⁻¹ᵁ B.U.1)) a = d.basis (Over.mk (𝟙 (i ⁻¹ᵁ B.U.1))) 0 ∧
        a.val.apply (Over.mk (𝟙 (i ⁻¹ᵁ B.U.1))) (conormalWedge B) = (1 : Γ(Z, i ⁻¹ᵁ B.U.1)) := by
  obtain ⟨b, hb⟩ := closedWedgeFrame_exists B
  let M := exteriorPower (conormal i) c
  let U := i ⁻¹ᵁ B.U.1
  let W : Over U := Over.mk (𝟙 U)
  let d := dualFrame b
  let a : HomOn M (unit Z) U := (homSectionIso M (unit Z) U).inv (d.basis W 0)
  have ha : (homToSheaf M (unit Z)).app (op U) a = d.basis W 0 :=
    (homSectionIso M (unit Z) U).inv_hom_id_apply (d.basis W 0)
  refine ⟨d, a, ha, ?_⟩
  let b' := shrinkFrame b (leOfHom W.hom)
  have h := dualSectionsEquiv_apply b' a
  change dualSectionsEquiv b' ((homToSheaf M (unit Z)).app (op U) a) = evaluateDual M U a at h
  rw [ha] at h
  have hd : dualSectionsEquiv b' (d.basis W 0) = (b.basis W).dualBasis 0 := by
    change dualSectionsEquiv b' (((b.basis W).dualBasis.map (dualSectionsEquiv b').symm) 0) = _
    rw [Module.Basis.map_apply]
    exact (dualSectionsEquiv b').apply_symm_apply _
  have hv : evaluateDual M U a = (b.basis W).dualBasis 0 := h.symm.trans hd
  have hW : b.basis W 0 = conormalWedge B := hb
  change evaluateDual M U a (conormalWedge B) = (1 : Γ(Z, U))
  rw [hv, ← hW]
  exact (Module.Basis.dualBasis_apply (b.basis W) 0 (b.basis W 0)).trans (by simp)

theorem closedWedgeDual_exists (B : RegularChart i c) :
    ∃ a : HomOn (exteriorPower (conormal i) c) (unit Z) (i ⁻¹ᵁ B.U.1),
      a.val.apply (Over.mk (𝟙 (i ⁻¹ᵁ B.U.1))) (conormalWedge B) =
        (1 : Γ(Z, i ⁻¹ᵁ B.U.1)) := by
  obtain ⟨_, a, _, he⟩ := closedWedgeDualFrame_exists B
  exact ⟨a, he⟩

end ChartModels

end AffineChartModels


section AffineRefinement

open HomologicalComplex
open Specs.SchemeFoundations.AffineRegularImmersionKoszulModel
open Specs.SchemeFoundations.AffineKoszulAugmentationRestriction
open Specs.SchemeFoundations.SignedHomOpenRestrictionComposition
open SchemeFoundations.SignedHomOpenRestrictionComposition
  (exactRestriction restrictSignedHom restrictSignedHom_naturality
    restrictSignedHom_composition restrictSignedHom_projection)

attribute [local instance] moduleRestrictionAdditive

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
set_option maxRecDepth 1600

private theorem invertCommutativeSquare {J : Type*} [Category J] {A B C D : J}
    (e : A ≅ B) (f : C ≅ D) {a : A ⟶ C} {b : B ⟶ D}
    (sq : e.hom ≫ b = a ≫ f.hom) : e.inv ≫ a = b ≫ f.inv := by
  apply (cancel_mono f.hom).mp
  rw [Category.assoc, ← sq, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem mapInvertedAugmentation {C : Type*} [Category C]
    {D : Type*} [Category D] (F : Cᵒᵖ × C ⥤ D)
    {K K' A A' I I' : C} (e : K ≅ K') (f : A ≅ A')
    (a : K ⟶ A) (b : K' ⟶ A') (t : I ⟶ I')
    (h : e.hom ≫ b = a ≫ f.hom) :
    F.map (X := (op A, I)) (Y := (op K, I)) (a.op, 𝟙 I) ≫
      F.map (X := (op K, I)) (Y := (op K', I')) (e.inv.op, t) =
    F.map (X := (op A, I)) (Y := (op A', I')) (f.inv.op, t) ≫
      F.map (X := (op A', I')) (Y := (op K', I')) (b.op, 𝟙 I') := by
  simp only [← Functor.map_comp]
  congr 1
  change ((a.op ≫ e.inv.op), (𝟙 I ≫ t)) = ((f.inv.op ≫ b.op), t ≫ 𝟙 I')
  rw [Category.id_comp, Category.comp_id, ← op_comp, ← op_comp, invertCommutativeSquare e f h]

private theorem firstSquareOfMaps {C : Type*} [Category C] {D : Type*} [Category D]
    (R : C ⥤ D) {B₀ B₁ B₂ : C} {C₀ C₁ C₂ C₃ C₄ : D}
    (g : B₀ ⟶ B₁) (a : B₁ ⟶ B₂)
    (s : R.obj B₂ ⟶ C₀) (t : C₀ ⟶ C₁)
    (j : R.obj B₁ ⟶ C₂) (u : C₂ ⟶ C₀)
    (v : C₂ ⟶ C₃) (m : C₃ ⟶ C₁)
    (l : R.obj B₀ ⟶ C₄) (k : C₄ ⟶ C₃)
    (hn : R.map a ≫ s = j ≫ u) (hf : u ≫ t = v ≫ m) (hc : R.map g ≫ j ≫ v = l ≫ k) :
    R.map (g ≫ a) ≫ (s ≫ t) = l ≫ k ≫ m := by
  rw [Functor.map_comp, Category.assoc, ← Category.assoc (R.map a), hn,
    Category.assoc j, hf]
  simpa only [Category.assoc] using congrArg (fun f => f ≫ m) hc


private theorem totalMap_comp' {X : Scheme.{u}} {H : InternalMaps.{u}} (S : SignedModel H)
    {A B C P Q R : Complex X} (a : B ⟶ A) (b : C ⟶ B) (f : P ⟶ Q) (g : Q ⟶ R) :
    totalMap S a f ≫ totalMap S b g = totalMap S (b ≫ a) (f ≫ g) := by
  simp only [totalMap, ← Functor.map_comp]
  congr 1

private def refinementRestrictionIso {X : Scheme.{u}} {U V : X.affineOpens} (h : V ≤ U) :
    restrictComplex U ⋙ restrictionComplex h ≅ restrictComplex V :=
  NatIso.mapHomologicalComplex (composedRestriction h) (.up ℤ)

private theorem restrictFunctorCongr_refl' {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] :
    Scheme.Modules.restrictFunctorCongr (rfl : f = f) = Iso.refl _ := by
  apply Iso.ext
  ext M U x
  simp
  rfl

private theorem composedSignedRestriction {H : InternalMaps.{u}} {S : SignedModel H} (P : Comparison S)
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion k] (hk : f ≫ g = k)
    (A B : Complex Z) :
    let e := NatIso.mapHomologicalComplex
      ((Scheme.Modules.restrictFunctorComp f g).symm ≪≫ Scheme.Modules.restrictFunctorCongr hk) (.up ℤ)
    (complexRestriction f).map
        (P.iso g A B).hom ≫
      (P.iso f
        ((complexRestriction g).obj A) ((complexRestriction g).obj B)).hom ≫
      totalMap S (e.inv.app A) (e.hom.app B) =
        e.hom.app (totalObj S A B) ≫
          (P.iso k A B).hom := by
  subst k
  let c := compositionIso f g
  change _ ≫ _ ≫ totalMap S
      ((NatIso.mapHomologicalComplex
        ((Scheme.Modules.restrictFunctorComp f g).symm ≪≫
          Scheme.Modules.restrictFunctorCongr (rfl : f ≫ g = f ≫ g)) (.up ℤ)).inv.app A)
      ((NatIso.mapHomologicalComplex
        ((Scheme.Modules.restrictFunctorComp f g).symm ≪≫
          Scheme.Modules.restrictFunctorCongr (rfl : f ≫ g = f ≫ g)) (.up ℤ)).hom.app B) = _
  simp only [restrictFunctorCongr_refl', Iso.trans_refl]
  change _ ≫ _ ≫ totalMap S (c.hom.app A) (c.inv.app B) = c.inv.app _ ≫ _
  rw [← cancel_epi (c.hom.app (totalObj S A B))]
  simp only [Iso.hom_inv_id_app_assoc]
  rw [← Category.assoc ((complexRestriction f).map _), ← Category.assoc (c.hom.app _),
    ← P.composition, Category.assoc, totalMap_comp']
  simp [totalMap, ← NatTrans.comp_app]
  change _ ≫ (S.total X).map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]



private theorem restrictPrecomposition {X Y : Scheme.{u}} {H : InternalMaps.{u}}
    {S : SignedModel H} (P : Comparison S) (f : X ⟶ Y) [IsOpenImmersion f]
    {K A I : Complex Y} (a : K ⟶ A) :
    (complexRestriction f).map (totalMap S a (𝟙 I)) ≫ (P.iso f K I).hom =
      (P.iso f A I).hom ≫ totalMap S ((complexRestriction f).map a) (𝟙 _) := by
  let R := complexRestriction f
  have hn := P.naturality f a (𝟙 I)
  rw [R.map_id] at hn
  exact hn

private def composedComplexRestriction {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion k] (hk : f ≫ g = k) :
    complexRestriction g ⋙ complexRestriction f ≅ complexRestriction k :=
  NatIso.mapHomologicalComplex
    ((Scheme.Modules.restrictFunctorComp f g).symm ≪≫ Scheme.Modules.restrictFunctorCongr hk) (.up ℤ)

private theorem transportPrecomposition {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z}
    [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion k] (hk : f ≫ g = k)
    {H : InternalMaps.{u}} {S : SignedModel H}
    {A I : Complex Z} {K : Complex Y} {K' : Complex X}
    (a : K ⟶ (complexRestriction g).obj A) (b : K' ⟶ (complexRestriction k).obj A)
    (e : (complexRestriction f).obj K ≅ K')
    (ha : e.hom ≫ b = (complexRestriction f).map a ≫ (composedComplexRestriction f g k hk).hom.app A) :
    totalMap S ((complexRestriction f).map a) (𝟙 ((complexRestriction f).obj ((complexRestriction g).obj I))) ≫
      totalMap S e.inv ((composedComplexRestriction f g k hk).hom.app I) =
    totalMap S ((composedComplexRestriction f g k hk).inv.app A) ((composedComplexRestriction f g k hk).hom.app I) ≫
      totalMap S b (𝟙 ((complexRestriction k).obj I)) :=
   mapInvertedAugmentation (S.total X) e ((composedComplexRestriction f g k hk).app A)
    ((complexRestriction f).map a) b ((composedComplexRestriction f g k hk).hom.app I) ha

private theorem restrictedFirstArrowSquare {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z}
    [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion k] (hk : f ≫ g = k)
    {H : InternalMaps.{u}} {S : SignedModel H} (P : Comparison S)
    {A I : Complex Z} {K : Complex Y} {K' : Complex X}
    (a : K ⟶ (complexRestriction g).obj A) (b : K' ⟶ (complexRestriction k).obj A)
    (e : (complexRestriction f).obj K ≅ K')
    (ha : e.hom ≫ b = (complexRestriction f).map a ≫ (composedComplexRestriction f g k hk).hom.app A) :
    (complexRestriction f).map
      ((P.iso g A I).hom ≫ totalMap S a (𝟙 ((complexRestriction g).obj I))) ≫
        ((P.iso f K ((complexRestriction g).obj I)).hom ≫
          totalMap S e.inv ((composedComplexRestriction f g k hk).hom.app I)) =
    (composedComplexRestriction f g k hk).hom.app (totalObj S A I) ≫
      (P.iso k A I).hom ≫ totalMap S b (𝟙 ((complexRestriction k).obj I)) := by
  let R := complexRestriction f
  let C := composedComplexRestriction f g k hk
  let U_I := (complexRestriction g).obj I
  let V_I := (complexRestriction k).obj I
  let U_A := (complexRestriction g).obj A
  let gu := (P.iso g A I).hom
  let l := C.hom.app (totalObj S A I)
  let kv := (P.iso k A I).hom
  let j := (P.iso f U_A U_I).hom
  let s := (P.iso f K U_I).hom
  let t := totalMap S e.inv (C.hom.app I)
  let u := totalMap S (R.map a) (𝟙 (R.obj U_I))
  let v := totalMap S (C.inv.app A) (C.hom.app I)
  let m := totalMap S b (𝟙 V_I)
  let z := totalMap S a (𝟙 U_I)
  exact firstSquareOfMaps R gu z s t j u v m l kv
    (restrictPrecomposition P f a)
    (transportPrecomposition hk a b e ha)
    (composedSignedRestriction P f g k hk A I)

private theorem homologyComparisonπ {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
    (K : ShortComplex A) (F : A ⥤ B) [F.Additive] [F.PreservesHomology] :
    (K.map F).homologyπ ≫ (K.mapHomologyIso F).hom =
      (K.mapCyclesIso F).hom ≫ F.map K.homologyπ := by
  let L := K.homologyData.left
  rw [L.mapCyclesIso_eq F, L.mapHomologyIso_eq F]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Functor.mapIso_hom]
  rw [ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom_assoc]
  change (L.map F).cyclesIso.hom ≫ F.map L.π ≫ F.map L.homologyIso.inv =
    (L.map F).cyclesIso.hom ≫ F.map L.cyclesIso.inv ≫ F.map K.homologyπ
  rw [← F.map_comp, ← F.map_comp, ShortComplex.LeftHomologyData.π_comp_homologyIso_inv]

private theorem homologyComparisonComp {A B C : Type*}
    [Category A] [Category B] [Category C] [Abelian A] [Abelian B] [Abelian C]
    (K : ShortComplex A) (F : A ⥤ B) (J : B ⥤ C) [F.Additive] [J.Additive]
    [F.PreservesHomology] [J.PreservesHomology] [(F ⋙ J).PreservesHomology] :
    (K.mapHomologyIso (F ⋙ J)).hom =
      ((K.map F).mapHomologyIso J).hom ≫ J.map (K.mapHomologyIso F).hom := by
  have hc : (K.mapCyclesIso (F ⋙ J)).hom =
      ((K.map F).mapCyclesIso J).hom ≫ J.map (K.mapCyclesIso F).hom := by
    apply (cancel_mono (J.map (F.map K.iCycles))).mp
    have hh := K.mapCyclesIso_hom_iCycles (F ⋙ J)
    change (K.mapCyclesIso (F ⋙ J)).hom ≫ J.map (F.map K.iCycles) = _ at hh
    rw [hh, Category.assoc, ← J.map_comp, ShortComplex.mapCyclesIso_hom_iCycles,
      ShortComplex.mapCyclesIso_hom_iCycles]
    rfl
  apply (cancel_epi ((K.map F).map J).homologyπ).mp
  change (K.map (F ⋙ J)).homologyπ ≫ (K.mapHomologyIso (F ⋙ J)).hom =
    ((K.map F).map J).homologyπ ≫
      ((K.map F).mapHomologyIso J).hom ≫ J.map (K.mapHomologyIso F).hom
  rw [homologyComparisonπ, hc, reassoc_of% homologyComparisonπ (K.map F) J,
    Category.assoc, ← J.map_comp, homologyComparisonπ, J.map_comp]
  rfl


private theorem compositionPreservesHomology {A B C : Type*}
    [Category A] [Category B] [Category C] [Abelian A] [Abelian B] [Abelian C]
    (F : A ⥤ B) (J : B ⥤ C) [F.Additive] [J.Additive]
    [F.PreservesHomology] [J.PreservesHomology] : (F ⋙ J).PreservesHomology := by
  obtain ⟨h₁, h₂⟩ := (F.exact_tfae.out 3 4).mp (inferInstance : F.PreservesHomology)
  obtain ⟨h₃, h₄⟩ := (J.exact_tfae.out 3 4).mp (inferInstance : J.PreservesHomology)
  letI := h₁
  letI := h₂
  letI := h₃
  letI := h₄
  exact Functor.preservesHomologyOfExact (F := F ⋙ J)

private theorem composedHomologyComparison {A B C : Type*}
    [Category A] [Category B] [Category C] [Abelian A] [Abelian B] [Abelian C]
    (K : CochainComplex A ℤ) (r : ℤ) (F : A ⥤ B) (J : B ⥤ C) (G : A ⥤ C)
    [F.Additive] [J.Additive] [G.Additive]
    [F.PreservesHomology] [J.PreservesHomology] [G.PreservesHomology]
    (e : F ⋙ J ≅ G) :
    let E := NatIso.mapHomologicalComplex e (.up ℤ)
    let K' := K.sc r
    homologyMap (E.hom.app K) r ≫ (K'.mapHomologyIso G).hom =
    ((K'.map F).mapHomologyIso J).hom ≫ J.map (K'.mapHomologyIso F).hom ≫
      e.hom.app K'.homology := by
  let E := NatIso.mapHomologicalComplex e (.up ℤ)
  let K' := K.sc r
  letI := compositionPreservesHomology F J
  have hn := K'.homologyMap_mapNatTrans e.hom
  change homologyMap (E.hom.app K) r =
    (K'.mapHomologyIso (F ⋙ J)).hom ≫ e.hom.app K'.homology ≫ (K'.mapHomologyIso G).inv at hn
  change homologyMap (E.hom.app K) r ≫ (K'.mapHomologyIso G).hom =
    ((K'.map F).mapHomologyIso J).hom ≫ J.map (K'.mapHomologyIso F).hom ≫ e.hom.app K'.homology
  rw [hn, homologyComparisonComp K' F J]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The composite of signed restriction and precomposition by the augmentation. -/
private def signedRoofFirstArrow {X Y : Scheme.{u}} {H : InternalMaps.{u}} {S : SignedModel H}
    (P : Comparison S) (f : X ⟶ Y) [IsOpenImmersion f] {A I : Complex Y} {B : Complex X}
    (a : B ⟶ (complexRestriction f).obj A) :
    (complexRestriction f).obj (totalObj S A I) ⟶ totalObj S B ((complexRestriction f).obj I) :=
  (P.iso f A I).hom ≫ totalMap S a (𝟙 _)

/-- The restriction of the injective-coefficient target of the roof. -/
private def signedRoofTargetIso {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z}
    [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion k]
    (hk : f ≫ g = k) {H : InternalMaps.{u}} {S : SignedModel H} (P : Comparison S)
    {I : Complex Z} {B : Complex Y} {B' : Complex X}
    (v : (complexRestriction f).obj B ≅ B') :
    (complexRestriction f).obj (totalObj S B ((complexRestriction g).obj I)) ≅
      totalObj S B' ((complexRestriction k).obj I) :=
  P.iso f B ((complexRestriction g).obj I) ≪≫
    (S.total X).mapIso ((Iso.op v).symm.prod ((composedComplexRestriction f g k hk).app I))

private def refinementCoefficientIso {X : Scheme.{u}} {U V : X.affineOpens}
    (h : V ≤ U) (N : X.Modules) :
    (restrictionComplex h).obj (singleZero ((restrict U).obj N)) ≅
      singleZero ((restrict V).obj N) :=
  (singleMapHomologicalComplex (restriction h) (.up ℤ) 0).app ((restrict U).obj N) ≪≫
    (HomologicalComplex.single _ (.up ℤ) 0).mapIso ((composedRestriction h).app N)

private theorem refinementCoefficientIso_zero {X : Scheme.{u}} {U V : X.affineOpens}
    (h : V ≤ U) (N : X.Modules) :
    (refinementCoefficientIso h N).hom.f 0 ≫
      (singleObjXSelf (.up ℤ) 0 ((restrict V).obj N)).hom =
    (restriction h).map (singleObjXSelf (.up ℤ) 0 ((restrict U).obj N)).hom ≫
      (composedRestriction h).hom.app N := by
  change ((singleMapHomologicalComplex (restriction h) (.up ℤ) 0).hom.app _).f 0 ≫
    ((HomologicalComplex.single _ (.up ℤ) 0).map ((composedRestriction h).hom.app N)).f 0 ≫
      (singleObjXSelf (.up ℤ) 0 ((restrict V).obj N)).hom = _
  simp only [singleMapHomologicalComplex_hom_app_self, single_map_f_self, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  let e := singleObjXSelf (.up ℤ) 0 ((restriction h).obj ((restrict U).obj N))
  change _ ≫ e.inv ≫ e.hom ≫ _ = _
  rw [e.inv_hom_id_assoc]

private theorem refinementCoefficients {X Z : Scheme.{u}} {i : Z ⟶ X} {U V : X.affineOpens}
    (h : V ≤ U) {H : InternalMaps.{u}} {S : SignedModel H}
    {B : Presentation i U} {D : Presentation i V}
    {a : Augmentation B} {d : Augmentation D}
    {N : X.Modules} {I : InjectiveComplex X} {ρ : singleZero N ⟶ I.obj}
    (b : ResolutionComparison B a S ρ) (c : ResolutionComparison D d S ρ) :
    (restrictionComplex h).map b.coefficients ≫ (refinementRestrictionIso h).hom.app I.obj =
      (refinementCoefficientIso h N).hom ≫ c.coefficients := by
  apply HomologicalComplex.hom_ext
  intro r
  by_cases hr : r = 0
  · subst r
    change (restriction h).map (b.coefficients.f 0) ≫
      (composedRestriction h).hom.app (I.obj.X 0) =
      (refinementCoefficientIso h N).hom.f 0 ≫ c.coefficients.f 0
    rw [b.coefficients_zero, c.coefficients_zero, Functor.map_comp, Category.assoc,
      ← Category.assoc ((refinementCoefficientIso h N).hom.f 0),
      refinementCoefficientIso_zero, Category.assoc]
    rw [← (composedRestriction h).hom.naturality]
    rfl
  · exact ((restriction h).map_isZero
      (isZero_single_obj_X (.up ℤ) 0 ((restrict U).obj N) r hr)).eq_of_src _ _



variable {X Z : Scheme.{u}} {i : Z ⟶ X} {U V : X.affineOpens} (h : V ≤ U)
    {H : InternalMaps.{u}} {S : SignedModel H}
    {B : Presentation i U} {D : Presentation i V}
    {N : X.Modules} {I : InjectiveComplex X}
    (E : (restrictionComplex h).obj (koszul B) ≅ koszul D)

private def refinementSigned :
    (restrictionComplex h).obj (signedDual S B N) ≅ signedDual S D N :=
  SchemeFoundations.SignedHomOpenRestrictionComposition.restrictSignedHom
    S (inclusion h) (koszul B) (singleZero ((restrict U).obj N)) ≪≫
      (S.total _).mapIso ((Iso.op E).symm.prod (refinementCoefficientIso h N))

private def refinementInjective :
    (restrictionComplex h).obj (totalObj S (koszul B) ((restrictComplex U).obj I.obj)) ≅
    totalObj S (koszul D) ((restrictComplex V).obj I.obj) :=
  SchemeFoundations.SignedHomOpenRestrictionComposition.restrictSignedHom
    S (inclusion h) (koszul B) ((restrictComplex U).obj I.obj) ≪≫
      (S.total _).mapIso ((Iso.op E).symm.prod ((refinementRestrictionIso h).app I.obj))

private theorem refinementSecondSquare {a : Augmentation B} {d : Augmentation D}
    {ρ : singleZero N ⟶ I.obj}
    (b : ResolutionComparison B a S ρ) (c : ResolutionComparison D d S ρ) :
    (restrictionComplex h).map (totalMap S (𝟙 (koszul B)) b.coefficients) ≫
      (refinementInjective h E).hom =
    (refinementSigned h E).hom ≫ totalMap S (𝟙 (koszul D)) c.coefficients := by
  open SchemeFoundations.SignedHomOpenRestrictionComposition in
  change _ ≫ (restrictSignedHom S (inclusion h) _ _).hom ≫
      totalMap S E.inv ((refinementRestrictionIso h).hom.app I.obj) =
    ((restrictSignedHom S (inclusion h) _ _).hom ≫
      totalMap S E.inv (refinementCoefficientIso h N).hom) ≫ _
  rw [← Category.assoc, restrictSignedHom_naturality, Category.assoc, Category.assoc,
    totalMap_comp', totalMap_comp', CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp,
    refinementCoefficients h b c]


private def canonicalSignedRestriction {H : InternalMaps.{u}} (S : SignedModel H) : Comparison S where
  iso := restrictSignedHom S
  sectionFormula := SchemeFoundations.SignedHomOpenRestrictionComposition.restrictSignedHom_section S
  naturality := restrictSignedHom_naturality S
  composition := restrictSignedHom_composition S

/-- The module restriction comparison induces the specified augmentation target comparison. -/
private theorem restrictedAugmentationTarget_hom_eq {X Z : Scheme.{u}} {i : Z ⟶ X}
    {U V : X.affineOpens} (h : V ≤ U) :
    (restrictedAugmentationTarget (i := i) h).hom =
      (composedComplexRestriction (inclusion h) U.2.fromSpec V.2.fromSpec
        (inclusion_comp h)).hom.app (singleZero (closedUnit i)) := by
  apply HomologicalComplex.hom_ext
  intro r
  rfl

/-- Cohomology of a pair of quasi-isomorphisms into a common target. -/
private structure ComparisonRoof {C : Type*} [Category C] [Abelian C] (K : CochainComplex C ℤ) where
  source : CochainComplex C ℤ
  target : CochainComplex C ℤ
  coefficient : source ⟶ target
  augmentation : K ⟶ target
  coefficient_quasiIso : QuasiIso coefficient
  augmentation_quasiIso : QuasiIso augmentation

private def ComparisonRoof.iso {C : Type*} [Category C] [Abelian C] {K : CochainComplex C ℤ}
    (a : ComparisonRoof K) (r : ℤ) : a.source.homology r ≅ K.homology r :=
  letI := a.coefficient_quasiIso
  letI := a.augmentation_quasiIso
  asIso (homologyMap a.coefficient r) ≪≫ (asIso (homologyMap a.augmentation r)).symm

/-- Homology comparison for a restriction of modules. -/
private def exactCohomologyIso {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D]
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology] (K : CochainComplex C ℤ)
    (r : ℤ) : ((F.mapHomologicalComplex (.up ℤ)).obj K).homology r ≅ F.obj (K.homology r) :=
  (K.sc r).mapHomologyIso F

section
variable {C D E : Type*} [Category C] [Abelian C] [Category D] [Abelian D] [Category E] [Abelian E]
  (F : C ⥤ D) (J : D ⥤ E) (G : C ⥤ E) [F.Additive] [J.Additive] [G.Additive]
  (e : F ⋙ J ≅ G) {K : CochainComplex C ℤ}
  (L : ComparisonRoof ((F.mapHomologicalComplex (.up ℤ)).obj K))
  (R : ComparisonRoof ((G.mapHomologicalComplex (.up ℤ)).obj K))

/-- Cochain maps comparing the two roofs up to simultaneous restriction. -/
private structure RoofTransition where
  domain : (J.mapHomologicalComplex (.up ℤ)).obj L.source ≅ R.source
  codomain : (J.mapHomologicalComplex (.up ℤ)).obj L.target ≅ R.target
  coeff_comm : (J.mapHomologicalComplex (.up ℤ)).map L.coefficient ≫ codomain.hom =
    domain.hom ≫ R.coefficient
  aug_comm : (J.mapHomologicalComplex (.up ℤ)).map L.augmentation ≫ codomain.hom =
    (NatIso.mapHomologicalComplex e (.up ℤ)).hom.app K ≫ R.augmentation

variable [F.PreservesHomology] [J.PreservesHomology] [G.PreservesHomology]

/-- The two comparison morphisms agree after restriction. -/
private def RoofTransition.Compatibility (domain : (J.mapHomologicalComplex (.up ℤ)).obj L.source ≅ R.source)
    (r : ℤ) : Prop :=
  homologyMap domain.hom r ≫ (R.iso r).hom ≫ (exactCohomologyIso G K r).hom =
    (exactCohomologyIso J L.source r).hom ≫
      J.map ((L.iso r).hom ≫ (exactCohomologyIso F K r).hom) ≫ e.hom.app (K.homology r)

-- Prove via homology of the two squares and cancellation after mapping the augmentations.
private theorem RoofTransition.compatibility (Q : RoofTransition F J G e L R) (r : ℤ)
    (ambient : homologyMap ((NatIso.mapHomologicalComplex e (.up ℤ)).hom.app K) r ≫
        (exactCohomologyIso G K r).hom =
      (exactCohomologyIso J ((F.mapHomologicalComplex (.up ℤ)).obj K) r).hom ≫
        J.map (exactCohomologyIso F K r).hom ≫ e.hom.app (K.homology r)) :
    RoofTransition.Compatibility F J G e L R Q.domain r := by
  let V := J.mapHomologicalComplex (.up ℤ)
  let q := Q.codomain.hom
  let u := (NatIso.mapHomologicalComplex e (.up ℤ)).hom.app K
  letI := L.augmentation_quasiIso
  letI := R.augmentation_quasiIso
  letI := L.coefficient_quasiIso
  letI := R.coefficient_quasiIso
  letI := HomologicalComplex.quasiIso_map_of_preservesHomology L.augmentation J
  have h₁ := congrArg (fun f => homologyMap f r) Q.coeff_comm
  have h₂ := congrArg (fun f => homologyMap f r) Q.aug_comm
  simp only [homologyMap_comp] at h₁ h₂
  have hn {P Q' : CochainComplex D ℤ} (a : P ⟶ Q') :
      homologyMap (V.map a) r ≫ (exactCohomologyIso J Q' r).hom =
        (exactCohomologyIso J P r).hom ≫ J.map (homologyMap a r) :=
    ShortComplex.mapHomologyIso_hom_naturality
      ((shortComplexFunctor D (.up ℤ) r).map a) J
  let p := homologyMap (V.map L.augmentation) r
  have hu : homologyMap q r ≫ inv (homologyMap R.augmentation r) =
      inv p ≫ homologyMap u r := by
    apply (cancel_epi p).mp
    rw [IsIso.hom_inv_id_assoc, ← Category.assoc, h₂, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  have hv :
      inv p ≫ (exactCohomologyIso J ((F.mapHomologicalComplex (.up ℤ)).obj K) r).hom =
        (exactCohomologyIso J L.target r).hom ≫ J.map (inv (homologyMap L.augmentation r)) := by
    apply (cancel_epi p).mp
    rw [IsIso.hom_inv_id_assoc, ← Category.assoc, hn L.augmentation,
      Category.assoc, ← Functor.map_comp, IsIso.hom_inv_id, J.map_id, Category.comp_id]
  simp only [RoofTransition.Compatibility, ComparisonRoof.iso, Iso.trans_hom, Iso.symm_hom,
    asIso_hom, asIso_inv, Category.assoc]
  rw [← Category.assoc (homologyMap Q.domain.hom r), ← h₁,
    Category.assoc, ← Category.assoc (homologyMap q r), hu]
  have ha := ambient
  change homologyMap u r ≫ (exactCohomologyIso G K r).hom = _ at ha
  rw [Category.assoc (inv p), ha, ← Category.assoc (inv p), hv]
  simp only [Category.assoc]
  rw [← Category.assoc (homologyMap (V.map L.coefficient) r), hn L.coefficient]
  simp only [Functor.map_comp, Category.assoc]

end

section
variable {X : Scheme.{u}} {U V : X.affineOpens} (h : V ≤ U)

private def affineRoofTransition {K : Complex X}
    (left : ComparisonRoof ((restrictComplex U).obj K))
    (right : ComparisonRoof ((restrictComplex V).obj K)) : Type _ :=
  RoofTransition (restrict U) (restriction h) (restrict V) (composedRestriction h) left right

private def affineRoofTransitionDomain {K : Complex X}
    {left : ComparisonRoof ((restrictComplex U).obj K)}
    {right : ComparisonRoof ((restrictComplex V).obj K)}
    (t : affineRoofTransition h left right) :
    (restrictionComplex h).obj left.source ≅ right.source :=
  t.domain

private def mkAffineRoofTransition {K : Complex X}
    {left : ComparisonRoof ((restrictComplex U).obj K)}
    {right : ComparisonRoof ((restrictComplex V).obj K)} :=
  @RoofTransition.mk X.Modules (chart U).Modules (chart V).Modules
    _ _ _ _ _ _ (restrict U) (restriction h) (restrict V)
    _ _ _ (composedRestriction h) K left right

private def AffineRoofCompatible {K : Complex X}
    {left : ComparisonRoof ((restrictComplex U).obj K)}
    {right : ComparisonRoof ((restrictComplex V).obj K)}
    (exactRestriction : exactRestrictionType.{u})
    (e : (restrictionComplex h).obj left.source ≅ right.source) (r : ℤ) : Prop :=
  letI := exactRestriction U.2.fromSpec
  letI := exactRestriction (inclusion h)
  letI := exactRestriction V.2.fromSpec
  RoofTransition.Compatibility (restrict U) (restriction h) (restrict V) (composedRestriction h)
    left right e r

set_option linter.defProp false in
private def affineRoofCompatibility {K : Complex X}
    {left : ComparisonRoof ((restrictComplex U).obj K)}
    {right : ComparisonRoof ((restrictComplex V).obj K)}
    (exactRestriction : exactRestrictionType.{u}) (t : affineRoofTransition h left right)
    (r : ℤ) :=
  @RoofTransition.compatibility X.Modules (chart U).Modules (chart V).Modules
    _ _ _ _ _ _ (restrict U) (restriction h) (restrict V)
    _ _ _ (composedRestriction h) K left right
    (exactRestriction U.2.fromSpec) (exactRestriction (inclusion h)) (exactRestriction V.2.fromSpec) t r
end

private def signedComparisonRoof {X Y : Scheme.{u}} {H : InternalMaps.{u}} {S : SignedModel H}
    (P : Comparison S) (f : X ⟶ Y) [IsOpenImmersion f] {A I : Complex Y} {B N : Complex X}
    (a : B ⟶ (complexRestriction f).obj A) (c : N ⟶ (complexRestriction f).obj I)
    (h₁ : QuasiIso (totalMap S a (𝟙 ((complexRestriction f).obj I))))
    (h₂ : QuasiIso (totalMap S (𝟙 B) c)) :
    ComparisonRoof ((complexRestriction f).obj (totalObj S A I)) where
  source := totalObj S B N
  target := totalObj S B ((complexRestriction f).obj I)
  coefficient := totalMap S (𝟙 B) c
  augmentation := (P.iso f A I).hom ≫ totalMap S a (𝟙 _)
  coefficient_quasiIso := h₂
  augmentation_quasiIso := by letI := h₁; infer_instance

private def affineComparisonRoof {X Z : Scheme.{u}} {i : Z ⟶ X} {U : X.affineOpens}
    {H : InternalMaps.{u}} {S : SignedModel H} (P : Comparison S)
    {B : Presentation i U} {a : Augmentation B}
    {N : X.Modules} {I : InjectiveComplex X} {ρ : singleZero N ⟶ I.obj}
    (b : ResolutionComparison B a S ρ) :
    ComparisonRoof ((restrictComplex U).obj (totalObj S (singleZero (closedUnit i)) I.obj)) :=
  signedComparisonRoof P U.2.fromSpec a.map b.coefficients b.precompose b.postcompose

private structure SignedAugmentationPair {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion k] (A : Complex Z) where
  left : Complex Y
  right : Complex X
  augmentationLeft : left ⟶ (complexRestriction g).obj A
  augmentationRight : right ⟶ (complexRestriction k).obj A
  transition : (complexRestriction f).obj left ≅ right

section
variable {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z}
    [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion k]
    {A : Complex Z}
    (pair : SignedAugmentationPair f g k A)

private def SignedAugmentationPair.Commutes
    (t : (complexRestriction f).obj ((complexRestriction g).obj A) ⟶ (complexRestriction k).obj A) :
    Prop :=
  pair.transition.hom ≫ pair.augmentationRight = (complexRestriction f).map pair.augmentationLeft ≫ t

private def SignedAugmentationPair.SignedSquare (hk : f ≫ g = k)
    {H : InternalMaps.{u}} {S : SignedModel H} (P : Comparison S) (I : Complex Z) : Prop :=
  (complexRestriction f).map (signedRoofFirstArrow P g (I := I) pair.augmentationLeft) ≫
    (signedRoofTargetIso hk P (I := I) pair.transition).hom =
  (composedComplexRestriction f g k hk).hom.app (totalObj S A I) ≫
    signedRoofFirstArrow P k pair.augmentationRight

private theorem SignedAugmentationPair.signedSquare
    (hk : f ≫ g = k) {H : InternalMaps.{u}} {S : SignedModel H}
    (P : Comparison S) (I : Complex Z)
    {t : (complexRestriction f).obj ((complexRestriction g).obj A) ⟶ (complexRestriction k).obj A}
    (ht : t = (composedComplexRestriction f g k hk).hom.app A)
    (ha : pair.Commutes t) : pair.SignedSquare hk P I :=
  restrictedFirstArrowSquare hk P pair.augmentationLeft pair.augmentationRight pair.transition
    ((show pair.transition.hom ≫ pair.augmentationRight =
      (complexRestriction f).map pair.augmentationLeft ≫ t from ha).trans
      (congrArg ((complexRestriction f).map pair.augmentationLeft ≫ ·) ht))
end

section
variable {X Z : Scheme.{u}} {i : Z ⟶ X} {U V : X.affineOpens} (h : V ≤ U)
  {B : Presentation i U} {D : Presentation i V}
  (a : Augmentation B) (d : Augmentation D)
  (E : (restrictionComplex h).obj (koszul B) ≅ koszul D)

private def affineAugmentationPair :
    SignedAugmentationPair (inclusion h) U.2.fromSpec V.2.fromSpec (singleZero (closedUnit i)) where
  left := koszul B
  right := koszul D
  augmentationLeft := a.map
  augmentationRight := d.map
  transition := E

private theorem affineAugmentationPair_commutes
    (ha : E.hom ≫ d.map =
      (restrictionComplex h).map a.map ≫ (restrictedAugmentationTarget (i := i) h).hom) :
    (affineAugmentationPair h a d E).Commutes (restrictedAugmentationTarget (i := i) h).hom :=
  ha
end

section
variable {X Z : Scheme.{u}} {i : Z ⟶ X} {U V : X.affineOpens} (h : V ≤ U)
  {B : Presentation i U} {D : Presentation i V}
  (a : Augmentation B) (d : Augmentation D)
  (E : (restrictionComplex h).obj (koszul B) ≅ koszul D)

variable {H : InternalMaps.{u}} {S : SignedModel H} (P : Comparison S) (I : Complex X)

private theorem affineAugmentationPair_signedSquare
    (ha : (affineAugmentationPair h a d E).Commutes (restrictedAugmentationTarget (i := i) h).hom) :
    (affineAugmentationPair h a d E).SignedSquare (inclusion_comp h) P I :=
  (affineAugmentationPair h a d E).signedSquare (inclusion_comp h) P I
    (restrictedAugmentationTarget_hom_eq (i := i) h) ha
end

section
variable {X Z : Scheme.{u}} {i : Z ⟶ X} {U V : X.affineOpens} (h : V ≤ U)
  {B : Presentation i U} {D : Presentation i V}
  (a : Augmentation B) (d : Augmentation D)
  (E : (restrictionComplex h).obj (koszul B) ≅ koszul D)

variable {H : InternalMaps.{u}} {S : SignedModel H} (P : Comparison S) (I : Complex X)

private theorem affineAugmentationPair_signedSquare_of_equation
    (ha : E.hom ≫ d.map =
      (restrictionComplex h).map a.map ≫ (restrictedAugmentationTarget (i := i) h).hom) :
    (affineAugmentationPair h a d E).SignedSquare (inclusion_comp h) P I :=
  affineAugmentationPair_signedSquare h a d E P I (affineAugmentationPair_commutes h a d E ha)
end

section
variable {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z}
  [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion k]
  (hk : f ≫ g = k) {H : InternalMaps.{u}} {S : SignedModel H} (P : Comparison S)
  {A I : Complex Z} (pair : SignedAugmentationPair f g k A)
  {N : Complex Y} {N' : Complex X}
  (b : N ⟶ (complexRestriction g).obj I)
  (c : N' ⟶ (complexRestriction k).obj I)
  (hb₀ : QuasiIso (totalMap S pair.augmentationLeft (𝟙 ((complexRestriction g).obj I))))
  (hb₁ : QuasiIso (totalMap S (𝟙 pair.left) b))
  (hc₀ : QuasiIso (totalMap S pair.augmentationRight (𝟙 ((complexRestriction k).obj I))))
  (hc₁ : QuasiIso (totalMap S (𝟙 pair.right) c))
  (e : (complexRestriction f).obj (totalObj S pair.left N) ≅ totalObj S pair.right N')

private def SignedCoefficientSquare : Prop :=
  (complexRestriction f).map (totalMap S (𝟙 pair.left) b) ≫
    (signedRoofTargetIso hk P (I := I) pair.transition).hom =
  e.hom ≫ totalMap S (𝟙 pair.right) c

private def buildSignedRoofTransition
    (coef : SignedCoefficientSquare hk P pair b c e)
    (aug : pair.SignedSquare hk P I) :
    RoofTransition (moduleRestriction g) (moduleRestriction f) (moduleRestriction k)
      ((Scheme.Modules.restrictFunctorComp f g).symm ≪≫ Scheme.Modules.restrictFunctorCongr hk)
      (signedComparisonRoof P g pair.augmentationLeft b hb₀ hb₁)
      (signedComparisonRoof P k pair.augmentationRight c hc₀ hc₁) where
  domain := e
  codomain := signedRoofTargetIso hk P pair.transition
  coeff_comm := coef
  aug_comm := aug
end

private def buildSignedTransitionAt {X : Scheme.{u}} {U V : X.affineOpens} (h : V ≤ U)
    {H : InternalMaps.{u}} {S : SignedModel H} (P : Comparison S)
    {A I : Complex X} (pair : SignedAugmentationPair (inclusion h) U.2.fromSpec V.2.fromSpec A) :=
  @buildSignedRoofTransition (chart V) (chart U) X (inclusion h) U.2.fromSpec V.2.fromSpec
    _ _ _ (inclusion_comp h) H S P A I pair

section
variable {X Z : Scheme.{u}} {i : Z ⟶ X} {U V : X.affineOpens} (h : V ≤ U)
    {H : InternalMaps.{u}} {S : SignedModel H}
    {B : Presentation i U} {D : Presentation i V} {a : Augmentation B} {d : Augmentation D}
    {N : X.Modules} {I : InjectiveComplex X} {ρ : singleZero N ⟶ I.obj}
    (b : ResolutionComparison B a S ρ) (c : ResolutionComparison D d S ρ)
    (E : (restrictionComplex h).obj (koszul B) ≅ koszul D)

private def buildSignedTransitionForActualPair :=
  buildSignedTransitionAt h (canonicalSignedRestriction S) (I := I.obj) (affineAugmentationPair h a d E)
    (N := singleZero ((restrict U).obj N)) (N' := singleZero ((restrict V).obj N))

private def buildSignedTransitionWithB :=
  buildSignedTransitionForActualPair (S := S) (a := a) (d := d) (N := N) h E b.coefficients

private def buildSignedTransitionWithC :=
  buildSignedTransitionWithB (d := d) h b E c.coefficients

private def buildSignedTransitionWithLeftQuasi :=
  buildSignedTransitionWithC h b c E b.precompose b.postcompose

private def buildSignedTransitionWithRightQuasi :=
  buildSignedTransitionWithLeftQuasi h b c E c.precompose c.postcompose

private def buildSignedTransitionWithIso :=
  buildSignedTransitionWithRightQuasi h b c E (refinementSigned h (S := S) (N := N) E)

private def buildSignedTransitionWithCoefficient :=
  buildSignedTransitionWithIso h b c E (refinementSecondSquare h E b c)

private def buildSignedTransitionWithAugmentation
    (ha : E.hom ≫ d.map =
      (restrictionComplex h).map a.map ≫ (restrictedAugmentationTarget (i := i) h).hom) :=
  buildSignedTransitionWithCoefficient h b c E
    (affineAugmentationPair_signedSquare_of_equation h a d E (canonicalSignedRestriction S) I.obj ha)

private def actualLeftRoof := affineComparisonRoof (canonicalSignedRestriction S) b
private def actualRightRoof := affineComparisonRoof (canonicalSignedRestriction S) c

set_option linter.defProp false in
private def actualCohomologyCompatibilityPart :=
  affineRoofCompatibility h (left := actualLeftRoof b) (right := actualRightRoof c) exactRestriction

set_option linter.defProp false in
private def actualAmbientCohomology (r : ℤ) :=
  letI := exactRestriction U.2.fromSpec
  letI := exactRestriction (inclusion h)
  letI := exactRestriction V.2.fromSpec
  composedHomologyComparison (totalObj S (singleZero (closedUnit i)) I.obj) r
    (restrict U) (restriction h) (restrict V) (composedRestriction h)

set_option linter.defProp false in
private def actualCohomologyWithTransition
    (w : affineRoofTransition h (actualLeftRoof b) (actualRightRoof c)) (r : ℤ) :=
  actualCohomologyCompatibilityPart h b c w r

private theorem actualCohomologyFromTransition
    (w : affineRoofTransition h (actualLeftRoof b) (actualRightRoof c)) (r : ℤ) :
    AffineRoofCompatible h (left := actualLeftRoof b) (right := actualRightRoof c)
      exactRestriction (affineRoofTransitionDomain h w) r :=
  actualCohomologyWithTransition h b c w r (actualAmbientCohomology h (S := S) (i := i) (I := I) r)

/-- The transition specialized to the two chosen affine roofs. -/
private def affineTransitionOnCanonicalRoofs
    (ha : E.hom ≫ d.map =
      (restrictionComplex h).map a.map ≫ (restrictedAugmentationTarget (i := i) h).hom) :
    affineRoofTransition h (actualLeftRoof b) (actualRightRoof c) :=
  buildSignedTransitionWithAugmentation h b c E ha

set_option linter.defProp false in
private def concreteAffineRoofCompatibility
    (ha : E.hom ≫ d.map =
      (restrictionComplex h).map a.map ≫ (restrictedAugmentationTarget (i := i) h).hom)
    (r : ℤ) :=
  actualCohomologyFromTransition h b c (affineTransitionOnCanonicalRoofs h b c E ha) r

/-- The domain of the affine roof transition is the signed restriction iso. -/
private theorem affineTransitionDomain_eq
    (ha : E.hom ≫ d.map =
      (restrictionComplex h).map a.map ≫ (restrictedAugmentationTarget (i := i) h).hom) :
    affineRoofTransitionDomain h (affineTransitionOnCanonicalRoofs h b c E ha) =
      refinementSigned h (S := S) (N := N) E := rfl

/-- Restriction of the normalized signed Hom comparison for the actual augmented charts. -/
private theorem signedTransitionRoofComparison_canonical
    (ha : E.hom ≫ d.map =
      (restrictionComplex h).map a.map ≫ (restrictedAugmentationTarget (i := i) h).hom)
    (r : ℤ) :
    AffineRoofCompatible h (left := affineComparisonRoof (canonicalSignedRestriction S) b)
      (right := affineComparisonRoof (canonicalSignedRestriction S) c)
      exactRestriction (refinementSigned h (S := S) (N := N) E) r := by
  let square (e : (restrictionComplex h).obj (signedDual S B N) ≅ signedDual S D N) :=
    AffineRoofCompatible h (left := actualLeftRoof b) (right := actualRightRoof c) exactRestriction e r
  exact Eq.mp (congrArg square (affineTransitionDomain_eq h b c E ha))
    (concreteAffineRoofCompatibility h b c E ha r)
end

/-- The cohomology square for restricting the two augmented affine roofs. -/
private def ChartRefinementRoofSquare {X Z : Scheme.{u}} {i : Z ⟶ X} {U V : X.affineOpens}
    (h : V ≤ U) {H : InternalMaps.{u}} {S : SignedModel H}
    {B : Presentation i U} {D : Presentation i V} {a : Augmentation B} {d : Augmentation D}
    {N : X.Modules} {I : InjectiveComplex X} {ρ : singleZero N ⟶ I.obj}
    (b : ResolutionComparison B a S ρ) (c : ResolutionComparison D d S ρ)
    (E : (restrictionComplex h).obj (koszul B) ≅ koszul D)
    (r : ℤ) : Prop :=
  AffineRoofCompatible h (left := affineComparisonRoof (canonicalSignedRestriction S) b)
    (right := affineComparisonRoof (canonicalSignedRestriction S) c)
    exactRestriction (refinementSigned h (S := S) (N := N) E) r

private theorem refinementRoof {X Z : Scheme.{u}} {i : Z ⟶ X} {U V : X.affineOpens}
    (h : V ≤ U) {H : InternalMaps.{u}} {S : SignedModel H}
    {B : Presentation i U} {D : Presentation i V} {a : Augmentation B} {d : Augmentation D}
    {N : X.Modules} {I : InjectiveComplex X} {ρ : singleZero N ⟶ I.obj}
    (b : ResolutionComparison B a S ρ) (c : ResolutionComparison D d S ρ)
    (E : (restrictionComplex h).obj (koszul B) ≅ koszul D)
    (ha : E.hom ≫ d.map =
      (restrictionComplex h).map a.map ≫ (restrictedAugmentationTarget (i := i) h).hom) (r : ℤ) :
    ChartRefinementRoofSquare h b c E r :=
  signedTransitionRoofComparison_canonical h b c E ha r

open CochainComplex.HomComplex (Triplet)
open SchemeFoundations.LineBundleSpecs (internalHom HomOn homToSheaf)
open _root_.AdvCommAlg.Koszul
open private homComposition homIso singleTargetFactor
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineRegularImmersionKoszulModel
open private homRestriction homRestriction_section homRestriction_naturality
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SignedHomOpenRestrictionComposition
open private restrictHomOn from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

private def refinementTopSource {X Z : Scheme.{u}} {i : Z ⟶ X} {U V : X.affineOpens}
    (h : V ≤ U) {B : Presentation i U} {D : Presentation i V}
    (E : (restrictionComplex h).obj (koszul B) ≅ koszul D) (q : ℕ) :
    (restriction h).obj (tilde ((listComplex B.generators).X q)) ≅
      tilde ((listComplex D.generators).X q) :=
  (restriction h).mapIso (degree B q).symm ≪≫
    (HomologicalComplex.eval _ (.up ℤ) (-(q : ℤ))).mapIso E ≪≫ degree D q

private def refinementTopProjection {X Z : Scheme.{u}} {i : Z ⟶ X} {U : X.affineOpens}
    {H : InternalMaps.{u}} (S : SignedModel H) (B : Presentation i U)
    (N : X.Modules) (q : ℕ) :
    (signedDual S B N).X (q : ℤ) ≅
      internalHom (tilde ((listComplex B.generators).X q)) ((restrict U).obj N) :=
  singleTargetFactor S (koszul B) ((restrict U).obj N) (q : ℤ) (-(q : ℤ)) (neg_add_cancel _) ≪≫
    homIso H (degree B q).symm (singleObjXSelf (.up ℤ) 0 ((restrict U).obj N))

private theorem refinementTopProjection_hom {X Z : Scheme.{u}} {i : Z ⟶ X} {U : X.affineOpens}
    {H : InternalMaps.{u}} (S : SignedModel H) (B : Presentation i U)
    (N : X.Modules) (q : ℕ) :
    (refinementTopProjection S B N q).hom =
      projection S (koszul B) (singleZero ((restrict U).obj N)) (q : ℤ)
        ⟨-(q : ℤ), 0, neg_add_cancel _⟩ ≫
      H.map (degree B q).inv (singleObjXSelf (.up ℤ) 0 ((restrict U).obj N)).hom := rfl

private theorem refinementSignedProjection {X Z : Scheme.{u}} {i : Z ⟶ X} {U V : X.affineOpens}
    (h : V ≤ U) {H : InternalMaps.{u}} (S : SignedModel H)
    {B : Presentation i U} {D : Presentation i V} (N : X.Modules)
    (E : (restrictionComplex h).obj (koszul B) ≅ koszul D) (q : ℕ) :
    (refinementSigned h (S := S) (N := N) E).hom.f (q : ℤ) ≫
      (refinementTopProjection S D N q).hom =
    (restriction h).map (refinementTopProjection S B N q).hom ≫
      (homRestriction (inclusion h) (tilde ((listComplex B.generators).X q))
        ((restrict U).obj N)).hom ≫
      H.map (refinementTopSource h E q).inv ((composedRestriction h).hom.app N) := by
  let J := restriction h
  let b := singleZero ((restrict U).obj N)
  let d := singleZero ((restrict V).obj N)
  let e := refinementCoefficientIso h N
  let k := restrictSignedHom S (inclusion h) (koszul B) b
  let t : Triplet (q : ℤ) := ⟨-(q : ℤ), 0, neg_add_cancel _⟩
  let p := projection S (koszul B) b (q : ℤ) t
  have hp : (refinementSigned h (S := S) (N := N) E).hom.f (q : ℤ) ≫
      projection S (koszul D) d (q : ℤ) t =
    J.map p ≫ (homRestriction (inclusion h) ((koszul B).X t.p) (b.X 0)).hom ≫
      H.map (E.inv.f t.p) (e.hom.f 0) := by
    change (k.hom.f (q : ℤ) ≫ (totalMap S E.inv e.hom).f (q : ℤ)) ≫ _ = _
    rw [Category.assoc, S.map_degree]
    have hk := restrictSignedHom_projection S (inclusion h) (koszul B) b (q : ℤ) t
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun v => v ≫ H.map (E.inv.f t.p) (e.hom.f 0)) hk).trans
        (Category.assoc _ _ _))
  rw [refinementTopProjection_hom, refinementTopProjection_hom, ← Category.assoc, hp]
  let a := (degree B q).inv
  let b₀ := (singleObjXSelf (.up ℤ) 0 ((restrict U).obj N)).hom
  let w := (refinementTopSource h E q).inv
  let eN := (composedRestriction h).hom.app N
  let v := (homRestriction (inclusion h) ((koszul B).X t.p) (b.X 0)).hom
  have hw : w ≫ J.map a = (degree D q).inv ≫ E.inv.f t.p := by
    change ((degree D q).inv ≫ E.inv.f t.p ≫ J.map (degree B q).hom) ≫ J.map a = _
    simp only [a, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
    exact congrArg (fun u => (degree D q).inv ≫ u) (Category.comp_id (E.inv.f t.p))
  have h₁ : (H.map (E.inv.f t.p) (e.hom.f 0) ≫
      H.map (degree D q).inv (singleObjXSelf (.up ℤ) 0 ((restrict V).obj N)).hom) =
      H.map ((degree D q).inv ≫ E.inv.f t.p) (J.map b₀ ≫ eN) := by
    rw [homComposition H, refinementCoefficientIso_zero]
  have h₂ : J.map (p ≫ H.map a b₀) ≫
        (homRestriction (inclusion h) (tilde ((listComplex B.generators).X q)) ((restrict U).obj N)).hom =
      J.map p ≫ v ≫ H.map (J.map a) (J.map b₀) := by
    rw [Functor.map_comp, Category.assoc]
    exact congrArg (fun u => J.map p ≫ u)
      (homRestriction_naturality H (inclusion h) a b₀)
  change (J.map p ≫ v ≫ H.map (E.inv.f t.p) (e.hom.f 0)) ≫ _ =
    J.map (p ≫ H.map a b₀) ≫ _ ≫ H.map w eN
  rw [Category.assoc, Category.assoc, h₁, ← Category.assoc (J.map (p ≫ H.map a b₀)), h₂]
  rw [Category.assoc, Category.assoc, homComposition H, hw]

open Specs.SchemeFoundations.ConormalAffineSections (chartSections)
open private restrictGlobal_natural composedRestriction_section
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineKoszulAugmentationRestriction

private theorem restrictionSection_fromSpec {X : Scheme.{u}} {U V : X.affineOpens}
    (h : V ≤ U) (M : X.Modules) (s : Γ((restrict U).obj M, ⊤)) :
    (chartSections V M).hom (((composedRestriction h).hom.app M).app ⊤
      (restrictGlobal h _ s)) = M.presheaf.map (homOfLE h).op ((chartSections U M).hom s) := by
  have e : (chartSections U M).inv ((chartSections U M).hom s) = s :=
    (chartSections U M).addCommGroupIsoToAddEquiv.symm_apply_apply s
  simpa only [e] using composedRestriction_section h M ((chartSections U M).hom s)

private theorem refinedOrderedWedge_apply {X Z : Scheme.{u}} {i : Z ⟶ X}
    {U V : X.affineOpens} (h : V ≤ U) {B : Presentation i U} {D : Presentation i V}
    (hy : D.generators = B.generators.map (sectionRestriction h).hom)
    (E : (restrictionComplex h).obj (koszul B) ≅ koszul D)
    (he : ∀ r : A U,
      (E.hom.f (-(B.generators.length : ℤ)) ≫ (degree D B.generators.length).hom).app ⊤
        (restrictGlobal h _ ((degree B B.generators.length).inv.app ⊤
          (tilde.toOpen ((listComplex B.generators).X B.generators.length) ⊤
            (r • orderedWedge B.generators)))) =
          tilde.toOpen ((listComplex D.generators).X B.generators.length) ⊤
            (sectionRestriction h r • refinedOrderedWedge h hy)) :
    (refinementTopSource h E B.generators.length).hom.app ⊤
      (restrictGlobal h _ (tilde.toOpen _ ⊤ (orderedWedge B.generators))) =
        tilde.toOpen _ ⊤ (refinedOrderedWedge h hy) := by
  let a := (degree B B.generators.length).inv
  let u := E.hom.f (-(B.generators.length : ℤ)) ≫ (degree D B.generators.length).hom
  let x := tilde.toOpen ((listComplex B.generators).X B.generators.length) ⊤ (orderedWedge B.generators)
  change u.app ⊤ (((restriction h).map a).app ⊤ (restrictGlobal h _ x)) = _
  rw [restrictGlobal_natural]
  simpa only [map_one, one_smul, a, u, x] using he 1

private theorem refinedTopSection_evaluation {X Z : Scheme.{u}} {i : Z ⟶ X}
    {U V : X.affineOpens} (h : V ≤ U) {H : InternalMaps.{u}} (S : SignedModel H)
    {B : Presentation i U} {D : Presentation i V} (N : X.Modules)
    (E : (restrictionComplex h).obj (koszul B) ≅ koszul D) (q : ℕ)
    (x : Γ((signedDual S B N).X (q : ℤ), ⊤))
    (v : HomOn (tilde ((listComplex B.generators).X q)) ((restrict U).obj N) ⊤)
    (hv : (refinementTopProjection S B N q).hom.app ⊤ x = (homToSheaf _ _).app (op ⊤) v)
    (u : Γ(tilde ((listComplex B.generators).X q), ⊤)) :
    ∃ w : HomOn (tilde ((listComplex D.generators).X q)) ((restrict V).obj N) ⊤,
      ((refinementSigned h (S := S) (N := N) E).hom.f (q : ℤ) ≫
        (refinementTopProjection S D N q).hom).app ⊤ (restrictGlobal h _ x) =
      (homToSheaf _ _).app (op ⊤) w ∧
      (chartSections V N).hom (w.val.apply (Over.mk (𝟙 (⊤ : (chart V).Opens)))
        ((refinementTopSource h E q).hom.app ⊤ (restrictGlobal h _ u))) =
      N.presheaf.map (homOfLE h).op ((chartSections U N).hom
        (v.val.apply (Over.mk (𝟙 (⊤ : (chart U).Opens))) u)) := by
  let M := tilde ((listComplex B.generators).X q)
  let T := (restrict U).obj N
  let f := inclusion h
  let W := f ''ᵁ (⊤ : (chart V).Opens)
  let j : W ⟶ (⊤ : (chart U).Opens) := homOfLE le_top
  let a := (refinementTopSource h E q).inv
  let b := (composedRestriction h).hom.app N
  let v' := restrictHomOn f (⊤ : (chart V).Opens) (v.restrict j)
  have hn : restrictGlobal h (internalHom M T) ((homToSheaf M T).app (op ⊤) v) =
      (homToSheaf M T).app (op W) (v.restrict j) := by
    change (internalHom M T).presheaf.map j.op ((homToSheaf M T).app (op ⊤) v) = _
    exact (ConcreteCategory.congr_hom ((homToSheaf M T).naturality j.op) v).symm
  obtain ⟨w, hw, hval⟩ := H.app a b ⊤ v'
  refine ⟨w, ?_, ?_⟩
  · rw [refinementSignedProjection]
    change (H.map a b).app ⊤
      ((homRestriction f M T).hom.app ⊤
        (((restriction h).map (refinementTopProjection S B N q).hom).app ⊤
          (restrictGlobal h _ x))) = _
    rw [restrictGlobal_natural, hv, hn, homRestriction_section f ⊤ (v.restrict j)]
    exact hw
  · let e := refinementTopSource h E q
    let x' := restrictGlobal h M u
    have ha : a.app ⊤ (e.hom.app ⊤ x') = x' :=
      congrArg (fun u => u.app ⊤ x') e.hom_inv_id
    rw [hval]
    change (chartSections V N).hom (b.app ⊤
      (v'.val.apply (Over.mk (𝟙 (⊤ : (chart V).Opens))) (a.app ⊤ (e.hom.app ⊤ x')))) = _
    rw [ha]
    change (chartSections V N).hom
      (b.app ⊤ ((v.restrict j).val.apply
        ((Over.post (X := (⊤ : (chart V).Opens)) f.opensFunctor).obj (Over.mk (𝟙 _))) x')) = _
    let fW := Over.mk j
    change (chartSections V N).hom
      (b.app ⊤ ((v.restrict j).val.apply
        (Over.mk (f.opensFunctor.map (𝟙 (⊤ : (chart V).Opens)))) x')) = _
    have hp : f.opensFunctor.map (𝟙 (⊤ : (chart V).Opens)) = 𝟙 W := Subsingleton.elim _ _
    rw [hp]
    have hh := ConcreteCategory.congr_hom
      (v.val.naturality (Over.homMk j : fW ⟶ Over.mk (𝟙 (⊤ : (chart U).Opens))).op) u
    change v.val.apply fW (M.presheaf.map j.op u) =
      T.presheaf.map j.op (v.val.apply (Over.mk (𝟙 (⊤ : (chart U).Opens))) u) at hh
    change (chartSections V N).hom (b.app ⊤ (v.val.apply fW (M.presheaf.map j.op u))) = _
    rw [hh]
    exact restrictionSection_fromSpec h N (v.val.apply (Over.mk (𝟙 (⊤ : (chart U).Opens))) u)


private theorem topClass_mapExact {X Y : Scheme.{u}}
    (F : X.Modules ⥤ Y.Modules) [F.Additive] [F.PreservesHomology]
    (K : Complex X) (r : ℤ) (z : IsZero (K.X (r + 1))) :
    Specs.SchemeFoundations.AffineRegularImmersionKoszulModel.topClass
      (K := (F.mapHomologicalComplex (.up ℤ)).obj K) r
      (F.map_isZero z : IsZero (((F.mapHomologicalComplex (.up ℤ)).obj K).X (r + 1))) ≫
      ((K.sc r).mapHomologyIso F).hom =
    F.map (Specs.SchemeFoundations.AffineRegularImmersionKoszulModel.topClass r z) := by
  let K' := (F.mapHomologicalComplex (.up ℤ)).obj K
  let p := K.liftCycles (𝟙 (K.X r)) (r+1)
    ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk r (r+1) rfl)) (z.eq_of_tgt _ _)
  let q := K'.liftCycles (𝟙 (K'.X r)) (r+1)
    ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk r (r+1) rfl))
    ((F.map_isZero z).eq_of_tgt _ _)
  change (q ≫ (K.sc r |>.map F).homologyπ) ≫ ((K.sc r).mapHomologyIso F).hom =
    F.map (p ≫ (K.sc r).homologyπ)
  rw [Category.assoc, homologyComparisonπ, Functor.map_comp, ← Category.assoc]
  congr 1
  apply (cancel_mono (F.map (K.sc r).iCycles)).mp
  rw [Category.assoc, ShortComplex.mapCyclesIso_hom_iCycles, ← F.map_comp]
  change q ≫ K'.iCycles r = F.map (p ≫ K.iCycles r)
  simp only [q, p, HomologicalComplex.liftCycles_i]
  exact (F.map_id _).symm

end AffineRefinement


section ConormalClasses

open Specs.SchemeFoundations.RelativeDifferentialSheaf (sheafifyModules)
open Specs.SchemeFoundations.ConormalDifferentialSequence
open Specs.SchemeFoundations.ConormalAffineSections

variable {Z P : Scheme.{u}} (i : Z ⟶ P) [IsClosedImmersion i]

private abbrev conormalProjection :
    (kernelPower i 1).toPresheafOfModules ⟶
      ((push i).obj (conormal i)).val :=
  let K := (sheafifyModules P).obj (cotangentPresheaf i)
  (cokernel.π _ : (kernelPower i 1).toPresheafOfModules ⟶ cotangentPresheaf i) ≫
    PresheafOfModules.sheafificationHomEquiv (𝟙 P.ringCatSheaf.obj) (𝟙 K) ≫
    ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app K).val

/-- Taking the conormal class of an ideal section is linear for the ambient ring action. -/
def conormalClassLinear (U : P.Opens) :
    RingHom.ker (i.app U).hom →ₗ[Γ(P, U)] sectionModule ((push i).obj (conormal i)) U := by
  let g : (RingHom.ker (i.app U).hom ^ 1 : Ideal Γ(P, U)) →ₗ[Γ(P, U)]
      sectionModule ((push i).obj (conormal i)) U := ((conormalProjection i).app (op U)).hom
  exact g.comp (Submodule.inclusion (pow_one _).ge)

@[simp] theorem conormalClassLinear_apply (U : P.Opens) (r : RingHom.ker (i.app U).hom) :
    conormalClassLinear i U r = (show Γ((push i).obj (conormal i), U) from conormalSection i U r) :=
  rfl

/-- The conormal class construction commutes with restriction of ideal sections. -/
theorem conormalSection_restrict {U V : P.Opens} (j : V ⟶ U) (r : RingHom.ker (i.app U).hom)
    (r' : RingHom.ker (i.app V).hom) (hr : r'.val = P.presheaf.map j.op r.val) :
    (conormal i).presheaf.map ((Opens.map i.base).map j).op (conormalSection i U r) =
      conormalSection i V r' := by
  let a := Submodule.inclusion (show RingHom.ker (i.app U).hom ≤ RingHom.ker (i.app U).hom ^ 1
      from (pow_one _).ge) r
  have h := PresheafOfModules.naturality_apply (conormalProjection i) j.op a
  have h' : (kernelPower i 1).toPresheafOfModules.map j.op a =
      Submodule.inclusion (show RingHom.ker (i.app V).hom ≤ RingHom.ker (i.app V).hom ^ 1
        from (pow_one _).ge) r' := by
    apply Subtype.ext
    exact hr.symm
  rw [h'] at h
  exact h.symm

end ConormalClasses


section ChartCohomologyRefinement

open HomologicalComplex
open Specs.SchemeFoundations.AffineRegularImmersionKoszulModel
  (Presentation Augmentation ResolutionComparison chart koszul restrict signedDual)
open Specs.SchemeFoundations.AffineKoszulAugmentationRestriction
  (inclusion restriction restrictionComplex composedRestriction restrictedAugmentationTarget)
open Specs.SchemeFoundations.SignedHomOpenRestrictionComposition (cohomologyIso moduleRestrictionAdditive)
attribute [local instance] moduleRestrictionAdditive
open SchemeFoundations.SignedHomOpenRestrictionComposition
  (affineKoszulFirst exactRestriction)
open ChartModels

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
set_option maxRecDepth 1400

/-- Postcomposition in a comparison that uses the composition of restrictions. -/
private theorem postcomposeNaturality {X : Type*} {Y : Type*} {Z : Type*}
    [Category X] [Category Y] [Category Z]
    (U : X ⥤ Y) (J : Y ⥤ Z) (V : X ⥤ Z) (η : U ⋙ J ⟶ V)
    {A B : X} (e : A ⟶ B) {M M' T : Z} {K Q : Y}
    (u : M ⟶ M') (q₁ : M' ⟶ T) (q₂ : T ⟶ V.obj A)
    (a : M ⟶ J.obj K) (b₁ : K ⟶ Q) (b₂ : Q ⟶ U.obj A)
    (q : M' ⟶ V.obj B) (b : K ⟶ U.obj B)
    (h : u ≫ q₁ ≫ q₂ = a ≫ J.map (b₁ ≫ b₂) ≫ η.app A)
    (hq : q = q₁ ≫ q₂ ≫ V.map e) (hb : b = b₁ ≫ b₂ ≫ U.map e) :
    u ≫ q = a ≫ J.map b ≫ η.app B := by
  have hn : η.app A ≫ V.map e = J.map (U.map e) ≫ η.app B := (η.naturality e).symm
  calc
    u ≫ q = (u ≫ q₁ ≫ q₂) ≫ V.map e := by simp only [hq, Category.assoc]
    _ = a ≫ J.map (b₁ ≫ b₂) ≫ η.app A ≫ V.map e := by rw [h, Category.assoc, Category.assoc]
    _ = a ≫ J.map b ≫ η.app B := by
      rw [hn, hb]
      simp only [Functor.map_comp, Category.assoc]


/-- Comparison after applying the same ambient cohomology map on both charts. -/
private def RoofTransition.PostcomposeCompatible
    {C D E : Type*} [Category C] [Abelian C] [Category D] [Abelian D] [Category E] [Abelian E]
    (F : C ⥤ D) (J : D ⥤ E) (G : C ⥤ E) [F.Additive] [J.Additive] [G.Additive]
    [J.PreservesHomology] (e : F ⋙ J ≅ G)
    {P : CochainComplex D ℤ} {Q : CochainComplex E ℤ}
    (dom : (J.mapHomologicalComplex (.up ℤ)).obj P ≅ Q) (r : ℤ)
    {M : C} (left : P.homology r ⟶ F.obj M) (right : Q.homology r ⟶ G.obj M) : Prop :=
  homologyMap dom.hom r ≫ right = (exactCohomologyIso J P r).hom ≫ J.map left ≫ e.hom.app M

section
variable {C D E : Type*} [Category C] [Abelian C] [Category D] [Abelian D] [Category E] [Abelian E]
  (F : C ⥤ D) (J : D ⥤ E) (G : C ⥤ E) [F.Additive] [J.Additive] [G.Additive]
  [F.PreservesHomology] [J.PreservesHomology] [G.PreservesHomology]
  (e : F ⋙ J ≅ G) {K : CochainComplex C ℤ}
  (L : ComparisonRoof ((F.mapHomologicalComplex (.up ℤ)).obj K))
  (R : ComparisonRoof ((G.mapHomologicalComplex (.up ℤ)).obj K))
  (dom : (J.mapHomologicalComplex (.up ℤ)).obj L.source ≅ R.source) (r : ℤ)
  {M : C} (u : K.homology r ⟶ M)

private theorem RoofTransition.compatible_postcompose
    (h : RoofTransition.Compatibility F J G e L R dom r)
    (left : L.source.homology r ⟶ F.obj M) (right : R.source.homology r ⟶ G.obj M)
    (hl : left = (L.iso r).hom ≫ (exactCohomologyIso F K r).hom ≫ F.map u)
    (hr : right = (R.iso r).hom ≫ (exactCohomologyIso G K r).hom ≫ G.map u) :
    RoofTransition.PostcomposeCompatible F J G e dom r left right :=
  postcomposeNaturality F J G e.hom u (homologyMap dom.hom r)
    (R.iso r).hom (exactCohomologyIso G K r).hom
    (exactCohomologyIso J L.source r).hom (L.iso r).hom (exactCohomologyIso F K r).hom
    right left h hr hl

end

section
variable {Z P : Scheme.{u}} {i : Z ⟶ P} {U : P.affineOpens}
  {H : InternalMaps.{u}} {S : SignedModel H} {I : InjectiveComplex P}
  {B : Presentation i U} {a : Augmentation B}
  {N : P.Modules} {ρ : shapeSingle P N ⟶ I.obj} (b : ResolutionComparison B a S ρ)

/-- The forward map of the packed roof is the normalized chart map. -/
private theorem affineComparisonRoof_normalized_hom (r : ℤ) :
    ((affineComparisonRoof (canonicalSignedRestriction S) b).iso r).hom =
      (normalizedAffineRoof b r).hom := by
  rfl

end

section

variable {Z P : Scheme.{u}} {i : Z ⟶ P} {A : ClosedAdjunction i}
  {H : InternalMaps.{u}} {F : ClosedHom A H} {S : SignedModel H} {D : DerivedModel H S}
  {C : SectionsComparison D} {I : InjectiveComplex P} {L : InjectiveAdjunction A I}
  (G : HomAdjunction F C L)

private theorem chartComparison_packedFactor {U : P.affineOpens} {B : Presentation i U}
    {a : Augmentation B} {N : P.Modules} {ρ : shapeSingle P N ⟶ I.obj}
    (m : ResolutionComparison B a S ρ) (r : ℤ) :
    letI := exactRestriction U.2.fromSpec
    (cohomologyComparisonOfResolution G B m r).hom =
      ((affineComparisonRoof (canonicalSignedRestriction S) m).iso r).hom ≫
        (exactCohomologyIso (restrict U) (unitSignedComplex i S I) r).hom ≫
          (restrict U).map (unitSignedCohomology G r).hom := by
  letI := exactRestriction U.2.fromSpec
  exact (cohomologyComparisonOfResolution_hom_assoc G B m r).trans
    (congrArg (fun e => e ≫ (exactCohomologyIso (restrict U) (unitSignedComplex i S I) r).hom ≫
      (restrict U).map (unitSignedCohomology G r).hom) (affineComparisonRoof_normalized_hom m r).symm)

end


section
set_option linter.defProp false
private def ambientRoofAt {X : Scheme.{u}} {U V : X.affineOpens} (h : V ≤ U)
    {K : Complex X} (left : ComparisonRoof ((Specs.SchemeFoundations.AffineRegularImmersionKoszulModel.restrictComplex U).obj K))
    (right : ComparisonRoof ((Specs.SchemeFoundations.AffineRegularImmersionKoszulModel.restrictComplex V).obj K)) :=
  @RoofTransition.compatible_postcompose X.Modules (chart U).Modules (chart V).Modules
    _ _ _ _ _ _ (restrict U) (restriction h) (restrict V) _ _ _
    (exactRestriction U.2.fromSpec) (exactRestriction (inclusion h)) (exactRestriction V.2.fromSpec)
    (composedRestriction h) K left right

variable {Z P : Scheme.{u}} {i : Z ⟶ P} {A : ClosedAdjunction i}
  {H : InternalMaps.{u}} {F : ClosedHom A H} {S : SignedModel H} {D : DerivedModel H S}
  {C : SectionsComparison D} {I : InjectiveComplex P} {L : InjectiveAdjunction A I}
  (G : HomAdjunction F C L) {U V : P.affineOpens} (h : V ≤ U)
  {B : Presentation i U} {B' : Presentation i V}
  {a : Augmentation B} {a' : Augmentation B'} {N : P.Modules} {ρ : shapeSingle P N ⟶ I.obj}
  (m : ResolutionComparison B a S ρ) (m' : ResolutionComparison B' a' S ρ)
  (E : (restrictionComplex h).obj (koszul B) ≅ koszul B') (r : ℤ)


private def chartPostcomposeOnRoofs :=
  ambientRoofAt h (K := unitSignedComplex i S I) (affineComparisonRoof (canonicalSignedRestriction S) m)
    (affineComparisonRoof (canonicalSignedRestriction S) m')

private def chartPostcomposeOnTransition {M : P.Modules} :=
  chartPostcomposeOnRoofs h m m' (refinementSigned h (S := S) (N := N) E) r (M := M)

private def chartPostcomposeOnAmbient :=
  chartPostcomposeOnTransition h m m' E r (unitSignedCohomology G r).hom

variable (hr : ChartRefinementRoofSquare h m m' E r)

private def chartPostcomposeOnFormula := chartPostcomposeOnAmbient G h m m' E r hr

private def chartPostcomposeOnSourceMap :=
  chartPostcomposeOnFormula G h m m' E r hr (cohomologyComparisonOfResolution G B m r).hom

private def chartPostcomposeOnBothMaps :=
  chartPostcomposeOnSourceMap G h m m' E r hr (cohomologyComparisonOfResolution G B' m' r).hom

private def chartPostcomposeOnSourceFactor :=
  chartPostcomposeOnBothMaps G h m m' E r hr (chartComparison_packedFactor G m r)

private def chartPostcomposeOnTargetFactor :=
  chartPostcomposeOnSourceFactor G h m m' E r hr (chartComparison_packedFactor G m' r)


/-- Transport the affine roof under refinement and apply the common ambient comparison. -/
private def chartCohomology_refinement
    (ha : E.hom ≫ a'.map =
      (restrictionComplex h).map a.map ≫ (restrictedAugmentationTarget (i := i) h).hom) :=
  chartPostcomposeOnTargetFactor G h m m' E r (refinementRoof h m m' E ha r)

end

end ChartCohomologyRefinement

section CoefficientBaseChange

open Specs.SchemeFoundations.ConormalAffineSections
open Specs.SchemeFoundations.ConormalDifferentialSequence (pullSection)
open scoped Pointwise

set_option maxRecDepth 1400

variable {Z P : Scheme.{u}} (i : Z ⟶ P) [IsClosedImmersion i] (U : P.affineOpens)
variable {N : P.Modules}
variable (e : tilde (sectionModule N U.1) ≅ N.restrict U.2.fromSpec)

/-- The coefficient quotient on an affine chart is the section module of
the pulled-back coefficient, with ambient scalars acting through the quotient. -/
def closedCoefficientSections :
    (Γ(N, U.1) ⧸ ((RingHom.ker (i.app U.1).hom • (⊤ : Submodule Γ(P, U.1) Γ(N, U.1))) :
      Submodule Γ(P, U.1) Γ(N, U.1))) ≃ₗ[Γ(P, U.1)] Γ((push i).obj ((Scheme.Modules.pullback i).obj N), U.1) :=
  closedCoefficientQuotient (i.app U.1).hom (i.app_surjective U.1 U.2) (sectionModule N U.1) ≪≫ₗ
    ((ModuleCat.restrictScalars (i.app U.1).hom).mapIso
      (SchemeFoundations.ConormalAffineSections.sectionsOfTildeIso (closedChart i U)
        (SchemeFoundations.ConormalAffineSections.affinePullbackOfTildeIso i U e))).toLinearEquiv.symm

open private sectionsOfTildeIso_section from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ConormalAffineSections

theorem closedCoefficientSections_mk (t : Γ(N, U.1))
    (he : (chartSections U N).hom (e.hom.app ⊤ (tilde.toOpen _ ⊤ t)) = t) :
    closedCoefficientSections i U e (Submodule.Quotient.mk t) = pullSection i N U.1 t := by
  let a := SchemeFoundations.ConormalAffineSections.affinePullbackOfTildeIso i U e
  let b := SchemeFoundations.ConormalAffineSections.sectionsOfTildeIso (closedChart i U) a
  let c := ((ModuleCat.restrictScalars (i.app U.1).hom).mapIso b).toLinearEquiv
  let q := closedCoefficientQuotient (i.app U.1).hom (i.app_surjective U.1 U.2) (sectionModule N U.1)
  have ht : b.hom (pullSection i N U.1 t) =
      ModuleCat.ExtendRestrictScalarsAdj.Unit.map (i.app U.1).hom (X := sectionModule N U.1) t := by
    apply sectionsOfTildeIso_section (closedChart i U) a
    have ht' := SchemeFoundations.ConormalAffineSections.affinePullbackOfTildeIso_section i U e t
    rw [he] at ht'
    exact ht'
  have hq := closedCoefficientQuotient_mk (i.app U.1).hom (i.app_surjective U.1 U.2)
    (sectionModule N U.1) t
  have h : closedCoefficientSections i U e (Submodule.Quotient.mk t) =
      c.symm (q (Submodule.Quotient.mk t)) := rfl
  exact h.trans (c.symm_apply_eq.mpr (hq.trans ht.symm))

end CoefficientBaseChange

section ChartDeterminantComparison

open LineBundleSpecs
open Specs.SchemeFoundations.ConormalAffineSections
open Specs.SchemeFoundations.ConormalDifferentialSequence (conormal pullSection)
open Specs.SchemeFoundations.RelativeDifferentialSheaf (exteriorPower LocalFrame)
open Specs.SchemeFoundations.AffineRegularImmersionKoszulModel (coefficientQuotient)
open scoped Pointwise
open private chartTilde chartTilde_formula toOpen_map_apply from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineRegularImmersionKoszulModel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 1800

variable {Z P T : Scheme.{u}} {i : Z ⟶ P} [IsClosedImmersion i] {p : P ⟶ T}
variable {c n : ℕ} (B : RegularChart i c)
variable (e : tilde (sectionModule (ωP p n) B.U.1) ≅ (chartRestriction B).obj (ωP p n))
variable (b : LocalFrame (dual (exteriorPower (conormal i) c)) (i ⁻¹ᵁ B.U.1) 1)

private def determinantCoefficient :
    coefficientQuotient (ChartModels.presentation B) (ωP p n) ≃ₗ[chartRing B]
      sectionModule ((push i).obj (determinantLine i p n c)) B.U.1 :=
  let E := (tensorWithFrameSections (A := (Scheme.Modules.pullback i).obj (ωP p n)) b).toModuleIso
  closedCoefficientSections i B.U e ≪≫ₗ
    ((ModuleCat.restrictScalars (i.app B.U.1).hom).mapIso E).toLinearEquiv

private theorem determinantCoefficient_mk (t : Γ(ωP p n, B.U.1))
    (he : (chartSections B.U (ωP p n)).hom (e.hom.app ⊤ (tilde.toOpen _ ⊤ t)) = t) :
    determinantCoefficient B e b (Submodule.Quotient.mk t) =
    tensorSection ((Scheme.Modules.pullback i).obj (ωP p n))
      (dual (exteriorPower (conormal i) c)) (i ⁻¹ᵁ B.U.1)
        (pullSection i (ωP p n) B.U.1 t) (b.basis (Over.mk (𝟙 (i ⁻¹ᵁ B.U.1))) 0) := by
  let f := tensorWithFrameSections (A := (Scheme.Modules.pullback i).obj (ωP p n)) b
  have h : determinantCoefficient B e b (Submodule.Quotient.mk t) =
      f (closedCoefficientSections i B.U e (Submodule.Quotient.mk t)) := rfl
  exact h.trans ((congrArg f (closedCoefficientSections_mk i B.U e t he)).trans
    (tensorWithFrameSections_apply b _))

private def chartDeterminantQuotient [((push i).obj (determinantLine i p n c) |>.restrict B.U.2.fromSpec).IsQuasicoherent] :
    tilde (coefficientQuotient (ChartModels.presentation B) (ωP p n)) ≅
      (chartRestriction B).obj ((push i).obj (determinantLine i p n c)) :=
  let N := (push i).obj (determinantLine i p n c)
  letI : IsIso (N.restrict B.U.2.fromSpec).fromTildeΓ :=
    (isQuasicoherent_iff_isIso_fromTildeΓ (N.restrict B.U.2.fromSpec)).1 inferInstance
  (tilde.functor (chartRing B)).mapIso (determinantCoefficient B e b).toModuleIso ≪≫ chartTilde B.U N

private theorem chartDeterminantQuotient_mk
    [((push i).obj (determinantLine i p n c) |>.restrict B.U.2.fromSpec).IsQuasicoherent]
    (t : Γ(ωP p n, B.U.1))
    (he : (chartSections B.U (ωP p n)).hom (e.hom.app ⊤ (tilde.toOpen _ ⊤ t)) = t) :
    (chartSections B.U ((push i).obj (determinantLine i p n c))).hom
      ((chartDeterminantQuotient B e b).hom.app ⊤ (tilde.toOpen _ ⊤ (Submodule.Quotient.mk t))) =
    tensorSection ((Scheme.Modules.pullback i).obj (ωP p n))
      (dual (exteriorPower (conormal i) c)) (i ⁻¹ᵁ B.U.1)
        (pullSection i (ωP p n) B.U.1 t) (b.basis (Over.mk (𝟙 (i ⁻¹ᵁ B.U.1))) 0) := by
  let N := (push i).obj (determinantLine i p n c)
  let d := (determinantCoefficient B e b).toModuleIso
  letI : IsIso (N.restrict B.U.2.fromSpec).fromTildeΓ :=
    (isQuasicoherent_iff_isIso_fromTildeΓ (N.restrict B.U.2.fromSpec)).1 inferInstance
  change (chartSections B.U N).hom
    ((chartTilde B.U N).hom.app ⊤
      ((tilde.map d.hom).app ⊤ (tilde.toOpen _ ⊤ (Submodule.Quotient.mk t)))) = _
  rw [toOpen_map_apply]
  exact (chartTilde_formula B.U N (d.hom (Submodule.Quotient.mk t))).trans
    (determinantCoefficient_mk B e b t he)

end ChartDeterminantComparison

section ConormalChangeOfGenerators

open Module LineBundleSpecs
open Specs.SchemeFoundations.ConormalAffineSections
open Specs.SchemeFoundations.ConormalDifferentialSequence (conormal conormalSection pullSection)
open Specs.SchemeFoundations.RelativeDifferentialSheaf
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 1800

open private dualSectionsEquiv dualSectionsEquiv_apply evaluateDual
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DeterminantExactSequence

private theorem alternatingMap_matrix {R M N : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {n : ℕ} (f : M [⋀^Fin n]→ₗ[R] N) (s : Fin n → M) (C : Matrix (Fin n) (Fin n) R) :
    f (fun j ↦ ∑ k, C k j • s k) = C.det • f s := by
  let basis := Pi.basisFun R (Fin n)
  let l := basis.constr R s
  let g := f.compLinearMap l
  have hbase : g basis = f s := by
    change f (fun j ↦ l (basis j)) = f s
    congr 1
    funext j
    exact basis.constr_basis R s j
  have hg : g = basis.det.smulRight (f s) := by
    apply basis.ext_alternating
    intro v hv
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective v (Finite.injective_iff_bijective.mp hv)
    change g (basis ∘ σ) = basis.det.smulRight (f s) (basis ∘ σ)
    rw [g.map_perm, AlternatingMap.map_perm, hbase]
    congr 1
    change f s = basis.det basis • f s
    rw [Basis.det_self, one_smul]
  let v : Fin n → Fin n → R := fun j k ↦ C k j
  have hl (j : Fin n) : l (v j) = ∑ k, C k j • s k := by
    simp only [l, basis, Basis.constr_apply_fintype, Pi.basisFun_equivFun,
      LinearEquiv.refl_apply, v]
  have hdet : basis.det v = C.det := by
    rw [Pi.basisFun_det_apply]
    change (Matrix.transpose C).det = C.det
    exact Matrix.det_transpose C
  change f (fun j ↦ ∑ k, C k j • s k) = _
  simp only [← hl]
  change g v = _
  rw [hg]
  change basis.det v • f s = _
  rw [hdet]

private theorem exteriorProduct_matrix {X : Scheme.{u}} (M : X.Modules) (U : X.Opens)
    {n : ℕ} (s : Fin n → Γ(M, U)) (C : Matrix (Fin n) (Fin n) Γ(X, U)) :
    exteriorProduct M n U (fun j ↦ ∑ k, C k j • s k) =
      C.det • (show Γ(exteriorPower M n, U) from exteriorProduct M n U s) := by
  let P := exteriorPowerPresheaf (R := X.presheaf) M.val n
  let a : P ⟶ (exteriorPower M n).val :=
    PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)
      (𝟙 ((sheafifyModules X).obj P))
  let aU : (⋀[Γ(X, U)]^n Γ(M, U)) →ₗ[Γ(X, U)] Γ(exteriorPower M n, U) :=
    (a.app (op U)).hom
  exact alternatingMap_matrix (aU.compAlternatingMap (exteriorPower.ιMulti Γ(X, U) n)) s C

set_option backward.isDefEq.respectTransparency false in
private theorem conormalWedge_matrix {Z P : Scheme.{u}} (i : Z ⟶ P) [IsClosedImmersion i]
    (U : P.affineOpens) {c : ℕ}
    (x y : List Γ(P, U.1)) (hx : x.length = c) (hy : y.length = c)
    (hxI : Ideal.ofList x = RingHom.ker (i.app U.1).hom)
    (hyI : Ideal.ofList y = RingHom.ker (i.app U.1).hom)
    (hxR : RingTheory.Sequence.IsRegular Γ(P, U.1) x)
    (hyR : RingTheory.Sequence.IsRegular Γ(P, U.1) y)
    (C : Matrix (Fin c) (Fin c) Γ(P, U.1))
    (hC : ∀ j : Fin c, x.get (Fin.cast hx.symm j) =
      ∑ k : Fin c, C k j * y.get (Fin.cast hy.symm k)) :
    conormalWedge (⟨U, x, hx, hxI, hxR⟩ : RegularChart i c) =
      (i.app U.1) C.det • conormalWedge (⟨U, y, hy, hyI, hyR⟩ : RegularChart i c) := by
  let V := i ⁻¹ᵁ U.1
  let x' (j : Fin c) : RingHom.ker (i.app U.1).hom :=
    ⟨x.get (Fin.cast hx.symm j), hxI ▸ Ideal.subset_span (List.get_mem _ _)⟩
  let y' (j : Fin c) : RingHom.ker (i.app U.1).hom :=
    ⟨y.get (Fin.cast hy.symm j), hyI ▸ Ideal.subset_span (List.get_mem _ _)⟩
  let C' : Matrix (Fin c) (Fin c) Γ(Z, V) := (i.app U.1).hom.mapMatrix C
  let t (j : Fin c) : Γ(conormal i, V) := conormalSection i U.1 (y' j)
  have ht (j : Fin c) : conormalSection i U.1 (x' j) = ∑ k, C' k j • t k := by
    have he : x' j = ∑ k, C k j • y' k := by
      apply Subtype.ext
      simpa only [x', y', Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul] using hC j
    have hs := congrArg (conormalClassLinear i U.1) he
    rw [map_sum] at hs
    simp only [map_smul, conormalClassLinear_apply] at hs
    exact hs
  change exteriorProduct (conormal i) c V (fun j ↦ conormalSection i U.1 (x' j)) =
      (i.app U.1) C.det • (show Γ(exteriorPower (conormal i) c, V) from
        exteriorProduct (conormal i) c V t)
  simp only [ht]
  rw [exteriorProduct_matrix]
  rw [show (i.app U.1) C.det = C'.det from (i.app U.1).hom.map_det C]


private theorem determinantTensor_cancel {Z P : Scheme.{u}} {i : Z ⟶ P} [IsClosedImmersion i]
    {n : ℕ} {T : Scheme.{u}} {p : P ⟶ T}
    (U : P.Opens) (M : Z.Modules) (a : Γ(P, U))
    (s s' : Γ(M, i ⁻¹ᵁ U))
    (b : LocalFrame M (i ⁻¹ᵁ U) 1)
    (hb : b.basis (Over.mk (𝟙 (i ⁻¹ᵁ U))) 0 = s')
    (e e' : HomOn M (unit Z) (i ⁻¹ᵁ U))
    (he : e.val.apply (Over.mk (𝟙 (i ⁻¹ᵁ U))) s = (1 : Γ(Z, i ⁻¹ᵁ U)))
    (he' : e'.val.apply (Over.mk (𝟙 (i ⁻¹ᵁ U))) s' = (1 : Γ(Z, i ⁻¹ᵁ U)))
    (h : s = (i.app U a) • s')
    (t : Γ(ωP p n, U)) :
    tensorSection ((Scheme.Modules.pullback i).obj (ωP p n)) (dual M) (i ⁻¹ᵁ U)
      (pullSection i (ωP p n) U (a • t)) ((homToSheaf _ _).app (op (i ⁻¹ᵁ U)) e) =
    tensorSection ((Scheme.Modules.pullback i).obj (ωP p n)) (dual M) (i ⁻¹ᵁ U)
      (pullSection i (ωP p n) U t) ((homToSheaf _ _).app (op (i ⁻¹ᵁ U)) e') := by
  let V := i ⁻¹ᵁ U
  let W := Over.mk (𝟙 V)
  let q : Γ(Z, V) := i.app U a
  let H₀ := (homToSheaf M (unit Z)).app (op V)
  let dl := dualSectionsEquiv b
  have hl : q • (H₀ e) = H₀ e' := by
    apply dl.injective
    rw [map_smul]
    change q • dualSectionsEquiv b ((homToSheaf _ _).app (op V) e) =
      dualSectionsEquiv b ((homToSheaf _ _).app (op V) e')
    rw [dualSectionsEquiv_apply, dualSectionsEquiv_apply]
    apply (b.basis W).ext
    intro j
    rw [show j = 0 from Subsingleton.elim _ _, hb]
    change q • (evaluateDual M V e) s' = (evaluateDual M V e') s'
    rw [← map_smul]
    exact (congrArg (evaluateDual M V e) h.symm).trans (he.trans he'.symm)
  have hp : pullSection i (ωP p n) U (a • t) = q • pullSection i (ωP p n) U t :=
    (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (ωP p n)).val.app (op U)).hom.map_smul a t
  rw [hp, ← hl]
  change (tensorToSheaf _ _).app (op V)
      ((q • pullSection i (ωP p n) U t) ⊗ₜ[Γ(Z, V)] (H₀ e)) =
    (tensorToSheaf _ _).app (op V)
      ((pullSection i (ωP p n) U t) ⊗ₜ[Γ(Z, V)] (q • (H₀ e)))
  rw [← TensorProduct.smul_tmul' (R := Γ(Z, V)), TensorProduct.tmul_smul]

end ConormalChangeOfGenerators

section AffineMapComparison

open LineBundleSpecs
open Specs.SchemeFoundations.ConormalAffineSections (chartSections)
open Specs.SchemeFoundations.AffineRegularImmersionKoszulModel (chart restrict)

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
set_option maxRecDepth 1600

open private restrictHomOn from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private ofGlobalHomOn from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineRegularImmersionKoszulModel
open Specs.SchemeFoundations.ConormalAmbientCharts (chartImageTop)
open Specs.SchemeFoundations.AffineKoszulAugmentationRestriction
  (restriction restrictGlobal composedRestriction)
open private restrictGlobal_natural composedRestriction_section restricted_tilde_hom_ext
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineKoszulAugmentationRestriction

private theorem chartSections_map {X : Scheme.{u}} (U : X.affineOpens)
    {M N : X.Modules} (f : M ⟶ N) (s : Γ(M.restrict U.2.fromSpec, ⊤)) :
    (chartSections U N).hom (((Scheme.Modules.restrictFunctor U.2.fromSpec).map f).app ⊤ s) =
      f.app U.1 ((chartSections U M).hom s) :=
  (PresheafOfModules.naturality_apply f.val (eqToHom (chartImageTop U).symm).op s).symm

private theorem exists_chartHom {X : Scheme.{u}} (U : X.affineOpens) {M N : X.Modules}
    (a : HomOn M N U.1) :
    ∃ f : M.restrict U.2.fromSpec ⟶ N.restrict U.2.fromSpec,
      ∀ s : Γ(M.restrict U.2.fromSpec, ⊤),
        (chartSections U N).hom (f.app ⊤ s) =
          a.val.apply (Over.mk (𝟙 U.1)) ((chartSections U M).hom s) := by
  let prove {Y : Scheme.{u}} (g : Y ⟶ X) [IsOpenImmersion g] (V : X.Opens)
      (hV : g ''ᵁ (⊤ : Y.Opens) = V) (a : HomOn M N V) :
      ∃ f : M.restrict g ⟶ N.restrict g, ∀ s : Γ(M.restrict g, ⊤),
        (N.restrictAppIso g ⊤ ≪≫ N.presheaf.mapIso (eqToIso hV.symm).op).hom (f.app ⊤ s) =
        a.val.apply (Over.mk (𝟙 V))
          ((M.restrictAppIso g ⊤ ≪≫ M.presheaf.mapIso (eqToIso hV.symm).op).hom s) := by
    subst V
    exact ⟨ofGlobalHomOn (restrictHomOn g ⊤ a), by
      intro s
      simp only [eqToIso_refl, Iso.op_refl, Functor.mapIso_refl, Iso.trans_refl]
      rfl⟩
  exact prove U.2.fromSpec U.1 (chartImageTop U) a

/-- To compare local maps after affine restriction, it suffices to test the
restricted representatives of the source affine module. -/
private theorem chartMaps_restriction_ext {X : Scheme.{u}} {U V : X.affineOpens}
    (h : V ≤ U) {M N : X.Modules} {Q : ModuleCat Γ(X, U.1)}
    (q : tilde Q ≅ M.restrict U.2.fromSpec) (a b : HomOn M N V.1)
    (eq : ∀ t : Q,
      let j : V.1 ⟶ U.1 := homOfLE h
      let v := M.presheaf.map j.op ((chartSections U M).hom
        (q.hom.app ⊤ (tilde.toOpen Q ⊤ t)))
      a.val.apply (Over.mk (𝟙 V.1)) v = b.val.apply (Over.mk (𝟙 V.1)) v)
    (s : Γ(M, V.1)) : a.val.apply (Over.mk (𝟙 V.1)) s = b.val.apply (Over.mk (𝟙 V.1)) s := by
  obtain ⟨f, hf⟩ := exists_chartHom V a
  obtain ⟨g, hg⟩ := exists_chartHom V b
  let e := (restriction h).mapIso q ≪≫ (composedRestriction h).app M
  have he : e.hom ≫ f = e.hom ≫ g := by
    apply restricted_tilde_hom_ext h
    intro t
    let x := tilde.toOpen Q ⊤ t
    let y := restrictGlobal h _ x
    have hs : (chartSections V M).hom (e.hom.app ⊤ y) =
        M.presheaf.map (homOfLE h).op ((chartSections U M).hom (q.hom.app ⊤ x)) := by
      change (chartSections V M).hom (((composedRestriction h).hom.app M).app ⊤
        (((restriction h).map q.hom).app ⊤ y)) = _
      rw [restrictGlobal_natural h q.hom x]
      simpa only [Iso.hom_inv_id_apply] using
        composedRestriction_section h M ((chartSections U M).hom (q.hom.app ⊤ x))
    apply (ConcreteCategory.bijective_of_isIso (chartSections V N).hom).1
    change (chartSections V N).hom (f.app ⊤ (e.hom.app ⊤ y)) =
      (chartSections V N).hom (g.app ⊤ (e.hom.app ⊤ y))
    rw [hf, hg, hs]
    exact eq t
  have hfg : f = g := (cancel_epi e.hom).mp he
  let x := (chartSections V M).inv s
  subst g
  simpa only [x, Iso.inv_hom_id_apply] using (hf x).symm.trans (hg x)

/-- Evaluating the affine isomorphism on the associated section of a module
recovers a section over the original affine chart. -/
private def associatedSection {X : Scheme.{u}} (U : X.affineOpens)
    (M : X.Modules) {Q : ModuleCat Γ(X, U.1)} (e : tilde Q ≅ M.restrict U.2.fromSpec)
    (q : Q) : Γ(M, U.1) := by
  let x : Γ(tilde Q, ⊤) := tilde.toOpen Q ⊤ q
  let y : Γ(M.restrict U.2.fromSpec, ⊤) := e.hom.app ⊤ x
  exact (chartSections U M).hom y

private theorem associatedSection_surjective {X : Scheme.{u}} (U : X.affineOpens)
    (M : X.Modules) {Q : ModuleCat Γ(X, U.1)} (e : tilde Q ≅ M.restrict U.2.fromSpec) :
    Function.Surjective (associatedSection U M e) := by
  let a := (chartSections U M).hom
  let b := e.hom.app ⊤
  let c := tilde.toOpen Q ⊤
  have ha := (ConcreteCategory.bijective_of_isIso a).2
  have hb := (ConcreteCategory.bijective_of_isIso b).2
  have hc := (ConcreteCategory.bijective_of_isIso c).2
  exact ha.comp (hb.comp hc)

private theorem compareTopClassUnderFunctor {X Y : Scheme.{u}}
    (J : X.Modules ⥤ Y.Modules) [J.Additive] [J.PreservesHomology]
    {K : Complex X} {K' : Complex Y}
    (e : (J.mapHomologicalComplex (.up ℤ)).obj K ⟶ K') (r : ℤ)
    (z : IsZero (K.X (r + 1))) (z' : IsZero (K'.X (r + 1)))
    {P : X.Modules} {P' : Y.Modules} (k : K.homology r ⟶ P) (k' : K'.homology r ⟶ P')
    (t : J.obj P ⟶ P')
    (naturality :
      topClass (K := (J.mapHomologicalComplex (.up ℤ)).obj K) r (J.map_isZero z : IsZero (((J.mapHomologicalComplex (.up ℤ)).obj K).X (r + 1))) ≫
        HomologicalComplex.homologyMap e r = e.f r ≫ topClass (K := K') r z')
    (exactness :
      topClass (K := (J.mapHomologicalComplex (.up ℤ)).obj K) r (J.map_isZero z : IsZero (((J.mapHomologicalComplex (.up ℤ)).obj K).X (r + 1))) ≫
        ((K.sc r).mapHomologyIso J).hom = J.map (topClass (K := K) r z))
    (cohomology : HomologicalComplex.homologyMap e r ≫ k' =
      ((K.sc r).mapHomologyIso J).hom ≫ J.map k ≫ t) :
    e.f r ≫ (topClass (K := K') r z' ≫ k') = J.map (topClass (K := K) r z ≫ k) ≫ t := by
  let a := topClass (K := (J.mapHomologicalComplex (.up ℤ)).obj K) r (J.map_isZero z : IsZero (((J.mapHomologicalComplex (.up ℤ)).obj K).X (r + 1)))
  calc
    _ = (e.f r ≫ topClass (K := K') r z') ≫ k' := (Category.assoc _ _ _).symm
    _ = (a ≫ HomologicalComplex.homologyMap e r) ≫ k' := congrArg (· ≫ k') naturality.symm
    _ = a ≫ (HomologicalComplex.homologyMap e r ≫ k') := Category.assoc _ _ _
    _ = a ≫ (((K.sc r).mapHomologyIso J).hom ≫ J.map k ≫ t) := congrArg (a ≫ ·) cohomology
    _ = (a ≫ ((K.sc r).mapHomologyIso J).hom) ≫ J.map k ≫ t := (Category.assoc _ _ _).symm
    _ = J.map (topClass (K := K) r z) ≫ J.map k ≫ t := congrArg (· ≫ J.map k ≫ t) exactness
    _ = (J.map (topClass (K := K) r z) ≫ J.map k) ≫ t := (Category.assoc _ _ _).symm
    _ = J.map (topClass (K := K) r z ≫ k) ≫ t := congrArg (· ≫ t) (J.map_comp _ _).symm


private theorem chartSections_compare_restrict {P : Scheme.{u}} {U V : P.affineOpens}
    (h : V ≤ U) {M : P.Modules} {T : (chart U).Modules} {T' : (chart V).Modules}
    (f : T ⟶ (restrict U).obj M) (f' : T' ⟶ (restrict V).obj M)
    (g : (restriction h).obj T ⟶ T')
    (square : g ≫ f' = (restriction h).map f ≫ (composedRestriction h).hom.app M)
    (x : Γ(T, ⊤))
    (restrictionFormula :
      (chartSections V M).hom (((composedRestriction h).hom.app M).app ⊤
        (restrictGlobal h _ (f.app ⊤ x))) =
      M.presheaf.map (homOfLE h).op ((chartSections U M).hom (f.app ⊤ x)))
    (naturality :
      ((restriction h).map f).app ⊤ (restrictGlobal h T x) =
        restrictGlobal h ((restrict U).obj M) (f.app ⊤ x)) :
    M.presheaf.map (homOfLE h).op ((chartSections U M).hom (f.app ⊤ x)) =
      (chartSections V M).hom (f'.app ⊤ (g.app ⊤ (restrictGlobal h T x))) := by
  let y := restrictGlobal h T x
  let r := (composedRestriction h).hom.app M
  let q := (chartSections V M).hom
  have happ : (g ≫ f').app ⊤ = (((restriction h).map f) ≫ r).app ⊤ :=
    congrArg (fun k : (restriction h).obj T ⟶ (restrict V).obj M => k.app ⊤) square
  have hs := ConcreteCategory.congr_hom happ y
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app] at hs
  simp only [ConcreteCategory.comp_apply] at hs
  rw [naturality] at hs
  exact restrictionFormula.symm.trans (congrArg q hs.symm)

private theorem chartHom_restrict_of_numerators {P : Scheme.{u}} {U V : P.affineOpens}
    (h : V ≤ U) {M N : P.Modules} {Q : ModuleCat Γ(P, U.1)}
    (q : tilde Q ≅ M.restrict U.2.fromSpec) {T : Type u} (num : T → Q)
    (surj : Function.Surjective num)
    (f : HomOn M N U.1) (g : HomOn M N V.1)
    (hf : ∀ t : T,
      let j : V.1 ⟶ U.1 := homOfLE h
      let x := (chartSections U M).hom (q.hom.app ⊤ (tilde.toOpen Q ⊤ (num t)))
      N.presheaf.map j.op (f.val.apply (Over.mk (𝟙 U.1)) x) =
        g.val.apply (Over.mk (𝟙 V.1)) (M.presheaf.map j.op x))
    (s : Γ(M, V.1)) :
    f.val.apply (Over.mk (homOfLE h)) s = g.val.apply (Over.mk (𝟙 V.1)) s := by
  let j : V.1 ⟶ U.1 := homOfLE h
  change (HomOn.restrict j f).val.apply (Over.mk (𝟙 V.1)) s = _
  apply chartMaps_restriction_ext h q (HomOn.restrict j f) g _ s
  intro t
  obtain ⟨a, rfl⟩ := surj t
  let x := (chartSections U M).hom (q.hom.app ⊤ (tilde.toOpen Q ⊤ (num a)))
  change f.val.apply (Over.mk j) (M.presheaf.map j.op x) =
      g.val.apply (Over.mk (𝟙 V.1)) (M.presheaf.map j.op x)
  have hn := NatTrans.naturality_apply f.val
    (Over.homMk j : Over.mk j ⟶ Over.mk (𝟙 U.1)).op x
  change f.val.apply (Over.mk j) (M.presheaf.map j.op x) =
      N.presheaf.map j.op (f.val.apply (Over.mk (𝟙 U.1)) x) at hn
  exact hn.trans (hf a)

end AffineMapComparison

section AffineRefinementWitness

open Specs.SchemeFoundations.AffineRegularImmersionKoszulModel (Presentation Augmentation closedUnit koszul singleZero)
open Specs.SchemeFoundations.AffineKoszulAugmentationRestriction
open Specs.SchemeFoundations.ConormalAffineSections (chartSections)
open scoped Pointwise

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
set_option maxRecDepth 1500
set_option quotPrecheck false

variable {Z P : Scheme.{u}} {i : Z ⟶ P}

private theorem presentation_eq_of_generators {U : P.affineOpens} (B B' : Presentation i U)
    (h : B.generators = B'.generators) : B = B' := by
  cases B
  cases B'
  cases h
  rfl

private theorem augmentation_map_eq {U : P.affineOpens} {B : Presentation i U}
    (a b : Augmentation B) : a.map = b.map := by
  let K := closedUnit i
  let f := Specs.SchemeFoundations.AffineRegularImmersionKoszulModel.restrict U
  have hq : a.quotientIso.hom = b.quotientIso.hom := by
    apply ((tilde.adjunction (R := Γ(P, U.1))).homEquiv _ _).injective
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective t
    apply (ConcreteCategory.bijective_of_isIso (chartSections U K).hom).injective
    exact (a.quotient_formula s).trans (b.quotient_formula s).symm
  apply HomologicalComplex.hom_ext
  intro r
  by_cases hr : r = 0
  · subst r
    apply (cancel_mono (f.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 K).hom)).mp
    rw [a.map_zero, b.map_zero, hq]
  · exact (f.map_isZero (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 K r hr)).eq_of_tgt _ _

/-- The comparison on the restricted ordered list can be used with any
chosen augmentation for that list. -/
private theorem refinementWithAugmentation (refinement : refinementType.{u}) [IsClosedImmersion i]
    {U V : P.affineOpens} (h : V ≤ U) (hne : Nonempty (i ⁻¹ᵁ V.1))
    (B : Presentation i U) (D : Presentation i V)
    (hD : D.generators = B.generators.map (sectionRestriction h).hom)
    (a : Augmentation B) (d : Augmentation D) :
    ∃ e : (restrictionComplex h).obj (koszul B) ≅ koszul D,
      e.hom ≫ d.map = (restrictionComplex h).map a.map ≫
        (restrictedAugmentationTarget (i := i) h).hom ∧
      (∀ r : Γ(P, U.1),
        (e.hom.f (-(B.generators.length : ℤ)) ≫ (degree D B.generators.length).hom).app ⊤
          (restrictGlobal h _ ((degree B B.generators.length).inv.app ⊤
            (tilde.toOpen ((listComplex B.generators).X B.generators.length) ⊤
              (r • orderedWedge B.generators)))) =
            tilde.toOpen ((listComplex D.generators).X B.generators.length) ⊤
              (sectionRestriction h r • refinedOrderedWedge h hD)) := by
  obtain ⟨D', hD', d', baseChange, e, scalarTerms, hbaseChange, hscalarTerms,
      hcomponents, haug, htop⟩ := refinement i h hne B a
  clear hcomponents hscalarTerms hbaseChange scalarTerms baseChange
  have hP : D' = D := presentation_eq_of_generators D' D (hD'.trans hD.symm)
  subst D'
  exact ⟨e, (congrArg (e.hom ≫ ·) (augmentation_map_eq d d')).trans haug, htop⟩

end AffineRefinementWitness

section DeterminantGluing

open LineBundleSpecs
open Specs.SchemeFoundations.ConormalAffineSections
open Specs.SchemeFoundations.ConormalDifferentialSequence (conormal conormalSection pullSection)
open Specs.SchemeFoundations.RelativeDifferentialSheaf (exteriorPower LocalFrame)
open Specs.SchemeFoundations.AffineRegularImmersionKoszulModel (coefficientQuotient)
open scoped Pointwise

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
set_option maxRecDepth 1600
set_option quotPrecheck false

variable {Z P T : Scheme.{u}} {i : Z ⟶ P} [IsClosedImmersion i] {p : P ⟶ T} {n c : ℕ}
variable {A : ClosedAdjunction i} {H : InternalMaps.{u}} {F : ClosedHom A H}
variable {S : SignedModel H} {D : DerivedModel H S} {C : SectionsComparison D}
variable {I : InjectiveComplex P} {L : InjectiveAdjunction A I}
variable (G : HomAdjunction F C L) {ρ : shapeSingle P (ωP p n) ⟶ I.obj}

local notation "N" => ωP p n
local notation "M" => (asInjective L).obj.homology (c : ℤ)
local notation "J" => determinantLine i p n c
local notation "PM" => (push i).obj M
local notation "PJ" => (push i).obj J

open Specs.SchemeFoundations.AffineKoszulAugmentationRestriction (sectionRestriction)

private def chartQuotientSection (B : RegularChart i c)
    (m : ChartModels.LocalComparison S B ρ) (t : Γ(N, B.U.1)) : Γ(PM, B.U.1) :=
  ChartModels.quotientSection G B m t

private theorem chartQuotientSection_surjective (B : RegularChart i c)
    (m : ChartModels.LocalComparison S B ρ) : Function.Surjective (chartQuotientSection G B m) := by
  let q := ChartModels.quotientModel G B m.augmentation m.resolution m.signed m.top
  exact (associatedSection_surjective B.U PM q).comp (Submodule.Quotient.mk_surjective _)

/-- Sectionwise form of the local identification of the sole cohomology.
The value is prescribed on the orientation quotient, which generates the
associated module on the affine chart. -/
private structure ChartDeterminantMaps (B : RegularChart i c) (m : ChartModels.LocalComparison S B ρ) where
  hom : HomOn PM PJ B.U.1
  inv : HomOn PJ PM B.U.1
  inv_hom (V : Over B.U.1) (s : Γ(PM, V.left)) : inv.val.apply V (hom.val.apply V s) = s
  hom_inv (V : Over B.U.1) (t : Γ(PJ, V.left)) : hom.val.apply V (inv.val.apply V t) = t
  wedgeDual : HomOn (exteriorPower (conormal i) c) (unit Z) (i ⁻¹ᵁ B.U.1)
  wedgeDual_value :
    wedgeDual.val.apply (Over.mk (𝟙 (i ⁻¹ᵁ B.U.1))) (conormalWedge B) = (1 : Γ(Z, i ⁻¹ᵁ B.U.1))
  quotient_value (t : Γ(N, B.U.1)) :
    hom.val.apply (Over.mk (𝟙 B.U.1)) (chartQuotientSection G B m t) =
    tensorSection ((Scheme.Modules.pullback i).obj N) (dual (exteriorPower (conormal i) c))
      (i ⁻¹ᵁ B.U.1) (pullSection i N B.U.1 t) ((homToSheaf _ _).app (op (i ⁻¹ᵁ B.U.1)) wedgeDual)

private theorem chartDeterminantMaps_exists [(determinantLine i p n c).IsQuasicoherent] (B : RegularChart i c)
    (m : ChartModels.LocalComparison S B ρ) :
    Nonempty (ChartDeterminantMaps G B m) := by
  obtain ⟨b, w, hw, hv⟩ := ChartModels.closedWedgeDualFrame_exists B
  letI := isQuasicoherent_affine_restrict_pushforward i B.U J
  let q := ChartModels.quotientModel G B m.augmentation m.resolution m.signed m.top
  let u := chartDeterminantQuotient B m.signed.coefficientIso b
  let e := q.symm ≪≫ u
  obtain ⟨a, g, hag, hga, ht⟩ := exists_homOn_of_chartIso B.U e
  refine ⟨⟨a, g, hag, hga, w, hv, fun t => ?_⟩⟩
  let s := tilde.toOpen (coefficientQuotient (ChartModels.presentation B) N) ⊤
    ((RingHom.ker (i.app B.U.1).hom • (⊤ : Submodule (chartRing B) Γ(N, B.U.1))).mkQ t)
  have he : (e.hom.app ⊤) (q.hom.app ⊤ s) = u.hom.app ⊤ s := by
    exact congrArg (fun f => f.app ⊤ s) (q.hom_inv_id_assoc u.hom)
  let d (l : Γ(dual (exteriorPower (conormal i) c), i ⁻¹ᵁ B.U.1)) : Γ(PJ, B.U.1) :=
    tensorSection ((Scheme.Modules.pullback i).obj N) (dual (exteriorPower (conormal i) c))
      (i ⁻¹ᵁ B.U.1) (pullSection i N B.U.1 t) l
  have hd := chartDeterminantQuotient_mk B m.signed.coefficientIso b t (m.signed.coefficient_formula t)
  exact (ht (q.hom.app ⊤ s)).trans
    ((congrArg ((chartSections B.U PJ).hom) he).trans (hd.trans (congrArg d hw.symm)))

open _root_.AdvCommAlg.Koszul (redundant_lift listForm_apply listForm_basis)
open ChartModels (chartOfList generatorMatrix quotientSection_compare)

private theorem conormalWedge_generatorMap {Z P : Scheme.{u}} {i : Z ⟶ P} [IsClosedImmersion i]
    {U : P.affineOpens} {c : ℕ}
    (x y : List Γ(P, U.1)) (hx : x.length = c) (hy : y.length = c)
    (hxI : Ideal.ofList x = RingHom.ker (i.app U.1).hom)
    (hyI : Ideal.ofList y = RingHom.ker (i.app U.1).hom)
    (hxR : RingTheory.Sequence.IsRegular Γ(P, U.1) x)
    (hyR : RingTheory.Sequence.IsRegular Γ(P, U.1) y)
    (a : (Fin x.length → Γ(P, U.1)) →ₗ[Γ(P, U.1)] (Fin y.length → Γ(P, U.1)))
    (ha : (listForm y).comp a = listForm x) :
    conormalWedge (chartOfList U x hx hxI hxR) =
      (i.app U.1) (generatorMatrix (U := U) x y hx hy a).det •
        conormalWedge (chartOfList U y hy hyI hyR) := by
  let R := Γ(P, U.1)
  let a₀ := generatorMatrix (U := U) x y hx hy a
  let a₁ : Matrix (Fin c) (Fin c) R :=
    Matrix.reindex (Fin.castOrderIso hx).toEquiv (Fin.castOrderIso hx).toEquiv a₀
  have det_eq : a₁.det = a₀.det := Matrix.det_reindex_self _ _
  have hmatrix (j : Fin c) : x.get (Fin.cast hx.symm j) =
      ∑ k : Fin c, a₁ k j * y.get (Fin.cast hy.symm k) := by
    have hgen := LinearMap.congr_fun ha (Pi.single (Fin.cast hx.symm j) 1)
    change listForm y (a (Pi.single (Fin.cast hx.symm j) 1)) =
      listForm x (Pi.single (Fin.cast hx.symm j) 1) at hgen
    have hxj := listForm_basis x (Fin.cast hx.symm j)
    rw [Pi.basisFun_apply] at hxj
    rw [listForm_apply, hxj] at hgen
    refine hgen.symm.trans ?_
    apply Fintype.sum_equiv (Fin.castOrderIso hy).toEquiv
    intro k
    congr 1
  have hw := conormalWedge_matrix i U x y hx hy hxI hyI hxR hyR a₁ hmatrix
  exact hw.trans (congrArg (fun d : R => (i.app U.1) d •
    conormalWedge (chartOfList U y hy hyI hyR)) det_eq)

/-- Two maps induce the same value at each section of their common domain. -/
private def SectionMapsAgree {Source Target : Type*} (a b : Source → Target) : Prop :=
  ∀ s, a s = b s

/-- Agreement on a surjective family of numerator classes implies agreement on all sections. -/
private theorem eq_of_numeratorAgreement {R T : Type*} [SMul R T] {Source Target : Type*}
    (d : R) (q q' : T → Source) (h : Function.Surjective q') (a a' : Source → Target)
    (v v' : T → Target) (hq : ∀ t : T, q (d • t) = q' t)
    (ha : ∀ t : T, a (q t) = v t) (ha' : ∀ t : T, a' (q' t) = v' t)
    (hv : ∀ t : T, v (d • t) = v' t) :
    SectionMapsAgree a a' := by
  intro s
  obtain ⟨t, rfl⟩ := h s
  exact (congrArg a (hq t).symm).trans ((ha (d • t)).trans ((hv t).trans (ha' t).symm))

private abbrev normalizedDeterminantValue {Z P T : Scheme.{u}} {i : Z ⟶ P}
    {p : P ⟶ T} {n : ℕ} (U : P.Opens) (W : Z.Modules)
    (e : HomOn W (unit Z) (i ⁻¹ᵁ U)) (t : Γ(ωP p n, U)) :
    Γ(tensor ((Scheme.Modules.pullback i).obj (ωP p n)) (dual W), i ⁻¹ᵁ U) :=
  tensorSection ((Scheme.Modules.pullback i).obj (ωP p n)) (dual W) (i ⁻¹ᵁ U)
    (pullSection i (ωP p n) U t) ((homToSheaf _ _).app (op (i ⁻¹ᵁ U)) e)

private theorem chartQuotientSection_chartOfList_compare (U : P.affineOpens)
    (x y : List Γ(P, U.1)) (hx : x.length = c) (hy : y.length = c)
    (hxI : Ideal.ofList x = RingHom.ker (i.app U.1).hom)
    (hyI : Ideal.ofList y = RingHom.ker (i.app U.1).hom)
    (hxR : RingTheory.Sequence.IsRegular Γ(P, U.1) x)
    (hyR : RingTheory.Sequence.IsRegular Γ(P, U.1) y)
    (m : ChartModels.LocalComparison S (chartOfList U x hx hxI hxR) ρ)
    (m' : ChartModels.LocalComparison S (chartOfList U y hy hyI hyR) ρ)
    (a : (Fin x.length → Γ(P, U.1)) →ₗ[Γ(P, U.1)] (Fin y.length → Γ(P, U.1)))
    (ha : (listForm y).comp a = listForm x) :
    SectionMapsAgree
      (fun t => chartQuotientSection G (chartOfList U x hx hxI hxR) m
        ((generatorMatrix (U := U) x y hx hy a).det • t))
      (chartQuotientSection G (chartOfList U y hy hyI hyR) m') :=
  quotientSection_compare G m.resolution m'.resolution m.signed m'.signed
    m.top m'.top c hx hy a ha

private theorem determinantValues_generatorMap (U : P.affineOpens)
    (x y : List Γ(P, U.1)) (hx : x.length = c) (hy : y.length = c)
    (hxI : Ideal.ofList x = RingHom.ker (i.app U.1).hom)
    (hyI : Ideal.ofList y = RingHom.ker (i.app U.1).hom)
    (hxR : RingTheory.Sequence.IsRegular Γ(P, U.1) x)
    (hyR : RingTheory.Sequence.IsRegular Γ(P, U.1) y)
    (a : (Fin x.length → Γ(P, U.1)) →ₗ[Γ(P, U.1)] (Fin y.length → Γ(P, U.1)))
    (ha : (listForm y).comp a = listForm x)
    (w w' : HomOn (exteriorPower (conormal i) c) (unit Z) (i ⁻¹ᵁ U.1))
    (hw : w.val.apply (Over.mk (𝟙 (i ⁻¹ᵁ U.1))) (conormalWedge (chartOfList U x hx hxI hxR)) = (1 : Γ(Z, i ⁻¹ᵁ U.1)))
    (hw' : w'.val.apply (Over.mk (𝟙 (i ⁻¹ᵁ U.1))) (conormalWedge (chartOfList U y hy hyI hyR)) = (1 : Γ(Z, i ⁻¹ᵁ U.1))) :
    SectionMapsAgree
      (fun t => normalizedDeterminantValue (p := p) (n := n) U.1 _ w
        ((generatorMatrix (U := U) x y hx hy a).det • t))
      (normalizedDeterminantValue (p := p) (n := n) U.1 _ w') := by
  let B : RegularChart i c := chartOfList U x hx hxI hxR
  let B' : RegularChart i c := chartOfList U y hy hyI hyR
  let d := (generatorMatrix (U := U) x y hx hy a).det
  have hcon : conormalWedge B = (i.app U.1) d • conormalWedge B' :=
    conormalWedge_generatorMap (U := U) (i := i) (c := c) x y hx hy hxI hyI hxR hyR a ha
  obtain ⟨b, hb⟩ := ChartModels.closedWedgeFrame_exists B'
  exact determinantTensor_cancel (i := i) (p := p) (n := n) U.1
    (exteriorPower (conormal i) c) d (conormalWedge B) (conormalWedge B') b hb w w' hw hw' hcon

private theorem chartMaps_sameAffine_onLists (U : P.affineOpens)
    (x y : List Γ(P, U.1)) (hx : x.length = c) (hy : y.length = c)
    (hxI : Ideal.ofList x = RingHom.ker (i.app U.1).hom)
    (hyI : Ideal.ofList y = RingHom.ker (i.app U.1).hom)
    (hxR : RingTheory.Sequence.IsRegular Γ(P, U.1) x)
    (hyR : RingTheory.Sequence.IsRegular Γ(P, U.1) y)
    (m : ChartModels.LocalComparison S (chartOfList U x hx hxI hxR) ρ)
    (m' : ChartModels.LocalComparison S (chartOfList U y hy hyI hyR) ρ)
    (e : ChartDeterminantMaps G (chartOfList U x hx hxI hxR) m)
    (e' : ChartDeterminantMaps G (chartOfList U y hy hyI hyR) m') :
    SectionMapsAgree (e.hom.val.apply (Over.mk (𝟙 U.1)))
      (e'.hom.val.apply (Over.mk (𝟙 U.1))) := by
  let B : RegularChart i c := chartOfList U x hx hxI hxR
  let B' : RegularChart i c := chartOfList U y hy hyI hyR
  obtain ⟨a, ha⟩ := redundant_lift y x (fun r hr ↦ by
    change r ∈ Ideal.ofList y
    rw [← hxI.trans hyI.symm]
    exact Ideal.subset_span hr)
  let d := (generatorMatrix (U := U) x y hx hy a).det
  have hq := chartQuotientSection_chartOfList_compare G U x y hx hy hxI hyI hxR hyR m m' a ha
  have hv := determinantValues_generatorMap (p := p) (n := n) U x y hx hy hxI hyI hxR hyR a ha
    e.wedgeDual e'.wedgeDual e.wedgeDual_value e'.wedgeDual_value
  exact eq_of_numeratorAgreement d (chartQuotientSection G B m) (chartQuotientSection G B' m')
    (chartQuotientSection_surjective G B' m')
    (e.hom.val.apply (Over.mk (𝟙 U.1))) (e'.hom.val.apply (Over.mk (𝟙 U.1)))
    (normalizedDeterminantValue (p := p) (n := n) U.1 _ e.wedgeDual)
    (normalizedDeterminantValue (p := p) (n := n) U.1 _ e'.wedgeDual)
    hq e.quotient_value e'.quotient_value hv

private theorem chartMaps_sameAffine (B B' : RegularChart i c) (h : B.U = B'.U)
    (m : ChartModels.LocalComparison S B ρ) (m' : ChartModels.LocalComparison S B' ρ)
    (e : ChartDeterminantMaps G B m) (e' : ChartDeterminantMaps G B' m') :
    ∀ (s : Γ(PM, B.U.1)),
      e.hom.val.apply (Over.mk (𝟙 B.U.1)) s =
        e'.hom.val.apply (Over.mk (homOfLE (show B.U.1 ≤ B'.U.1 from h.le))) s := by
  obtain ⟨U, x, hx, hxI, hxR⟩ := B
  obtain ⟨U', y, hy, hyI, hyR⟩ := B'
  change U = U' at h
  subst U'
  intro s
  have hh : homOfLE (le_refl (U.1)) = 𝟙 U.1 := Subsingleton.elim _ _
  change e.hom.val.apply (Over.mk (𝟙 U.1)) s =
      e'.hom.val.apply (Over.mk (homOfLE (le_refl U.1))) s
  rw [hh]
  exact chartMaps_sameAffine_onLists G U x y hx hy hxI hyI hxR hyR m m' e e' s

/-- If the normalized chart maps agree on overlaps, their descent is the
desired degree-c comparison, and the restriction on each chart remains the
normalized Koszul quotient map. -/
private theorem exists_normalizedQuotient
    (cover : ∀ z : Z, ∃ B : RegularChart i c, i z ∈ B.U.1)
    (m : ∀ B : RegularChart i c, ChartModels.LocalComparison S B ρ)
    (maps : ∀ B : RegularChart i c, ChartDeterminantMaps G B (m B))
    (agree : ∀ B B' : RegularChart i c, ∀ (V : P.Opens) (h : V ≤ B.U.1) (h' : V ≤ B'.U.1)
      (s : Γ(PM, V)),
      (maps B).hom.val.apply (Over.mk (homOfLE h)) s =
        (maps B').hom.val.apply (Over.mk (homOfLE h')) s) :
    ∃ e : M ≅ J, ∀ B : RegularChart i c, Nonempty (ChartPurity B F G ρ e) := by
  obtain ⟨k, hk⟩ := gluePushedModules i (fun B : RegularChart i c => B.U.1) cover
    (fun B => (maps B).hom) (fun B => (maps B).inv)
    (fun B => (maps B).inv_hom) (fun B => (maps B).hom_inv) agree
  obtain ⟨e, he⟩ := descendClosedPushIso A k
  refine ⟨e, fun B => ⟨ChartModels.purityOfQuotient G B (m B) e
    (maps B).wedgeDual (maps B).wedgeDual_value (fun t => ?_)⟩⟩
  let q := ChartModels.quotientModel G B (m B).augmentation (m B).resolution (m B).signed (m B).top
  let s := tilde.toOpen (coefficientQuotient (ChartModels.presentation B) N) ⊤
    ((RingHom.ker (i.app B.U.1).hom • (⊤ : Submodule (chartRing B) Γ(N, B.U.1))).mkQ t)
  have hh := congrArg Iso.hom he
  have hc : (chartSections B.U PJ).hom
      (((chartRestriction B).map k.hom).app ⊤ (q.hom.app ⊤ s)) =
      k.hom.app B.U.1 ((chartSections B.U PM).hom (q.hom.app ⊤ s)) :=
    chartSections_map B.U k.hom (q.hom.app ⊤ s)
  calc
    _ = k.hom.app B.U.1 ((chartSections B.U PM).hom (q.hom.app ⊤ s)) := by
      have h₁ : (push i).map e.hom = k.hom := hh
      let ev (f : PM ⟶ PJ) : Γ(PJ, B.U.1) := (chartSections B.U PJ).hom
        (((chartRestriction B).map f).app ⊤ (q.hom.app ⊤ s))
      exact (congrArg ev h₁).trans hc
    _ = _ := (hk B B.U.1 le_rfl _).trans ((maps B).quotient_value t)

open private restrict_wedge dualSectionsEquiv dualSectionsEquiv_apply dualSectionsEquiv_restrict
  evaluateDual from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DeterminantExactSequence

open private pullSection_restrict from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.TopExteriorPullback

private theorem conormalWedge_restrict (B B' : RegularChart i c) (h : B'.U ≤ B.U)
    (hl : B'.generators = B.generators.map (sectionRestriction h).hom) :
    (exteriorPower (conormal i) c).presheaf.map
      ((Opens.map i.base).map (homOfLE h : B'.U.1 ⟶ B.U.1)).op (conormalWedge B) =
      conormalWedge B' := by
  let j : B'.U.1 ⟶ B.U.1 := homOfLE h
  let k := (Opens.map i.base).map j
  let v (l : Fin c) := conormalSection i B.U.1 (ChartModels.chartGenerator B l)
  refine (restrict_wedge («M» := conormal i) k c v).trans ?_
  exact congrArg (exteriorProduct (conormal i) c (i ⁻¹ᵁ B'.U.1)) (by
    funext l
    apply conormalSection_restrict i j
    change B'.generators.get (Fin.cast B'.length_eq.symm l) =
      sectionRestriction h (B.generators.get (Fin.cast B.length_eq.symm l))
    simp only [List.get_eq_getElem]
    have he := List.getElem_map (sectionRestriction h).hom (l := B.generators) (i := l.val)
      (h := by simpa only [List.length_map, B.length_eq] using l.isLt)
    exact (List.getElem_of_eq hl (i := l.val) (by simpa only [B'.length_eq] using l.isLt)).trans he)

private theorem determinantSection_restrict (B B' : RegularChart i c) (h : B'.U ≤ B.U)
    (hl : B'.generators = B.generators.map (sectionRestriction h).hom)
    (a : HomOn (exteriorPower (conormal i) c) (unit Z) (i ⁻¹ᵁ B.U.1))
    (a' : HomOn (exteriorPower (conormal i) c) (unit Z) (i ⁻¹ᵁ B'.U.1))
    (ha : a.val.apply (Over.mk (𝟙 _)) (conormalWedge B) = (1 : Γ(Z, i ⁻¹ᵁ B.U.1)))
    (ha' : a'.val.apply (Over.mk (𝟙 _)) (conormalWedge B') = (1 : Γ(Z, i ⁻¹ᵁ B'.U.1)))
    (t : Γ(N, B.U.1)) :
    (PJ).presheaf.map (homOfLE h : B'.U.1 ⟶ B.U.1).op
      (tensorSection ((Scheme.Modules.pullback i).obj N) (dual (exteriorPower (conormal i) c))
        (i ⁻¹ᵁ B.U.1) (pullSection i N B.U.1 t) ((homToSheaf _ _).app (op _) a)) =
    tensorSection ((Scheme.Modules.pullback i).obj N) (dual (exteriorPower (conormal i) c))
      (i ⁻¹ᵁ B'.U.1) (pullSection i N B'.U.1 ((N).presheaf.map (homOfLE h).op t))
      ((homToSheaf _ _).app (op _) a') := by
  let j : B'.U.1 ⟶ B.U.1 := homOfLE h
  let k := (Opens.map i.base).map j
  let W := exteriorPower (conormal i) c
  let l := (homToSheaf W (unit Z)).app (op (i ⁻¹ᵁ B.U.1)) a
  let l' := (homToSheaf W (unit Z)).app (op (i ⁻¹ᵁ B'.U.1)) a'
  obtain ⟨b, hb⟩ := ChartModels.closedWedgeFrame_exists B
  obtain ⟨b', hb'⟩ := ChartModels.closedWedgeFrame_exists B'
  have hl' : (dual W).val.map k.op l = l' := by
    apply (dualSectionsEquiv b').injective
    apply (b'.basis (Over.mk (𝟙 (i ⁻¹ᵁ B'.U.1)))).ext
    intro v
    obtain rfl : v = 0 := Subsingleton.elim v 0
    rw [hb', ← conormalWedge_restrict B B' h hl]
    change dualSectionsEquiv b' ((dual W).val.map k.op l) (W.val.map k.op (conormalWedge B)) =
      dualSectionsEquiv b' l' (W.val.map k.op (conormalWedge B))
    rw [dualSectionsEquiv_restrict k b]
    have hw : W.val.map k.op (conormalWedge B) = conormalWedge B' :=
      conormalWedge_restrict B B' h hl
    rw [hw]
    dsimp only [l, l']
    rw [dualSectionsEquiv_apply, dualSectionsEquiv_apply]
    change Z.presheaf.map k.op (a.val.apply (Over.mk (𝟙 _)) (conormalWedge B)) = _
    rw [ha]
    exact (map_one (Z.presheaf.map k.op).hom).trans ha'.symm
  let P₀ := (Scheme.Modules.pullback i).obj N
  have hrs := @SchemeFoundations.LineBundles.restrictSection_tensorSection Z P₀ (dual W) _ _
    k (pullSection i N B.U.1 t) l
  refine hrs.trans ?_
  exact congrArg₂ (tensorSection P₀ (dual W) (i ⁻¹ᵁ B'.U.1))
    (pullSection_restrict i N j t) hl'



private theorem chartMaps_restrict
    (B B' : RegularChart i c) (h : B'.U ≤ B.U)
    (hl : B'.generators = B.generators.map (sectionRestriction h).hom)
    (m : ChartModels.LocalComparison S B ρ) (m' : ChartModels.LocalComparison S B' ρ)
    (maps : ChartDeterminantMaps G B m) (maps' : ChartDeterminantMaps G B' m')
    (hq : ∀ t : Γ(N, B.U.1),
      (PM).presheaf.map (homOfLE h).op (chartQuotientSection G B m t) =
        chartQuotientSection G B' m' ((N).presheaf.map (homOfLE h).op t))
    (s : Γ(PM, B'.U.1)) :
    maps.hom.val.apply (Over.mk (homOfLE h)) s =
      maps'.hom.val.apply (Over.mk (𝟙 B'.U.1)) s := by
  let q := ChartModels.quotientModel G B m.augmentation m.resolution m.signed m.top
  let num (t : Γ(N, B.U.1)) : coefficientQuotient (ChartModels.presentation B) N :=
    Submodule.Quotient.mk t
  have hnum : Function.Surjective num := Submodule.Quotient.mk_surjective _
  apply chartHom_restrict_of_numerators h q num hnum maps.hom maps'.hom _ s
  intro t
  let j : B'.U.1 ⟶ B.U.1 := homOfLE h
  let restrictTarget (s : Γ(PJ, B.U.1)) := (PJ).presheaf.map j.op s
  let evaluateTarget (s : Γ(PM, B'.U.1)) := maps'.hom.val.apply (Over.mk (𝟙 B'.U.1)) s
  let t' := (N).presheaf.map j.op t
  exact (congrArg restrictTarget (maps.quotient_value t)).trans <|
    (determinantSection_restrict B B' h hl maps.wedgeDual maps'.wedgeDual
      maps.wedgeDual_value maps'.wedgeDual_value t).trans <|
    (maps'.quotient_value t').symm.trans (congrArg evaluateTarget (hq t).symm)

private theorem chartMaps_agree_of_affine
    (m : ∀ B : RegularChart i c, ChartModels.LocalComparison S B ρ)
    (maps : ∀ B : RegularChart i c, ChartDeterminantMaps G B (m B))
    (agree : ∀ B B' : RegularChart i c, ∀ (V : P.affineOpens) (h : V ≤ B.U) (h' : V ≤ B'.U),
      (∃ z : Z, i z ∈ V.1) → ∀ s : Γ(PM, V.1),
      (maps B).hom.val.apply (Over.mk (homOfLE h)) s =
        (maps B').hom.val.apply (Over.mk (homOfLE h')) s)
    (B B' : RegularChart i c) (V : P.Opens) (h : V ≤ B.U.1) (h' : V ≤ B'.U.1)
    (s : Γ(PM, V)) :
    (maps B).hom.val.apply (Over.mk (homOfLE h)) s =
      (maps B').hom.val.apply (Over.mk (homOfLE h')) s := by
  classical
  have affine (x : V) : ∃ W : P.affineOpens, x.val ∈ W.1 ∧ W.1 ≤ V := by
    obtain ⟨_, ⟨W, hW, rfl⟩, hx, hWV⟩ :=
      P.isBasis_affineOpens.exists_subset_of_mem_open x.property V.isOpen
    exact ⟨⟨W, hW⟩, hx, hWV⟩
  let W (x : V) : P.Opens := if x.val ∈ Set.range i then (affine x).choose.1
    else V ⊓ closedComplement i
  have hW (x : V) : W x ≤ V := by
    by_cases hx : x.val ∈ Set.range i
    · simpa only [W, ite_eq_left hx] using (affine x).choose_spec.2
    · simpa only [W, ite_eq_right hx] using inf_le_left
  have hmem (x : V) : x.val ∈ W x := by
    by_cases hx : x.val ∈ Set.range i
    · simpa only [W, ite_eq_left hx] using (affine x).choose_spec.1
    · simpa only [W, ite_eq_right hx] using (show x.val ∈ V ⊓ closedComplement i from ⟨x.property, hx⟩)
  let j (x : V) : W x ⟶ V := homOfLE (hW x)
  have hcov : V ≤ ⨆ x, W x := fun x hx => (le_iSup W ⟨x, hx⟩) (hmem ⟨x, hx⟩)
  apply TopCat.Sheaf.eq_of_locally_eq' ((SheafOfModules.toSheaf P.ringCatSheaf).obj PJ)
    W V j hcov
  intro x
  by_cases hx : x.val ∈ Set.range i
  · let U := (affine x).choose
    have ex : W x = U.1 := ite_eq_left hx
    have hxU : x.val ∈ U.1 := (affine x).choose_spec.1
    obtain ⟨z, hz⟩ := hx
    have nat (B₀ : RegularChart i c) (k : V ⟶ B₀.U.1) :=
      NatTrans.naturality_apply (maps B₀).hom.val
        (Over.homMk (j x) : Over.mk (j x ≫ k) ⟶ Over.mk k).op s
    change (PJ).presheaf.map (j x).op ((maps B).hom.val.apply (Over.mk (homOfLE h)) s) =
      (PJ).presheaf.map (j x).op ((maps B').hom.val.apply (Over.mk (homOfLE h')) s)
    erw [← nat B (homOfLE h), ← nat B' (homOfLE h')]
    have aux (W₀ : P.Opens) (e : W₀ = U.1) (k : W₀ ⟶ V) :
        (maps B).hom.val.apply (Over.mk (k ≫ homOfLE h)) ((PM).presheaf.map k.op s) =
          (maps B').hom.val.apply (Over.mk (k ≫ homOfLE h')) ((PM).presheaf.map k.op s) := by
      subst W₀
      exact agree B B' U ((leOfHom k).trans h) ((leOfHom k).trans h')
        ⟨z, hz ▸ hxU⟩ ((PM).presheaf.map k.op s)
    exact aux _ ex (j x)
  · have hC : W x ≤ closedComplement i := by
      simpa only [W, ite_eq_right hx] using inf_le_right
    exact (pushSections_subsingleton i J (W x) hC).elim _ _


open private restrictedPresentation from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineKoszulAugmentationRestriction

private abbrev refineChart (B : RegularChart i c) (V : P.affineOpens)
    (h : V ≤ B.U) (hne : Nonempty (i ⁻¹ᵁ V.1)) : RegularChart i c :=
  let D := restrictedPresentation h hne (ChartModels.presentation B)
  ⟨V, D.generators, (List.length_map _).trans B.length_eq, D.ideal_eq, D.regular⟩

section RefinedQuotientSections

set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
set_option maxRecDepth 1700

open SchemeFoundations.SignedHomOpenRestrictionComposition (exactRestriction)
open _root_.AdvCommAlg.Koszul.SelfDuality (orientation)
open _root_.AdvCommAlg.Koszul
open Specs.SchemeFoundations.AffineRegularImmersionKoszulModel
  (Presentation Augmentation SignedComparison koszul signedDual closedUnit singleZero
    chart restrict topTerm TopQuotient algebraicDual)
open Specs.SchemeFoundations.AffineKoszulAugmentationRestriction
open Specs.SchemeFoundations.SignedHomOpenRestrictionComposition (cohomologyIso)
open HomologicalComplex
open private restrictGlobal_natural composedRestriction_section
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineKoszulAugmentationRestriction

private def topWedgeAt {R : Type u} [CommRing R] (l : List R) (q : ℕ) (hq : l.length = q) :
    ⋀[R]^q (Fin l.length → R) :=
  exteriorPower.ιMulti R q (fun j => (Pi.basisFun R (Fin l.length)) (Fin.cast hq.symm j))

private theorem topWedgeAt_rfl {R : Type u} [CommRing R] (l : List R) :
    topWedgeAt l l.length rfl = (orientation l).symm 1 := by
  rw [orientation_wedge]
  rfl

private theorem refinedOrderedWedge_apply_at {X Z : Scheme.{u}} {i : Z ⟶ X}
    {U V : X.affineOpens} (h : V ≤ U) {B : Presentation i U} {D : Presentation i V}
    (hy : D.generators = B.generators.map (sectionRestriction h).hom)
    (E : (restrictionComplex h).obj (koszul B) ≅ koszul D)
    {q : ℕ} (hB : B.generators.length = q) (hD : D.generators.length = q)
    (he : ∀ r : Γ(X, U.1),
      (E.hom.f (-(B.generators.length : ℤ)) ≫ (degree D B.generators.length).hom).app ⊤
        (restrictGlobal h _ ((degree B B.generators.length).inv.app ⊤
          (tilde.toOpen ((listComplex B.generators).X B.generators.length) ⊤
            (r • orderedWedge B.generators)))) =
          tilde.toOpen ((listComplex D.generators).X B.generators.length) ⊤
            (sectionRestriction h r • refinedOrderedWedge h hy)) :
    (refinementTopSource h E q).hom.app ⊤
      (restrictGlobal h _ (tilde.toOpen _ ⊤ (topWedgeAt B.generators q hB))) =
        tilde.toOpen _ ⊤ (topWedgeAt D.generators q hD) := by
  cases hB
  exact refinedOrderedWedge_apply h hy E he

private theorem signedTopSection_for_value_core {X Y : Scheme.{u}} {j : Y ⟶ X}
    {U : X.affineOpens} {H : InternalMaps.{u}} {S : SignedModel H} {K : X.Modules}
    (B : Presentation j U) (m : SignedComparison S B K) (q : ℕ)
    (hq : B.generators.length = q) (t : Γ(K, U.1)) :
    ∃ (x : Γ((signedDual S B K).X (q : ℤ), ⊤))
      (a : HomOn (tilde ((listComplex B.generators).X q)) ((restrict U).obj K) ⊤),
      (refinementTopProjection S B K q).hom.app ⊤ x =
        (homToSheaf _ _).app (op ⊤) a ∧
      (chartSections U K).hom (a.val.apply (Over.mk (𝟙 (⊤ : (chart U).Opens)))
        (tilde.toOpen _ ⊤ (topWedgeAt B.generators q hq))) = t := by
  subst q
  let f := (orientation B.generators).toLinearMap.smulRight t
  let x := ((topTerm B K).inv ≫ m.iso.hom.f (B.generators.length : ℤ)).app ⊤
    (tilde.toOpen _ ⊤ f)
  obtain ⟨a, ha, hfa⟩ := m.top_formula f
  refine ⟨x, a, ha, ?_⟩
  rw [topWedgeAt_rfl, hfa, m.coefficient_formula]
  simp [f]

private theorem signedTopSection_for_value (B : RegularChart i c)
    (m : ChartModels.LocalComparison S B ρ) (t : Γ(N, B.U.1)) :
    ∃ (x : Γ((chartDual S B N).X (c : ℤ), ⊤))
      (a : HomOn (tilde ((listComplex B.generators).X c)) ((chartRestriction B).obj N) ⊤),
      (refinementTopProjection S (ChartModels.presentation B) N c).hom.app ⊤ x =
        (homToSheaf _ _).app (op ⊤) a ∧
      (chartSections B.U N).hom (a.val.apply (Over.mk (𝟙 (⊤ : (chartScheme B).Opens)))
        (tilde.toOpen _ ⊤ (topWedgeAt B.generators c B.length_eq))) = t := by
  exact signedTopSection_for_value_core (ChartModels.presentation B) m.signed c B.length_eq t

private theorem signedClass_eval_at_core {X Y : Scheme.{u}} {j : Y ⟶ X}
    {U : X.affineOpens} {H : InternalMaps.{u}} {S : SignedModel H} {K : X.Modules}
    {Q : (chart U).Modules} (B : Presentation j U) (m : SignedComparison S B K)
    (w : TopQuotient B K) (q : ℕ) (hq : B.generators.length = q)
    (z : IsZero ((signedDual S B K).X ((q : ℤ) + 1)))
    (e : (signedDual S B K).homology (q : ℤ) ≅ Q)
    (x : Γ((signedDual S B K).X (q : ℤ), ⊤))
    (a : HomOn (tilde ((listComplex B.generators).X q)) ((restrict U).obj K) ⊤)
    (ha : (refinementTopProjection S B K q).hom.app ⊤ x = (homToSheaf _ _).app (op ⊤) a) :
    let wq := ChartModels.gradedAlgebraicQuotient B K w q hq
    (topClass (q : ℤ) z ≫ e.hom).app ⊤ x =
      ((wq.symm ≪≫ HomologicalComplex.homologyMapIso m.iso (q : ℤ) ≪≫ e).hom).app ⊤
        (tilde.toOpen (coefficientQuotient B K) ⊤
          ((RingHom.ker (j.app U.1).hom • (⊤ : Submodule Γ(X, U.1) Γ(K, U.1))).mkQ
            ((chartSections U K).hom (a.val.apply (Over.mk (𝟙 (⊤ : (chart U).Opens)))
              (tilde.toOpen _ ⊤ (topWedgeAt B.generators q hq)))))) := by
  subst q
  rw [topWedgeAt_rfl]
  exact ChartModels.signedTopClass_eval_comp B m w e x a ha

private def chartTopCohomologyMap (B : RegularChart i c) (m : ChartModels.LocalComparison S B ρ) :
    (chartDual S B N).X (c : ℤ) ⟶ (chartRestriction B).obj PM :=
  topClass (c : ℤ) (ChartModels.signedNextZero B m) ≫ (ChartModels.signedCohomologyToPush G B m).hom

private theorem signedClass_eval_at (B : RegularChart i c) (m : ChartModels.LocalComparison S B ρ)
    (x : Γ((chartDual S B N).X (c : ℤ), ⊤))
    (a : HomOn (tilde ((listComplex B.generators).X c)) ((chartRestriction B).obj N) ⊤)
    (ha : (refinementTopProjection S (ChartModels.presentation B) N c).hom.app ⊤ x =
      (homToSheaf _ _).app (op ⊤) a) :
    (chartSections B.U PM).hom ((chartTopCohomologyMap G B m).app ⊤ x) =
    chartQuotientSection G B m ((chartSections B.U N).hom
      (a.val.apply (Over.mk (𝟙 (⊤ : (chartScheme B).Opens)))
        (tilde.toOpen _ ⊤ (topWedgeAt B.generators c B.length_eq)))) := by
  exact congrArg (chartSections B.U PM).hom
    (signedClass_eval_at_core (ChartModels.presentation B) m.signed m.top c B.length_eq
      (ChartModels.signedNextZero B m) (ChartModels.signedCohomologyToPush G B m) x a ha)

private theorem chartTopCohomology_restrict {B B' : RegularChart i c} (h : B'.U ≤ B.U)
    (m : ChartModels.LocalComparison S B ρ) (m' : ChartModels.LocalComparison S B' ρ)
    (E : (restrictionComplex h).obj (koszul (ChartModels.presentation B)) ≅
      koszul (ChartModels.presentation B'))
    (ha : E.hom ≫ m'.augmentation.map =
      (restrictionComplex h).map m.augmentation.map ≫ (restrictedAugmentationTarget (i := i) h).hom) :
    (refinementSigned h (S := S) («N» := N) E).hom.f (c : ℤ) ≫ chartTopCohomologyMap G B' m' =
      (restriction h).map (chartTopCohomologyMap G B m) ≫ (composedRestriction h).hom.app PM := by
  letI := exactRestriction (inclusion h)
  let R := restriction h
  letI : R.Additive :=
    Specs.SchemeFoundations.SignedHomOpenRestrictionComposition.moduleRestrictionAdditive (inclusion h)
  let e := refinementSigned h (S := S) («N» := N) E
  let z := ChartModels.signedNextZero B m
  let z' := ChartModels.signedNextZero B' m'
  let k := (ChartModels.signedCohomologyToPush G B m).hom
  let k' := (ChartModels.signedCohomologyToPush G B' m').hom
  have hz : IsZero (((restrictionComplex h).obj (chartDual S B N)).X ((c : ℤ) + 1)) :=
    R.map_isZero z
  exact compareTopClassUnderFunctor R e.hom (c : ℤ) z z' k k' ((composedRestriction h).hom.app PM)
    (ChartModels.topClass_naturality e.hom (c : ℤ) hz z')
    (topClass_mapExact R (chartDual S B N) (c : ℤ) z)
    (chartCohomology_refinement G h m.resolution m'.resolution E (c : ℤ) ha)

private theorem restrictedNumeratorRepresentative {B B' : RegularChart i c} (h : B'.U ≤ B.U)
    (m : ChartModels.LocalComparison S B ρ) (m' : ChartModels.LocalComparison S B' ρ)
    (e : (restrictionComplex h).obj (koszul (ChartModels.presentation B)) ≅
      koszul (ChartModels.presentation B'))
    (hwedge : (refinementTopSource h e c).hom.app ⊤
      (restrictGlobal h _ (tilde.toOpen _ ⊤ (topWedgeAt B.generators c B.length_eq))) =
      tilde.toOpen _ ⊤ (topWedgeAt B'.generators c B'.length_eq)) (t : Γ(N, B.U.1)) :
    ∃ x : Γ((chartDual S B N).X (c : ℤ), ⊤),
      let y := (refinementSigned h (S := S) («N» := N) e).hom.f (c : ℤ) |>.app ⊤
        (restrictGlobal h _ x)
      (chartSections B.U PM).hom ((chartTopCohomologyMap G B m).app ⊤ x) =
        chartQuotientSection G B m t ∧
      (chartSections B'.U PM).hom ((chartTopCohomologyMap G B' m').app ⊤ y) =
        chartQuotientSection G B' m' ((N).presheaf.map (homOfLE h : B'.U.1 ⟶ B.U.1).op t) := by
  obtain ⟨x, a, ha, hta⟩ := signedTopSection_for_value B m t
  let y := (refinementSigned h (S := S) («N» := N) e).hom.f (c : ℤ) |>.app ⊤
    (restrictGlobal h _ x)
  obtain ⟨a', ha', hta'⟩ := refinedTopSection_evaluation h S N e c x a ha
    (tilde.toOpen _ ⊤ (topWedgeAt B.generators c B.length_eq))
  let evaluateRefined (s : Γ(tilde ((listComplex B'.generators).X c), ⊤)) :=
    (chartSections B'.U N).hom (a'.val.apply (Over.mk (𝟙 (⊤ : (chartScheme B').Opens))) s)
  let j : B'.U.1 ⟶ B.U.1 := homOfLE h
  let restrictCoefficient (s : Γ(N, B.U.1)) := (N).presheaf.map j.op s
  have ht' := (congrArg evaluateRefined hwedge).symm.trans
    (hta'.trans (congrArg restrictCoefficient hta))
  have hb := (signedClass_eval_at G B m x a ha).trans
    (congrArg (chartQuotientSection G B m) hta)
  have hb' := (signedClass_eval_at G B' m' y a' ha').trans
    (congrArg (chartQuotientSection G B' m') ht')
  exact ⟨x, hb, hb'⟩

/-- A pair of section maps is compatible with the given restrictions. -/
private def SectionsCommute {Input : Type*} {Input' : Type*} {Output : Type*} {Output' : Type*}
    (restrictInput : Input → Input') (restrictOutput : Output → Output')
    (a : Input → Output) (a' : Input' → Output') : Prop :=
  ∀ s, restrictOutput (a s) = a' (restrictInput s)

private theorem sectionsCommute_of_representatives
    {Input : Type*} {Input' : Type*} {Output : Type*} {Output' : Type*}
    {Representative : Type*} {Representative' : Type*}
    (restrictInput : Input → Input') (restrictOutput : Output → Output')
    (restrictRepresentative : Representative → Representative')
    (value : Representative → Output) (value' : Representative' → Output')
    (q : Input → Output) (q' : Input' → Output')
    (commute : SectionsCommute restrictRepresentative restrictOutput value value')
    (lift : ∀ s, ∃ x, value x = q s ∧
      value' (restrictRepresentative x) = q' (restrictInput s)) :
    SectionsCommute restrictInput restrictOutput q q' := by
  intro s
  obtain ⟨x, hx, hx'⟩ := lift s
  exact (congrArg restrictOutput hx.symm).trans ((commute x).trans hx')

private theorem chartQuotientSection_restrictOnCharts (B B' : RegularChart i c)
    (h : B'.U ≤ B.U) (hne : Nonempty (i ⁻¹ᵁ B'.U.1))
    (hgen : B'.generators = B.generators.map (sectionRestriction h).hom)
    (m : ChartModels.LocalComparison S B ρ) (m' : ChartModels.LocalComparison S B' ρ) :
    SectionsCommute
      ((N).presheaf.map (homOfLE h : B'.U.1 ⟶ B.U.1).op)
      ((PM).presheaf.map (homOfLE h : B'.U.1 ⟶ B.U.1).op)
      (chartQuotientSection G B m) (chartQuotientSection G B' m') := by
  let P₀ := ChartModels.presentation B
  let P₁ := ChartModels.presentation B'
  obtain ⟨e, haug, htop⟩ := refinementWithAugmentation
    SchemeFoundations.AffineKoszulAugmentationRestriction.refinement
    h hne P₀ P₁ hgen m.augmentation m'.augmentation
  have hwedge : (refinementTopSource h e c).hom.app ⊤
      (restrictGlobal h _ (tilde.toOpen _ ⊤ (topWedgeAt B.generators c B.length_eq))) =
      tilde.toOpen _ ⊤ (topWedgeAt B'.generators c B'.length_eq) :=
    refinedOrderedWedge_apply_at h hgen e B.length_eq B'.length_eq htop
  let j : B'.U.1 ⟶ B.U.1 := homOfLE h
  let restrictCoefficient (s : Γ(N, B.U.1)) := (N).presheaf.map j.op s
  let restrictClass (s : Γ(PM, B.U.1)) := (PM).presheaf.map j.op s
  let T₀ := (chartDual S B N).X (c : ℤ)
  let T₁ := (chartDual S B' N).X (c : ℤ)
  let E := refinementSigned h (S := S) («N» := N) e
  let g := E.hom.f (c : ℤ)
  let u := chartTopCohomologyMap G B m
  let u' := chartTopCohomologyMap G B' m'
  let a (x : Γ(T₀, ⊤)) : Γ(T₁, ⊤) := g.app ⊤ (restrictGlobal h T₀ x)
  let f₀ (x : Γ(T₀, ⊤)) : Γ(PM, B.U.1) := (chartSections B.U PM).hom (u.app ⊤ x)
  let f₁ (x : Γ(T₁, ⊤)) : Γ(PM, B'.U.1) := (chartSections B'.U PM).hom (u'.app ⊤ x)
  let q := chartQuotientSection G B m
  let q' := chartQuotientSection G B' m'
  have hk := chartTopCohomology_restrict G h m m' e haug
  have commutes : SectionsCommute a restrictClass f₀ f₁ := by
    intro x
    exact chartSections_compare_restrict h u u' g hk x
      (restrictionSection_fromSpec h PM (u.app ⊤ x)) (restrictGlobal_natural h u x)
  have represents (t : Γ(N, B.U.1)) :
      ∃ x, f₀ x = q t ∧ f₁ (a x) = q' (restrictCoefficient t) :=
    restrictedNumeratorRepresentative G h m m' e hwedge t
  exact sectionsCommute_of_representatives restrictCoefficient restrictClass a f₀ f₁ q q'
    commutes represents

private theorem chartQuotientSection_restrict (B : RegularChart i c) (V : P.affineOpens)
    (h : V ≤ B.U) (hne : Nonempty (i ⁻¹ᵁ V.1)) (m : ChartModels.LocalComparison S B ρ)
    (m' : ChartModels.LocalComparison S (refineChart B V h hne) ρ) :
    SectionsCommute
      ((N).presheaf.map (homOfLE h : V.1 ⟶ B.U.1).op)
      ((PM).presheaf.map (homOfLE h : V.1 ⟶ B.U.1).op)
      (chartQuotientSection G B m) (chartQuotientSection G (refineChart B V h hne) m') :=
  chartQuotientSection_restrictOnCharts G B (refineChart B V h hne) h hne rfl m m'

end RefinedQuotientSections

private def SameOpenDeterminantMaps
    (m : ∀ B : RegularChart i c, ChartModels.LocalComparison S B ρ)
    (maps : ∀ B : RegularChart i c, ChartDeterminantMaps G B (m B)) : Prop :=
  ∀ (B B' : RegularChart i c) (e : B.U = B'.U),
    SectionMapsAgree ((maps B).hom.val.apply (Over.mk (𝟙 B.U.1)))
      ((maps B').hom.val.apply (Over.mk (homOfLE (congrArg Subtype.val e).le)))

private def QuotientSectionsRestrict
    (m : ∀ B : RegularChart i c, ChartModels.LocalComparison S B ρ) : Prop :=
  ∀ (B : RegularChart i c) (V : P.affineOpens) (h : V ≤ B.U) (hne : Nonempty (i ⁻¹ᵁ V.1)),
    SectionsCommute ((N).presheaf.map (homOfLE h : V.1 ⟶ B.U.1).op)
      ((PM).presheaf.map (homOfLE h : V.1 ⟶ B.U.1).op)
      (chartQuotientSection G B (m B))
      (chartQuotientSection G (refineChart B V h hne) (m (refineChart B V h hne)))

private theorem chartMaps_restrictToRefined
    (m : ∀ B : RegularChart i c, ChartModels.LocalComparison S B ρ)
    (maps : ∀ B : RegularChart i c, ChartDeterminantMaps G B (m B))
    (restrict : QuotientSectionsRestrict G m)
    (B : RegularChart i c) (V : P.affineOpens) (h : V ≤ B.U)
    (hV : Nonempty (i ⁻¹ᵁ V.1)) :
    SectionMapsAgree ((maps B).hom.val.apply (Over.mk (homOfLE h)))
      ((maps (refineChart B V h hV)).hom.val.apply (Over.mk (𝟙 V.1))) :=
  chartMaps_restrict G B (refineChart B V h hV) h rfl
    (m B) (m (refineChart B V h hV)) (maps B) (maps (refineChart B V h hV))
    (restrict B V h hV)

private theorem chartMaps_affine_agree
    (m : ∀ B : RegularChart i c, ChartModels.LocalComparison S B ρ)
    (maps : ∀ B : RegularChart i c, ChartDeterminantMaps G B (m B))
    (same : SameOpenDeterminantMaps G m maps) (restrict : QuotientSectionsRestrict G m)
    (B B' : RegularChart i c) (V : P.affineOpens) (h : V ≤ B.U) (h' : V ≤ B'.U)
    (hne : ∃ z : Z, i z ∈ V.1) :
    SectionMapsAgree ((maps B).hom.val.apply (Over.mk (homOfLE h)))
      ((maps B').hom.val.apply (Over.mk (homOfLE h'))) := by
  obtain ⟨z, hz⟩ := hne
  have hV : Nonempty (i ⁻¹ᵁ V.1) := ⟨⟨z, hz⟩⟩
  let C := refineChart B V h hV
  let C' := refineChart B' V h' hV
  have left := chartMaps_restrictToRefined G m maps restrict B V h hV
  have right := chartMaps_restrictToRefined G m maps restrict B' V h' hV
  intro s
  exact (left s).trans ((same C C' rfl s).trans (right s).symm)

/-- The normalized determinant maps glue over the affine cover of the image. -/
private theorem exists_gluedDeterminantComparison [(determinantLine i p n c).IsQuasicoherent]
    (cover : ∀ z : Z, ∃ B : RegularChart i c, i z ∈ B.U.1)
    (m : ∀ B : RegularChart i c, ChartModels.LocalComparison S B ρ) :
    ∃ e : M ≅ J, ∀ B : RegularChart i c, Nonempty (ChartPurity B F G ρ e) := by
  let maps (B : RegularChart i c) : ChartDeterminantMaps G B (m B) :=
    (chartDeterminantMaps_exists G B (m B)).some
  have same : SameOpenDeterminantMaps G m maps := by
    intro B B' e s
    exact chartMaps_sameAffine G B B' e (m B) (m B') (maps B) (maps B') s
  have restrict : QuotientSectionsRestrict G m := by
    intro B V h hne
    exact chartQuotientSection_restrict G B V h hne (m B) (m (refineChart B V h hne))
  exact exists_normalizedQuotient G cover m maps
    (chartMaps_agree_of_affine G m maps (chartMaps_affine_agree G m maps same restrict))

end DeterminantGluing

section ProjectiveAssembly

set_option maxHeartbeats 1000000

open LineBundleSpecs
open Specs.SchemeFoundations.SmoothEmbeddingAdjunction
open Specs.SchemeFoundations.RelativeDifferentialSheaf

variable (k : Type u) [Field k] (n d : ℕ)
variable {Z : Scheme.{u}} (i : Z ⟶ (projective k n).left) [IsClosedImmersion i]
variable [Smooth (i ≫ (projective k n).hom)]

variable {A : ClosedAdjunction i} {H : InternalMaps.{u}} {F : ClosedHom A H}
variable {S : SignedModel H} {D : DerivedModel H S} {C : SectionsComparison D}
variable {I : InjectiveComplex ((projective k n).left)} {L : InjectiveAdjunction A I}
variable (G : HomAdjunction F C L) (ρ : shapeSingle ((projective k n).left) (ωP ((projective k n).hom) n) ⟶ I.obj)

/-- Choose the signed Koszul computation on each affine regular presentation. -/
private def projectiveChartComparison (hρ : QuasiIso ρ) (B : RegularChart i (n-d)) :
    ChartModels.LocalComparison S B ρ := by
  let h := projectiveTopForm_isFiniteLocallyFree k n
  let data := (isLocallyFree_of_isFiniteLocallyFree h).exists_isLocallyFreeData
  letI := data.choose_spec
  letI : (ωP ((projective k n).hom) n).IsQuasicoherent :=
    data.choose.quasiCoherentData.isQuasicoherent
  letI : Module.Flat (chartRing B) Γ(ωP ((projective k n).hom) n, B.U.1) :=
    flat_affineSections_of_isFiniteLocallyFree k ((projective k n).hom) h
      (fun U => SchemeFoundations.ConormalAffineSections.affineChartSectionsIso U _) B.U
  exact (ChartModels.localComparison_nonempty S B ρ hρ).some

include G in
/-- Concentration of the right-adjoint injective model follows on the closed
source from the affine Koszul computations. -/
theorem regularModel_concentrated [Nonempty Z] (h : PureDimension Z d) (hρ : QuasiIso ρ)
    (r : ℤ) (hr : r ≠ (((n-d) : ℕ) : ℤ)) : IsZero ((asInjective L).obj.homology r) := by
  apply isZero_of_chart_pushforward (regularChartCover k n d i h).2
  intro B
  exact (projectiveChartComparison k n d i (S := S) ρ hρ B).pushCohomologyZero G B r hr

/-- Complete the purity data once the top quotient has been glued and its
restriction has been checked on every regular chart. -/
private theorem regularPurity_of_gluedComparison [Nonempty Z] (h : PureDimension Z d)
    (hρ : QuasiIso ρ)
    (e : (asInjective L).obj.homology (((n-d) : ℕ) : ℤ) ≅ determinantLine i ((projective k n).hom) n (n-d))
    (localModel : ∀ B : RegularChart i (n-d), Nonempty (ChartPurity B F G ρ e)) :
    Nonempty (RegularPurity F G n d ρ) := by
  obtain ⟨hle, hcover⟩ := regularChartCover k n d i h
  obtain ⟨q, ⟨a⟩⟩ := SchemeFoundations.SmoothEmbeddingAdjunction.adjunction k n d i h
  obtain ⟨j, hj⟩ := exteriorDualComparison
    (SchemeFoundations.SmoothEmbeddingAdjunction.conormalRank k n d i h)
  exact ⟨⟨hle, hcover, regularModel_concentrated k n d i G ρ h hρ, e, localModel, q, a,
    j, hj, determinantTopForm a j, determinantTopForm_section a j⟩⟩

/-- Closed regular embeddings into projective space have the dualizing comparison
with the ordered Koszul quotient and the determinant of the conormal sequence. -/
theorem dualizingComparison : dualizingComparisonType.{u} := by
  intro k _ n d Z i _ _ h p A H F S D C I L G ρ hρ
  apply dualizingComparisonOfPurity (p := (projective k n).hom) G n d ρ
  intro hZ
  letI : Nonempty Z := hZ
  let m := projectiveChartComparison k n d i (S := S) ρ hρ
  have hline := determinantLine_isLineBundle k n d i h
  let hfree := isLocallyFree_of_isFiniteLocallyFree (isFiniteLocallyFree_of_isLineBundle hline)
  let localData := hfree.exists_isLocallyFreeData
  letI := localData.choose_spec
  letI : (determinantLine i p n (n-d)).IsQuasicoherent :=
    localData.choose.quasiCoherentData.isQuasicoherent
  obtain ⟨e, he⟩ := exists_gluedDeterminantComparison G (regularChartCover k n d i h).2 m
  exact regularPurity_of_gluedComparison k n d i G ρ h hρ e he

end ProjectiveAssembly

end

end SchemeFoundations.RegularEmbeddingDualizingSheaf
