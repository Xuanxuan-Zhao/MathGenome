import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FlatAffineComparisonNormalization
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatAffineCochainBaseChange
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.HigherImageBaseChangeMap
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineModuleOperations
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Category CategoryTheory.Functor
  CategoryTheory.Limits HomologicalComplex Opposite
open scoped AlgebraicGeometry

set_option linter.style.haveILetI false
set_option maxHeartbeats 500000

universe u
noncomputable section

namespace SchemeFoundations.FlatAffineComparisonNormalization

open Specs.SchemeFoundations.FlatAffineComparisonNormalization
open Specs.SchemeFoundations.HigherImageBaseChangeMap
open Specs.SchemeFoundations.DerivedSchemeSections (higherDirectImageValue)
open SchemeFoundations.DerivedSchemeSections (sections)
open Specs.SchemeFoundations.AffineModuleOperations
  (IsPullbackAdjunctionComparison pushforwardSectionsIso QC)
open SchemeFoundations.FlatAffineCochainBaseChange
  (extendResolutionMap_naturality flatUnitModelOfResolutionMap adjointHomologyMap)
open AdvancedHomologicalAlgebra.CechToCohomology (mapExtendIso)

open private homologyπ_mapIso quasiIsoGlobalComparison from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatAffineCochainBaseChange
open private compareHomology_comp from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RightDerivedHomologyEdgeCoherence
open private compareHomology_naturality from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RightDerivedHomologyEdgeCoherence

private abbrev Γₛ {R : CommRingCat.{u}} := moduleSpecΓFunctor (R := R)
attribute [local instance] HasDerivedCategory.standard

local notation "Ch" => Functor.mapHomologicalComplex

section AffineMate

variable {A B : CommRingCat.{u}} (φ : A ⟶ B)

private abbrev scalarMate {M : (Spec A).Modules} {N : (Spec B).Modules}
    (k : M ⟶ (Scheme.Modules.pushforward (Spec.map φ)).obj N) :
    (ModuleCat.extendScalars φ.hom).obj (Γₛ.obj M) ⟶ Γₛ.obj N :=
  (ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv _ _ |>.symm
    (Γₛ.map k ≫ (pushforwardSectionsIso φ).hom.app N)

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_of_scalarMate
    {M : (Spec A).Modules} {N : (Spec B).Modules}
    (hM : M.IsQuasicoherent) (hN : N.IsQuasicoherent)
    (k : (Scheme.Modules.pullback (Spec.map φ)).obj M ⟶ N)
    (hk : IsIso (scalarMate φ ((Scheme.Modules.pullbackPushforwardAdjunction
      (Spec.map φ)).homEquiv _ _ k))) : IsIso k := by
  obtain ⟨e, _, he, _⟩ := SchemeFoundations.AffineModuleOperations.affine_adjoint_formulas.{u}
  let T := tilde.adjunction (R := A)
  let S := tilde.adjunction (R := B)
  let G := Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)
  let E := ModuleCat.extendRestrictScalarsAdj φ.hom
  let f := S.counit.app N
  let H := Scheme.Modules.pullback (Spec.map φ)
  let TB := tilde.functor B
  let v : (tilde.functor B).obj ((ModuleCat.extendScalars φ.hom).obj (Γₛ.obj M)) ⟶ N :=
    (e A B φ).inv.app (Γₛ.obj M) ≫ H.map (T.counit.app M) ≫ k
  have hv := he A B φ (Γₛ.obj M) N v
  change T.homEquiv _ _
      (G.homEquiv _ _ ((e A B φ).hom.app (Γₛ.obj M) ≫ v)) ≫
      (pushforwardSectionsIso φ).hom.app N = E.homEquiv _ _ (S.homEquiv _ _ v) at hv
  have hv' : (e A B φ).hom.app (Γₛ.obj M) ≫ v =
      H.map (T.counit.app M) ≫ k := by
    simp [v]
  rw [hv', G.homEquiv_naturality_left, T.homEquiv_unit, Functor.map_comp] at hv
  change T.unit.app (Γₛ.obj M) ≫ Γₛ.map (T.counit.app M) ≫
    Γₛ.map (G.homEquiv _ _ k) ≫ (pushforwardSectionsIso φ).hom.app N =
      E.homEquiv _ _ (S.homEquiv _ _ v) at hv
  rw [T.right_triangle_components_assoc] at hv
  have hm : scalarMate φ (G.homEquiv _ _ k) = S.homEquiv _ _ v :=
    (E.homEquiv _ _).symm_apply_eq.mpr hv
  rw [hm] at hk
  have hv'' : v = TB.map (S.homEquiv _ _ v) ≫ f := by
    exact ((S.homEquiv _ _).symm_apply_apply v).symm.trans
      (S.homEquiv_counit (g := (S.homEquiv _ _ v)))
  letI : IsIso f := inferInstanceAs (IsIso N.fromTildeΓ)
  haveI : IsIso v := by rw [hv'']; infer_instance
  letI : IsIso (T.counit.app M) := inferInstanceAs (IsIso M.fromTildeΓ)
  haveI : IsIso (H.map (T.counit.app M) ≫ k) := hv' ▸ inferInstance
  exact IsIso.of_isIso_comp_left (H.map (T.counit.app M)) k

end AffineMate

section ClassMaps

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E]

private abbrev classAt {ι : Type*} {c : ComplexShape ι} (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] (K : HomologicalComplex C c) (n : ι) :
    ((Ch F c).obj K).homology n ⟶ F.obj (K.homology n) :=
  compareHomology F (K.sc n)

private theorem classAt_exact {ι : Type*} {c : ComplexShape ι} (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (K : HomologicalComplex C c) (n : ι) :
    classAt F K n = ((K.sc n).mapHomologyIso F).hom := by
  let S := K.sc n
  have e : compareCycles F S = (S.mapCyclesIso F).hom := by
    apply (cancel_mono (F.map S.iCycles)).mp
    rw [compareCycles_i, ShortComplex.mapCyclesIso_hom_iCycles]
  apply (cancel_epi (S.map F).homologyπ).mp
  change (S.map F).homologyπ ≫ compareHomology F S = (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom
  rw [compareHomology_π, e, homologyπ_mapIso]

@[reassoc]
private theorem classAt_naturality {ι : Type*} {c : ComplexShape ι}
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    {K J : HomologicalComplex C c} (k : K ⟶ J) (n : ι) :
    homologyMap ((Ch F c).map k) n ≫ classAt F J n =
      classAt F K n ≫ F.map (homologyMap k n) :=
  Specs.SchemeFoundations.HigherImageBaseChangeMap.compareHomology_naturality F
    ((shortComplexFunctor C c n).map k)

private theorem classAt_natTrans {ι : Type*} {c : ComplexShape ι}
    {F G : C ⥤ D} [F.Additive] [PreservesFiniteLimits F] [G.Additive]
    [PreservesFiniteLimits G] (α : F ⟶ G) (K : HomologicalComplex C c) (n : ι) :
    homologyMap ((α.mapHomologicalComplex c).app K) n ≫ classAt G K n =
      classAt F K n ≫ α.app (K.homology n) :=
  compareHomology_naturality F G α (K.sc n)

private theorem classAt_comp {ι : Type*} {c : ComplexShape ι}
    (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteLimits G] (K : HomologicalComplex C c) (n : ι) :
    classAt (F ⋙ G) K n =
      classAt G ((Ch F c).obj K) n ≫ (G).map (classAt F K n) :=
  compareHomology_comp F G (K.sc n)

/-- Conjugating the homology of the cochain mate by two class isomorphisms
gives the mate of the morphism between the class targets. -/
private theorem isIso_mate_of_homology {ι : Type*} {c : ComplexShape ι}
    {L : C ⥤ D} {R : D ⥤ C}
    [L.PreservesZeroMorphisms] [R.PreservesZeroMorphisms]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    (adj : L ⊣ R) {K : HomologicalComplex C c} {J : HomologicalComplex D c}
    (k : K ⟶ (Ch R c).obj J) (n : ι)
    {M : C} {N : D} (s : K.homology n ⟶ M) (t : J.homology n ⟶ N)
    [IsIso s] [ht : IsIso t] (d : M ⟶ R.obj N)
    (hd : (homologyMap k n ≫ ((J.sc n).mapHomologyIso R).hom) ≫ R.map t = s ≫ d)
    (hk : QuasiIsoAt ((Ch L c).map k ≫ (adj.counit.mapHomologicalComplex c).app J) n) :
    IsIso ((adj.homEquiv M N).symm d) := by
  let z := homologyMap k n ≫ ((J.sc n).mapHomologyIso R).hom
  have hz : (adj.homEquiv _ _).symm z ≫ t = L.map s ≫ (adj.homEquiv _ _).symm d := by
    calc
      _ = (adj.homEquiv _ _).symm (z ≫ R.map t) :=
        (adj.homEquiv_naturality_right_symm z t).symm
      _ = (adj.homEquiv _ _).symm (s ≫ d) := congrArg ((adj.homEquiv _ _).symm) hd
      _ = _ := adj.homEquiv_naturality_left_symm _ _
  have hi := (quasiIsoAt_iff_isIso_homologyMap _ _).mp hk
  rw [← isIso_comp_left_iff (L.map s), ← hz, ← adjointHomologyMap adj k n]
  exact IsIso.comp_isIso' (IsIso.comp_isIso' ((K.sc n).mapHomologyIso L).isIso_inv hi) ht

end ClassMaps

section SpectrumSections

private abbrev topRestriction (A : CommRingCat.{u}) :=
  ModuleCat.restrictScalars (Scheme.ΓSpecIso A).inv.hom

private abbrev spectrumTopSections (A : CommRingCat.{u}) := sections (⊤ : (Spec A).Opens)

private abbrev affineSections (A : CommRingCat.{u}) :=
  sections (⊤ : (Spec A).Opens) ⋙ topRestriction A

set_option backward.isDefEq.respectTransparency false in
private def spectrumSectionsIso (A : CommRingCat.{u}) :
    Γₛ (R := A) ≅ affineSections A := by
  let U := op (⊤ : (Spec A).Opens)
  let hU : IsInitial U := initialOpOfTerminal isTerminalTop
  let R := (Spec A).ringCatSheaf.obj
  let r := ((R).map (hU.to U)).hom
  have hr : r = RingHom.id Γ(Spec A, ⊤) := by
    dsimp only [r]
    rw [show hU.to U = 𝟙 U from Subsingleton.elim _ _, R.map_id]
    rfl
  change (sections ⊤ ⋙ ModuleCat.restrictScalars r) ⋙ topRestriction A ≅
    sections ⊤ ⋙ topRestriction A
  exact isoWhiskerRight (isoWhiskerLeft _ (ModuleCat.restrictScalarsId' r hr) ≪≫
    Functor.rightUnitor _) _

private abbrev spectrumPushforward {A B : CommRingCat.{u}} (φ : A ⟶ B) :=
  isoWhiskerLeft (Scheme.Modules.pushforward (Spec.map φ)) (spectrumSectionsIso A).symm ≪≫
    pushforwardSectionsIso φ ≪≫
    isoWhiskerRight (spectrumSectionsIso B) (ModuleCat.restrictScalars φ.hom)

end SpectrumSections

section Geometry

open LinearAlgebraicGroups.Specs.OrderedCechComparison
  (SchemeOverRing sectionsFunctor sectionsComplexPullback groundRingHom)
open LinearAlgebraicGroups.Specs.ArithmeticCohomologyBaseChange
  (changeBase fibreProjection fibreProjection_over fibreSheaf fibreCoefficientMap CohomologyBaseChange)

variable {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
  {X : SchemeOverRing A} {Y : SchemeOverRing B}
  {a : Y.left ⟶ X.left} (w : a ≫ X.hom = Y.hom ≫ Spec.map (CommRingCat.ofHom φ))

local notation "G" => Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom φ))
local notation "P" => Scheme.Modules.pushforward X.hom
local notation "Q" => Scheme.Modules.pushforward Y.hom
local notation "R" => ModuleCat.restrictScalars φ
local notation "GA" => affineSections (CommRingCat.of A)
local notation "GB" => affineSections (CommRingCat.of B)
local notation "λΓ" => spectrumPushforward (CommRingCat.ofHom φ)

private def pushforwardTop {D : Type u} [CommRing D] (Z : SchemeOverRing D) :
    Scheme.Modules.pushforward Z.hom ⋙ affineSections (CommRingCat.of D) ≅ sectionsFunctor Z :=
  NatIso.ofComponents (fun M =>
    (ModuleCat.restrictScalarsComp'App _ _ (groundRingHom Z) rfl (M.val.obj (op ⊤))).symm)
    (by
      intro M N k
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      rfl)

/-- The lift on section complexes, expressed using the two direct images
and the restriction of scalars at the target spectrum. -/
private def sectionLiftThroughDirectImages {ι : Type*} (c : ComplexShape ι)
    {K : HomologicalComplex X.left.Modules c} {J : HomologicalComplex Y.left.Modules c}
    (l : K ⟶ (Ch (Scheme.Modules.pushforward a) c).obj J) :
    (Ch (P ⋙ GA) c).obj K ⟶ (Ch (Q ⋙ GB ⋙ R) c).obj J :=
  (Ch (P ⋙ GA) c).map l ≫
    (((isoWhiskerRight (pushforwardSquare w) GA).hom ≫
      whiskerLeft Q (λΓ).hom).mapHomologicalComplex c).app J

private def sectionLiftOrdered {ι : Type*} (c : ComplexShape ι)
    {K : HomologicalComplex X.left.Modules c} {J : HomologicalComplex Y.left.Modules c}
    (l : K ⟶ (Ch (Scheme.Modules.pushforward a) c).obj J) :
    (Ch (sectionsFunctor X) c).obj K ⟶ (Ch (sectionsFunctor Y ⋙ R) c).obj J :=
  (Ch (sectionsFunctor X) c).map l ≫
    ((LinearAlgebraicGroups.Specs.OrderedCechComparison.pushforwardSectionsIso
      φ a w).hom.mapHomologicalComplex c).app J

set_option backward.isDefEq.respectTransparency false in
private theorem sectionLift_square {ι : Type*} (c : ComplexShape ι)
    {K : HomologicalComplex X.left.Modules c} {J : HomologicalComplex Y.left.Modules c}
    (l : K ⟶ (Ch (Scheme.Modules.pushforward a) c).obj J) :
    sectionLiftThroughDirectImages φ w c l ≫
      ((NatIso.mapHomologicalComplex (isoWhiskerRight (pushforwardTop Y) R) c).app J).hom =
    ((NatIso.mapHomologicalComplex (pushforwardTop X) c).app K).hom ≫
      sectionLiftOrdered φ w c l := by
  apply Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  -- At the terminal open all inverse images are terminal, so the
  -- comparison of direct images is restriction along the identity.
  have htop (M : Y.left.Modules) (y : M.val.obj (op ⊤)) :
      ((pushforwardSquare w).hom.app M).app ⊤ y = y := by
    change (((Scheme.Modules.pushforwardComp a X.hom).hom ≫
        (Scheme.Modules.pushforwardCongr w).hom ≫
        (Scheme.Modules.pushforwardComp Y.hom (Spec.map (CommRingCat.ofHom φ))).inv).app M).app ⊤ y = y
    simp only [NatTrans.comp_app, Scheme.Modules.Hom.comp_app, AddCommGrpCat.comp_apply,
      Scheme.Modules.pushforwardComp_hom_app_app, Scheme.Modules.pushforwardComp_inv_app_app,
      Scheme.Modules.pushforwardCongr_hom_app_app]
    have he : (eqToHom (w ▸ rfl) : (a ≫ X.hom) ⁻¹ᵁ ⊤ ⟶
         (Y.hom ≫ Spec.map (CommRingCat.ofHom φ)) ⁻¹ᵁ ⊤) = 𝟙 (⊤ : Y.left.Opens) :=
      Subsingleton.elim _ _
    rw [he]
    change M.presheaf.map (𝟙 (op (⊤ : Y.left.Opens))) y = y
    rw [M.presheaf.map_id]
    rfl
  change ((λΓ).hom.app ((Q).obj (J.X n)))
      (((pushforwardSquare w).hom.app (J.X n)).app ⊤ ((l.f n).app ⊤ x)) =
    (l.f n).app ⊤ x
  rw [htop]
  rfl

end Geometry

private abbrev scalarExtension {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) :=
  ModuleCat.extendScalars.{u,u,u} φ

private instance scalarExtensionAdditive {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) :
    (ModuleCat.extendScalars.{u,u,u} φ).Additive := by
  let E := scalarExtension φ
  letI : E.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj φ).isLeftAdjoint
  letI := preservesBinaryBiproducts_of_preservesBinaryCoproducts E
  exact Functor.additive_of_preservesBinaryBiproducts E

section AffineClasses

variable {A B : CommRingCat.{u}} (φ : A ⟶ B)

local notation "G" => Scheme.Modules.pushforward (Spec.map φ)
local notation "R" => ModuleCat.restrictScalars φ.hom
local notation "SA" => spectrumTopSections A
local notation "VA" => topRestriction A
local notation "GA" => affineSections A
local notation "GB" => affineSections B
local notation "λΓ" => spectrumPushforward φ

set_option backward.isDefEq.respectTransparency false in
private theorem affineClassSquare
    {K : CochainComplex (Spec A).Modules ℤ} {J : CochainComplex (Spec B).Modules ℤ}
    (v : K ⟶ (Ch G (.up ℤ)).obj J) (n : ℤ)
    (d : K.homology n ⟶ (G).obj (J.homology n))
    (hd : homologyMap ((Ch SA (.up ℤ)).map v) n ≫
        classAt SA ((Ch G (.up ℤ)).obj J) n ≫ (SA).map (classAt G J n) =
      classAt SA K n ≫ (SA).map d) :
    homologyMap ((Ch GA (.up ℤ)).map v ≫ ((λΓ).hom.mapHomologicalComplex (.up ℤ)).app J) n ≫
        classAt R ((Ch GB (.up ℤ)).obj J) n ≫ (R).map (classAt GB J n) =
      classAt GA K n ≫ (GA).map d ≫ (λΓ).hom.app (J.homology n) := by
  rw [homologyMap_comp, assoc, ← classAt_comp, classAt_natTrans (λΓ).hom J n,
    classAt_comp G GA]
  have hc : classAt GA K n = classAt VA ((Ch SA (.up ℤ)).obj K) n ≫
      (VA).map (classAt SA K n) := classAt_comp SA VA K n
  have hc' : classAt GA ((Ch G (.up ℤ)).obj J) n =
      classAt VA ((Ch SA (.up ℤ)).obj ((Ch G (.up ℤ)).obj J)) n ≫
      (VA).map (classAt SA ((Ch G (.up ℤ)).obj J) n) :=
    classAt_comp SA VA _ n
  simp only [hc, hc', assoc]
  change homologyMap ((Ch VA (.up ℤ)).map ((Ch SA (.up ℤ)).map v)) n ≫ _ = _
  rw [classAt_naturality_assoc VA ((Ch SA (.up ℤ)).map v) n]
  change _ ≫ (VA).map (homologyMap ((Ch SA (.up ℤ)).map v) n) ≫
    (VA).map (classAt SA ((Ch G (.up ℤ)).obj J) n) ≫ (VA).map ((SA).map (classAt G J n)) ≫ _ =
      _ ≫ (VA).map (classAt SA K n) ≫ (VA).map ((SA).map d) ≫ _
  simp only [← (VA).map_comp_assoc, hd]

set_option backward.isDefEq.respectTransparency false in
private theorem scalarMate_conjugate
    {M M' : (Spec A).Modules} {N N' : (Spec B).Modules}
    (i : M ≅ M') (j : N ≅ N') (d : M' ⟶ (G).obj N')
    (h : IsIso ((ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv _ _ |>.symm
      ((GA).map d ≫ (λΓ).hom.app N'))) :
    IsIso (scalarMate φ (i.hom ≫ d ≫ (G).map j.inv)) := by
  let adj := ModuleCat.extendRestrictScalarsAdj φ.hom
  let eA := spectrumSectionsIso A
  let eB := spectrumSectionsIso B
  have hh : Γₛ.map (i.hom ≫ d ≫ (G).map j.inv) ≫ (pushforwardSectionsIso φ).hom.app N =
      (Γₛ.map i.hom ≫ eA.hom.app M') ≫ ((GA).map d ≫ (λΓ).hom.app N') ≫
        (R).map (eB.inv.app N' ≫ Γₛ.map j.inv) := by
    simp only [CategoryTheory.Functor.map_comp, assoc]
    change Γₛ.map i.hom ≫ Γₛ.map d ≫ Γₛ.map ((G).map j.inv) ≫
      (pushforwardSectionsIso φ).hom.app N =
      Γₛ.map i.hom ≫ eA.hom.app M' ≫ (GA).map d ≫ eA.inv.app ((G).obj N') ≫
        (pushforwardSectionsIso φ).hom.app N' ≫ (R).map (eB.hom.app N') ≫
        (R).map (eB.inv.app N' ≫ Γₛ.map j.inv)
    rw [← (R).map_comp, eB.hom_inv_id_app_assoc, ← eA.hom.naturality_assoc,
      eA.hom_inv_id_app_assoc]
    have hn := (pushforwardSectionsIso φ).hom.naturality j.inv
    change Γₛ.map ((G).map j.inv) ≫ (pushforwardSectionsIso φ).hom.app N =
      (pushforwardSectionsIso φ).hom.app N' ≫ (R).map (Γₛ.map j.inv) at hn
    rw [hn]
  change IsIso ((adj.homEquiv _ _).symm
    (Γₛ.map (i.hom ≫ d ≫ (G).map j.inv) ≫ (pushforwardSectionsIso φ).hom.app N))
  rw [hh, adj.homEquiv_naturality_left_symm, adj.homEquiv_naturality_right_symm]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem isoOfAffineClassSquare
    {K : CochainComplex (Spec A).Modules ℤ} {J : CochainComplex (Spec B).Modules ℤ}
    (v : K ⟶ (Ch G (.up ℤ)).obj J) (n : ℤ)
    (d : K.homology n ⟶ (G).obj (J.homology n))
    (hd : homologyMap ((Ch SA (.up ℤ)).map v) n ≫
        classAt SA ((Ch G (.up ℤ)).obj J) n ≫ (SA).map (classAt G J n) =
      classAt SA K n ≫ (SA).map d)
    (hK : IsIso (classAt SA K n))
    (hJ : IsIso (classAt (sections (⊤ : (Spec B).Opens)) J n))
    (hφ : φ.hom.Flat)
    (hk : QuasiIsoAt
      ((Ch (scalarExtension φ.hom) (.up ℤ)).map
          ((Ch GA (.up ℤ)).map v ≫ ((λΓ).hom.mapHomologicalComplex (.up ℤ)).app J) ≫
        ((ModuleCat.extendRestrictScalarsAdj φ.hom).counit.mapHomologicalComplex (.up ℤ)).app
          ((Ch GB (.up ℤ)).obj J)) n) :
    IsIso ((ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv _ _ |>.symm
      ((GA).map d ≫ (λΓ).hom.app (J.homology n))) := by
  let adj := ModuleCat.extendRestrictScalarsAdj φ.hom
  let E := scalarExtension φ.hom
  let KA := (Ch GA (.up ℤ)).obj K
  let JB := (Ch GB (.up ℤ)).obj J
  let k : KA ⟶ (Ch R (.up ℤ)).obj JB :=
    (Ch GA (.up ℤ)).map v ≫ ((λΓ).hom.mapHomologicalComplex (.up ℤ)).app J
  let s := classAt GA K n
  let t := classAt GB J n
  let dΓ := (GA).map d ≫ (λΓ).hom.app (J.homology n)
  letI : PreservesFiniteLimits E := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hφ
  haveI : IsIso s := by
    change IsIso (classAt GA K n)
    rw [classAt_comp SA VA, classAt_exact]
    infer_instance
  haveI : IsIso t := by
    change IsIso (classAt (spectrumTopSections B ⋙ topRestriction B) J n)
    rw [classAt_comp, classAt_exact]
    infer_instance
  have he := affineClassSquare φ v n d hd
  change (homologyMap k n ≫ classAt R JB n) ≫ (R).map t = s ≫ dΓ at he
  rw [classAt_exact] at he
  exact isIso_mate_of_homology adj k n s t dΓ he hk

end AffineClasses

section ResolutionComparison

open LinearAlgebraicGroups.Specs.OrderedCechComparison
  (SchemeOverRing sectionsFunctor sectionsComplexPullback)
open SchemeFoundations.FlatAffineCochainBaseChange (extendResolutionMap)
open private adjointSquare orderedCochainsComparison
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatAffineCochainBaseChange

variable {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
  {X : SchemeOverRing A} {Y : SchemeOverRing B}
  {a : Y.left ⟶ X.left} (w : a ≫ X.hom = Y.hom ≫ Spec.map (CommRingCat.ofHom φ))

local notation "Q" => Scheme.Modules.pushforward Y.hom
local notation "E" => scalarExtension φ
local notation "GB" => affineSections (CommRingCat.of B)
local notation "U" => Scheme.Modules.pushforward a

private abbrev orderedSectionMate {ι : Type*} (c : ComplexShape ι)
    {K : HomologicalComplex X.left.Modules c} {J : HomologicalComplex Y.left.Modules c}
    (l : K ⟶ (Ch U c).obj J) :=
  (Ch E c).map (sectionLiftOrdered φ w c l) ≫
    ((ModuleCat.extendRestrictScalarsAdj φ).counit.mapHomologicalComplex c).app
      ((Ch (sectionsFunctor Y) c).obj J)

set_option backward.isDefEq.respectTransparency false in
private theorem quasiIso_extendOrderedSectionMate
    {K : CochainComplex X.left.Modules ℕ} {J : CochainComplex Y.left.Modules ℕ}
    (l : K ⟶ (Ch U (.up ℕ)).obj J)
    (hl : QuasiIso (orderedCochainsComparison φ a w l)) :
    QuasiIso (orderedSectionMate φ w (.up ℤ) (extendResolutionMap U l)) := by
  let e := ComplexShape.embeddingUpNat
  let F := sectionsFunctor X ⋙ E
  let H := sectionsFunctor Y
  let adj := ModuleCat.extendRestrictScalarsAdj φ
  let t : U ⋙ F ⟶ H :=
    whiskerRight (LinearAlgebraicGroups.Specs.OrderedCechComparison.pushforwardSectionsIso
      φ a w).hom E ≫ whiskerLeft H adj.counit
  have hf {ι : Type} (c : ComplexShape ι) {K' : HomologicalComplex X.left.Modules c}
      {J' : HomologicalComplex Y.left.Modules c} (m : K' ⟶ (Ch U c).obj J') :
      orderedSectionMate φ w c m =
        (Ch F c).map m ≫ (t.mapHomologicalComplex c).app J' := by
    apply Hom.ext
    funext n
    change (E).map ((sectionsFunctor X).map (m.f n) ≫ _) ≫ _ =
      (E).map ((sectionsFunctor X).map (m.f n)) ≫ ((E).map _ ≫ _)
    rw [(E).map_comp, assoc]
    rfl
  change QuasiIso (orderedSectionMate φ w (.up ℕ) l) at hl
  rw [hf (.up ℕ) l] at hl
  rw [hf (.up ℤ) (extendResolutionMap U l)]
  rw [← quasiIso_iff_comp_right _ (mapExtendIso H J e).hom,
    extendResolutionMap_naturality U F H t l, quasiIso_iff_comp_left,
    quasiIso_extendMap_iff]
  exact hl

set_option backward.isDefEq.respectTransparency false in
private theorem quasiIsoOfSectionLiftThroughDirectImages {ι : Type*} (c : ComplexShape ι)
    {K : HomologicalComplex X.left.Modules c} {J : HomologicalComplex Y.left.Modules c}
    (l : K ⟶ (Ch U c).obj J)
    (hl : QuasiIso (orderedSectionMate φ w c l)) :
    QuasiIso ((Ch E c).map (sectionLiftThroughDirectImages φ w c l) ≫
      ((ModuleCat.extendRestrictScalarsAdj φ).counit.mapHomologicalComplex c).app
        ((Ch (Q ⋙ GB) c).obj J)) := by
  let h₁ := (NatIso.mapHomologicalComplex (pushforwardTop X) c).app K
  let h₂ := (NatIso.mapHomologicalComplex (pushforwardTop Y) c).app J
  let adj := ModuleCat.extendRestrictScalarsAdj φ
  have h : ((Ch E c).map (sectionLiftThroughDirectImages φ w c l) ≫
      (adj.counit.mapHomologicalComplex c).app ((Ch (Q ⋙ GB) c).obj J)) ≫ h₂.hom =
    (Ch E c).map h₁.hom ≫ orderedSectionMate φ w c l := by
    apply Hom.ext
    funext n
    exact adjointSquare adj _ _ _ _ (congrArg (fun u => u.f n) (sectionLift_square φ w c l))
  rw [← quasiIso_iff_comp_right _ h₂.hom, h, quasiIso_iff_comp_left]
  exact hl

end ResolutionComparison

section Comparison

open LinearAlgebraicGroups.Specs.OrderedCechComparison (SchemeOverRing)
open LinearAlgebraicGroups.Specs.ArithmeticCohomologyBaseChange
  (changeBase fibreProjection fibreProjection_over fibreSheaf fibreCoefficientMap CohomologyBaseChange)
open SchemeFoundations.FlatAffineCochainBaseChange (modelOfInjectiveResolution extendResolutionMap)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical higher-image comparison on the affine pullback square. -/
theorem comparisonIsIso : comparisonIsIsoType.{u} := by
  intro A B _ _ φ hφ X _ _ F hF bc q I J
  dsimp only
  intro hM hN hI hJ
  let Y := (changeBase φ).obj X
  let a := fibreProjection φ X
  let b := Y.hom
  let g := Spec.map (CommRingCat.ofHom φ)
  let h := affineSquare φ X
  let w := fibreProjection_over φ X
  have hg : Flat g := Flat.SpecMap_iff.mpr hφ
  letI : Flat a := MorphismProperty.of_isPullback h.flip hg
  letI : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  letI : QuasiSeparatedSpace X.left := quasiSeparatedSpace_of_quasiSeparated X.hom
  obtain ⟨_, hb⟩ := bc q
  obtain ⟨l, hl⟩ := (hb I J).1
  let I' := modelOfInjectiveResolution I
  let J' := modelOfInjectiveResolution J
  let L := flatUnitModelOfResolutionMap a I J l hl
  let P := Scheme.Modules.pushforward X.hom
  let Q := Scheme.Modules.pushforward b
  let G := Scheme.Modules.pushforward g
  let K := (Ch P (.up ℤ)).obj I'.complex.obj
  let H := (Ch Q (.up ℤ)).obj J'.complex.obj
  let c := (mapHomologicalComplexCompIso (pushforwardSquare h.w) (.up ℤ)).hom.app J'.complex.obj
  let v : K ⟶ (Ch G (.up ℤ)).obj H := (Ch P (.up ℤ)).map L.lift.hom ≫ c
  let d := (modelIso P I' q).inv ≫ unadjointed h.w q F ≫ (G).map (modelIso Q J' q).hom
  let SA := sections (⊤ : (Spec (CommRingCat.of A)).Opens)
  let W := modelCohomology (P ⋙ SA) q
  obtain ⟨hr, r, hr', he⟩ := SchemeFoundations.HigherImageBaseChangeMap.onCochainModels
    h q F I' J' L ⊤
  change IsIso (W.map L.resolution.hom) at hr
  have hz : W.map L.resolution.hom = 𝟙 _ := by
    change W.map (𝟙 _) = 𝟙 _
    exact W.map_id _
  have hi : inv (W.map L.resolution.hom) = 𝟙 _ := by
    apply IsIso.inv_eq_of_hom_inv_id
    rw [hz, comp_id]
  have hr₂ : r = homologyMap ((Ch SA (.up ℤ)).map v) (q : ℤ) := by
    change r = W.map L.lift.hom ≫ inv (W.map L.resolution.hom) ≫
      (modelCohomology SA q).map c at hr'
    rw [hr', hi, id_comp]
    change homologyMap ((Ch SA (.up ℤ)).map ((Ch P (.up ℤ)).map L.lift.hom)) (q : ℤ) ≫
      homologyMap ((Ch SA (.up ℤ)).map c) (q : ℤ) =
        homologyMap ((Ch SA (.up ℤ)).map ((Ch P (.up ℤ)).map L.lift.hom ≫ c)) (q : ℤ)
    rw [CategoryTheory.Functor.map_comp, HomologicalComplex.homologyMap_comp]
  have hclass : homologyMap ((Ch SA (.up ℤ)).map v) (q : ℤ) ≫
      classAt SA ((Ch G (.up ℤ)).obj H) (q : ℤ) ≫ (SA).map (classAt G H (q : ℤ)) =
      classAt SA K (q : ℤ) ≫ (SA).map d := by
    rw [← hr₂]
    exact he
  let GA := affineSections (CommRingCat.of A)
  let sectionsComparison := spectrumPushforward (CommRingCat.ofHom φ)
  have hk : (Ch GA (.up ℤ)).map v ≫ (sectionsComparison.hom.mapHomologicalComplex (.up ℤ)).app H =
      sectionLiftThroughDirectImages φ w (.up ℤ) (extendResolutionMap (Scheme.Modules.pushforward a) l) := by
    apply Hom.ext
    funext n
    change ((GA).map ((P).map (L.lift.hom.f n) ≫ _) ≫ _) = _
    rw [(GA).map_comp, assoc]
    rfl
  have hl₀ := quasiIsoGlobalComparison φ X hφ F hF I J l hl
  have hl₁ := quasiIso_extendOrderedSectionMate φ w l hl₀
  have hl₂ := quasiIsoOfSectionLiftThroughDirectImages φ w (.up ℤ) _ hl₁
  have hmate := isoOfAffineClassSquare (CommRingCat.ofHom φ) v (q : ℤ) d hclass hI hJ hφ
    (by rw [hk]; exact hl₂.quasiIsoAt _)
  have hs := scalarMate_conjugate (CommRingCat.ofHom φ) (modelIso P I' q) (modelIso Q J' q) d hmate
  have hs' : (modelIso P I' q).hom ≫ d ≫ (G).map (modelIso Q J' q).inv = unadjointed h.w q F := by
    simp [d, ← (G).map_comp] <;> exact comp_id _
  rw [hs'] at hs
  apply isIso_of_scalarMate (CommRingCat.ofHom φ) hM hN
  simpa only [comparisonValueOnSquare, Equiv.apply_symm_apply, higherDirectImageValue] using hs

end Comparison

end SchemeFoundations.FlatAffineComparisonNormalization
