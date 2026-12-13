import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHom
import Mathlib.Algebra.Homology.Factorizations.CM5a
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteLocallyFreeDualTensor
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHomCochains
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ConormalAffineSections
import MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.AffineModuleSheaves
import MathGenome.Internal.HomologicalAlgebraDeepening.Specs.DerivedFormalization.DerivedCoinduction
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularEmbeddingDualizingSheaf
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SheafDual
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.SheafKInjective
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ClosedCoinduction
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ClosedPushQc
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ClosedDerivedPullback
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RegularPullQc
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RegularEvaluation
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
universe u
noncomputable section
namespace GeoVolumeTwo.SheafDual
variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

set_option backward.isDefEq.respectTransparency false
open scoped AlgebraicGeometry
open GeoVolumeTwo.RegularEvaluation.InjectiveModel (evaluation evaluation_bijective preservesK modelIso)

/-- Exactness here holds for the pushforward of all module sheaves. -/
theorem pushExact : PreservesFiniteColimits (Scheme.Modules.pushforward i) :=
  (SchemeFoundations.RegularEmbeddingDualizingSheaf.closedAdjunction i).choose.exactPush

attribute [local instance] HasDerivedCategory.standard pushExact

def push : DerivedCategory Z.Modules ⥤ DerivedCategory X.Modules :=
  (Scheme.Modules.pushforward i).mapDerivedCategory

/-- Pushforward is computed termwise even for unbounded complexes. -/
def pushFactors :
    DerivedCategory.Q ⋙ push i ≅
      (Scheme.Modules.pushforward i).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q :=
  (Scheme.Modules.pushforward i).mapDerivedCategoryFactors

def exactHomologyIso (F : Z.Modules ⥤ X.Modules) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (K : DerivedCategory Z.Modules) (n : ℤ) :
    (DerivedCategory.homologyFunctor X.Modules n).obj (F.mapDerivedCategory.obj K) ≅
      F.obj ((DerivedCategory.homologyFunctor Z.Modules n).obj K) := by
  let Q : CochainComplex Z.Modules ℤ ⥤ DerivedCategory Z.Modules := DerivedCategory.Q
  let L := Q.objPreimage K
  let e : Q.obj L ≅ K := Q.objObjPreimageIso K
  exact (DerivedCategory.homologyFunctor X.Modules n).mapIso
      (F.mapDerivedCategory.mapIso e.symm ≪≫ F.mapDerivedCategoryFactors.app L) ≪≫
    (DerivedCategory.homologyFunctorFactors X.Modules n).app
      ((F.mapHomologicalComplex (.up ℤ)).obj L) ≪≫
    (L.sc n).mapHomologyIso F ≪≫
    F.mapIso (((DerivedCategory.homologyFunctorFactors Z.Modules n).app L).symm ≪≫
      (DerivedCategory.homologyFunctor Z.Modules n).mapIso e)

theorem pushMapsQc : mapsQc (push i) := by
  intro K hK n
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (exactHomologyIso (Scheme.Modules.pushforward i) K n).symm (ClosedPushQc.pushforward i _ (hK n))

theorem pushforwardReflectsIso : (Scheme.Modules.pushforward i).ReflectsIsomorphisms where
  reflects {M N} f hf := by
    rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
    intro V
    obtain ⟨W, hW, hw⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp V.isOpen
    let D : X.Opens := ⟨W, hW⟩
    have eq : i ⁻¹ᵁ D = V := SetLike.ext' hw
    subst V
    exact Scheme.Modules.Hom.isIso_iff_isIso_app.mp hf D

open DerivedCategory

theorem pushReflectsIso : (push i).ReflectsIsomorphisms where
  reflects {M N} f hf := by
    have := pushforwardReflectsIso i
    let q := HomotopyCategory.quotient Z.Modules (ComplexShape.up ℤ)
    let g := Qh.mapArrow.objPreimage (Arrow.mk f)
    let a := q.mapArrow.objPreimage g
    let e : Arrow.mk (Q.map a.hom) ≅ Arrow.mk f :=
      ((Functor.mapArrowFunctor _ _).mapIso (quotientCompQhIso Z.Modules)).symm.app a ≪≫
        Qh.mapArrow.mapIso (q.mapArrow.objObjPreimageIso g) ≪≫
        Qh.mapArrow.objObjPreimageIso (Arrow.mk f)
    have h : IsIso ((push i).map (Q.map a.hom)) :=
      ((MorphismProperty.isomorphisms (DerivedCategory X.Modules)).arrow_iso_iff
        ((push i).mapArrow.mapIso e)).2 hf
    change IsIso ((Q ⋙ push i).map a.hom) at h
    rw [NatIso.isIso_map_iff (pushFactors i) a.hom, Functor.comp_map,
      isIso_Q_map_iff_quasiIso,
      HomologicalComplex.quasiIso_map_iff_of_preservesHomology] at h
    exact ((MorphismProperty.isomorphisms (DerivedCategory Z.Modules)).arrow_iso_iff e).1
      ((isIso_Q_map_iff_quasiIso Z.Modules a.hom).2 h)

/-- The restriction of the sheaf adjunction once both preservation results are proved. -/
def qcAdjunction (R : DerivedCategory X.Modules ⥤ DerivedCategory Z.Modules)
    (adj : push i ⊣ R) (hp : mapsQc (push i)) (hr : mapsQc R) :
    onQc (push i) hp ⊣ onQc R hr :=
  adj.restrictFullyFaithful (qc Z).fullyFaithfulι (qc X).fullyFaithfulι
    (Iso.refl _) (Iso.refl _)


section DerivedAdjoint
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) (G : D ⥤ C) [F.Additive] [G.Additive]
  [PreservesFiniteColimits F] [PreservesFiniteLimits F]

/-- A K-injective model of each target supplies the universal counit.
The bijection for the model is the one used in stalk detection. -/
theorem derivedLeft (h : ∀ Y : DerivedCategory D, ∃ I : CochainComplex D ℤ,
    I.IsKInjective ∧ Nonempty (Q.obj I ≅ Y)) (a : F ⊣ G) :
    F.mapDerivedCategory.IsLeftAdjoint := by
  apply RegularEvaluation.leftOfRepresentable
  intro Y
  obtain ⟨I,hi,⟨e⟩⟩ := h Y
  refine ⟨_, evaluation F G a I ≫ e.hom, fun X => ?_⟩
  have he := (Iso.homCongr (Iso.refl (F.mapDerivedCategory.obj X)) e).bijective.comp
    (evaluation_bijective F G a X I)
  convert he using 1
  funext f
  change _ = 𝟙 _ ≫ (F.mapDerivedCategory.map f ≫ evaluation F G a I) ≫ e.hom
  rw [Category.id_comp, Category.assoc]

end DerivedAdjoint


section AffineSections
open Scheme.Modules
open SchemeFoundations.DerivedSchemeSections (sections)
variable (U : X.Opens) (hU : IsAffineOpen U)

def sectionsChartIso : sections U ≅
    restrictFunctor hU.fromSpec ⋙ moduleSpecΓFunctor (R := Γ(X, U)) := by
  refine NatIso.ofComponents
    (fun M => (SchemeFoundations.ConormalAffineSections.affineChartSectionsIso ⟨U,hU⟩ M).symm) ?_
  intro M N f
  have h : hU.fromSpec ''ᵁ ⊤ ≤ U := le_of_eq
    (hU.fromSpec.image_top_eq_opensRange.trans hU.opensRange_fromSpec)
  ext s
  exact (PresheafOfModules.naturality_apply f.val (homOfLE h).op s).symm

def specOpenEquiv : (Spec Γ(X,U)).Modules ≌ U.toScheme.Modules :=
  CategoryTheory.Equivalence.mk (restrictFunctor hU.isoSpec.hom) (restrictFunctor hU.isoSpec.inv)
    (((restrictFunctorComp hU.isoSpec.inv hU.isoSpec.hom).symm ≪≫
      restrictFunctorCongr hU.isoSpec.inv_hom_id ≪≫ restrictFunctorId).symm)
    ((restrictFunctorComp hU.isoSpec.hom hU.isoSpec.inv).symm ≪≫
      restrictFunctorCongr hU.isoSpec.hom_inv_id ≪≫ restrictFunctorId)

include hU in
theorem affineSectionsLeft :
    ∃ F : ModuleCat.{u} Γ(X,U) ⥤ X.Modules, Nonempty (F ⊣ sections U) ∧
       PreservesFiniteLimits F ∧ PreservesFiniteColimits F := by
  obtain ⟨E, ⟨a⟩, h₁, h₂⟩ := SchemeFoundations.DerivedSheafHom.Cochains.extensionByZeroExact X U
  let D := specOpenEquiv U hU
  let c : (D.functor ⋙ E) ⊣ restrictFunctor hU.fromSpec :=
    (D.toAdjunction.comp a).ofNatIsoRight (restrictFunctorComp hU.isoSpec.inv U.ι).symm
  let b := (tilde.adjunction (R := Γ(X,U))).comp c
  obtain ⟨p₁, p₂⟩ := DerivedFormalization.AffineModuleSheaves.tilde_exact Γ(X,U)
  exact ⟨_, ⟨b.ofNatIsoRight (sectionsChartIso U hU).symm⟩, inferInstance, inferInstance⟩

include hU in
theorem affineSectionsK (I : CochainComplex X.Modules ℤ) (hI : I.IsKInjective) :
    CochainComplex.IsKInjective (((sections U).mapHomologicalComplex (.up ℤ)).obj I) := by
  obtain ⟨F, ⟨a⟩, h₁, h₂⟩ := affineSectionsLeft U hU
  have := preservesBinaryBiproducts_of_preservesBinaryProducts F
  have : F.Additive := Functor.additive_of_preservesBinaryBiproducts _
  exact preservesK F (sections U) a I

end AffineSections

section Determinant
open Specs.SchemeFoundations.ConormalDifferentialSequence (conormal)
open Specs.SchemeFoundations.RelativeDifferentialSheaf (exteriorPower)
open SchemeFoundations.LineBundleSpecs (dual IsLineBundle)
open SchemeFoundations.RegularEmbeddingDualizingSheaf
open private conormalWedge_matrix conormalWedge_restrict ChartModels.conormalFrame
    exteriorDualComparison
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularEmbeddingDualizingSheaf

theorem determinantTransitions (c : ℕ) : transitions i c := by
  constructor
  · intro U x y hx hy hxi hyi hxr hyr C hC
    exact conormalWedge_matrix i U x y hx hy hxi hyi hxr hyr C hC
  · intro B B' h hl
    exact conormalWedge_restrict B B' h hl

theorem conormalRank (c : ℕ) (h : regular i c) :
    Specs.SchemeFoundations.RelativeDifferentialSheaf.IsLocallyFreeOfRank (conormal i) c := by
  intro z
  obtain ⟨B,hz⟩ := h z
  obtain ⟨b,_⟩ := ChartModels.conormalFrame B
  exact ⟨i ⁻¹ᵁ B.U.1, hz, ⟨b⟩⟩

theorem normalDetLine (c : ℕ) (h : regular i c) : IsLineBundle (normalDet i c) :=
  SchemeFoundations.LineBundles.dualIsLineBundle _ _ (isLineBundle_of_rankOne
    (SchemeFoundations.exteriorPower_isLocallyFreeOfRank_one (conormalRank i c h)))

theorem normalDetIso (c : ℕ) (h : regular i c) :
    Nonempty (normalDet i c ≅ exteriorPower (dual (conormal i)) c) := by
  obtain ⟨e, _⟩ := exteriorDualComparison (conormalRank i c h)
  exact ⟨e⟩

open Specs.SchemeFoundations.LocallyFreeDualTensorHom (tensorLeft)
open CategoryTheory.Limits

theorem normalDetTensor (c : ℕ) (h : regular i c) :
    (tensorLeft (normalDet i c)).Additive ∧
    PreservesFiniteLimits (tensorLeft (normalDet i c)) ∧
    PreservesFiniteColimits (tensorLeft (normalDet i c)) := by
  have hl := isLineBundle_of_rankOne
    (SchemeFoundations.exteriorPower_isLocallyFreeOfRank_one (conormalRank i c h))
  let H := SchemeFoundations.DerivedSheafHom.Cochains.internalHomMaps.{u}
  let t := SchemeFoundations.LocallyFreeDualTensorHom.dualTensor
    ⟨H.map, H.app⟩ (wedge i c)
    (isFiniteLocallyFree_of_isLineBundle hl)
  have := t.additive
  have := t.exactLimits
  have := t.exactColimits
  exact ⟨Functor.additive_of_iso t.tensorIso.symm,
    preservesFiniteLimits_of_natIso t.tensorIso.symm,
    preservesFiniteColimits_of_natIso t.tensorIso.symm⟩

end Determinant

theorem injectiveModel (Y : DerivedCategory X.Modules) :
    ∃ I : CochainComplex X.Modules ℤ, I.IsKInjective ∧ Nonempty (Q.obj I ≅ Y) := by
  obtain ⟨I, f, hf, hi⟩ := SheafKInjective.existsReplacement X (Q.objPreimage Y)
  exact ⟨I, hi, ⟨(asIso (Q.map f)).symm ≪≫ Q.objObjPreimageIso Y⟩⟩

section TopCohomology
open Specs.SchemeFoundations.RegularEmbeddingDualizingSheaf
open Specs.SchemeFoundations.DerivedSheafHom
open Specs.SchemeFoundations.RelativeDifferentialSheaf (relativeDifferentials)
open SchemeFoundations.LineBundleSpecs (unit IsLineBundle)
open SchemeFoundations.RegularEmbeddingDualizingSheaf
open SchemeFoundations.LineBundles (tensorIso pullbackUnitIso tensorUnitLeft unitIsLineBundle)
open CategoryTheory.Limits
open scoped AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard

open private exists_gluedDeterminantComparison
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularEmbeddingDualizingSheaf

noncomputable def omegaZeroIso (Y : Scheme.{u}) : ωP (𝟙 Y) 0 ≅ unit Y :=
  SchemeFoundations.exteriorPowerZeroIso (relativeDifferentials (𝟙 Y))

noncomputable def determinantZeroIso (c : ℕ) :
    determinantLine i (𝟙 X) 0 c ≅ normalDet i c :=
  tensorIso ((Scheme.Modules.pullback i).mapIso (omegaZeroIso X) ≪≫ pullbackUnitIso i)
    (Iso.refl _) ≪≫ tensorUnitLeft _

private theorem qcOfLine {Y : Scheme.{u}} {M : Y.Modules} (h : IsLineBundle M) :
    M.IsQuasicoherent := by
  let data := (isLocallyFree_of_isFiniteLocallyFree
    (isFiniteLocallyFree_of_isLineBundle h)).exists_isLocallyFreeData
  have := data.choose_spec
  exact data.choose.quasiCoherentData.isQuasicoherent

private theorem qcOfLineIso {Y : Scheme.{u}} {M N : Y.Modules} (e : M ≅ N)
    (h : IsLineBundle N) : M.IsQuasicoherent := by
  apply qcOfLine
  intro y
  obtain ⟨U, hy, ⟨f⟩⟩ := h y
  exact ⟨U, hy, ⟨(Scheme.Modules.restrictFunctor U.ι).mapIso e ≪≫ f⟩⟩


private theorem omegaZeroFlat {Y : Scheme.{u}} (U : Y.Opens) :
    Module.Flat Γ(Y, U) Γ(ωP (𝟙 Y) 0, U) := by
  let e : Γ(ωP (𝟙 Y) 0, U) ≃ₗ[Γ(Y, U)] Γ(Y, U) :=
    ((SchemeFoundations.DerivedSchemeSections.sections U).mapIso (omegaZeroIso Y)).toLinearEquiv
  exact Module.Flat.of_linearEquiv e

private theorem resolveOmegaZero (Y : Scheme.{u}) :
    ∃ (I : InjectiveComplex Y) (ρ : shapeSingle Y (ωP (𝟙 Y) 0) ⟶ I.obj), QuasiIso ρ := by
  obtain ⟨L,ρ,hρ,hinj,hge⟩ := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective
    (shapeSingle Y (ωP (𝟙 Y) 0)) 0
  exact ⟨⟨L,⟨⟨0,hge⟩,hinj⟩⟩,ρ,hρ⟩

set_option maxHeartbeats 800000 in
private theorem closedTopModel (c : ℕ) (h : regular i c) (A : ClosedAdjunction i)
    (ha : ∀ H : InternalMaps.{u}, Nonempty (ClosedHom A H))
    (I : InjectiveComplex X) (ρ : shapeSingle X (ωP (𝟙 X) 0) ⟶ I.obj) (hρ : QuasiIso ρ) :
    Nonempty (DerivedCategory.Q.obj ((rightComplex A).obj I.obj) ≅
      ((DerivedCategory.singleFunctor Z.Modules 0).obj (normalDet i c))⟦-(c : ℤ)⟧) := by
  obtain ⟨⟨H,S,D,C⟩⟩ := SchemeFoundations.DerivedSheafHom.construction.{u}
  obtain ⟨F⟩ := ha H
  obtain ⟨L,_⟩ := injectiveAdjunction A I
  obtain ⟨G⟩ := homAdjunction F C L
  have : (ωP (𝟙 X) 0).IsQuasicoherent := qcOfLineIso (omegaZeroIso X) (unitIsLineBundle X)
  have : (determinantLine i (𝟙 X) 0 c).IsQuasicoherent :=
    qcOfLineIso (determinantZeroIso i c) (normalDetLine i c h)
  let m (B : RegularChart i c) : ChartModels.LocalComparison S B ρ :=
    letI := omegaZeroFlat B.U.1
    (ChartModels.localComparison_nonempty S B ρ hρ).some
  obtain ⟨e, _⟩ := exists_gluedDeterminantComparison G h m
  have vanish (r : ℤ) (hr : r ≠ (c : ℤ)) : IsZero ((asInjective L).obj.homology r) := by
    apply isZero_of_chart_pushforward h
    intro B
    exact (m B).pushCohomologyZero G B r hr
  obtain ⟨q, _⟩ := singleComparison (e ≪≫ determinantZeroIso i c) vanish
  exact ⟨q ≪≫ ((DerivedCategory.singleFunctors Z.Modules).shiftIso
    (-(c : ℤ)) (c : ℤ) 0 (by omega)).symm.app _⟩

set_option maxHeartbeats 800000 in
theorem normalDetTop (c : ℕ) (h : regular i c)
    [PreservesFiniteColimits (Scheme.Modules.pushforward i)]
    {R : DerivedCategory X.Modules ⥤ DerivedCategory Z.Modules}
    (d : (Scheme.Modules.pushforward i).mapDerivedCategory ⊣ R)
    (hR : ∀ (H : X.Modules ⥤ Z.Modules) (a : Scheme.Modules.pushforward i ⊣ H) [H.Additive],
      computesHom i a d) :
    Nonempty (R.obj ((DerivedCategory.singleFunctor X.Modules 0).obj (unit X)) ≅
      ((DerivedCategory.singleFunctor Z.Modules 0).obj (normalDet i c))⟦-(c : ℤ)⟧) := by
  obtain ⟨A,ha⟩ := SchemeFoundations.RegularEmbeddingDualizingSheaf.closedAdjunction i
  obtain ⟨I,ρ,hρ⟩ := resolveOmegaZero X
  obtain ⟨q⟩ := closedTopModel i c h A ha I ρ hρ
  have : IsIso (DerivedCategory.Q.map ρ) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso X.Modules ρ).mpr hρ
  let e := (DerivedCategory.singleFunctor X.Modules 0).mapIso (omegaZeroIso X).symm ≪≫
    asIso (DerivedCategory.Q.map ρ)
  have hI : I.obj.IsKInjective := by
    obtain ⟨n,hn⟩ := I.property.1
    have := I.property.2
    exact CochainComplex.isKInjective_of_injective I.obj n
  have := A.additiveRight
  have := (hR A.right A.adj I.obj hI).2
  exact ⟨R.mapIso e ≪≫ (asIso (d.homEquiv _ _ (evalAt i A.adj I.obj))).symm ≪≫ q⟩

end TopCohomology

section Coinduction
open ClosedCoinduction (H adj comparison)

theorem homAdditive : (H i).Additive := (adj i).right_adjoint_additive

attribute [local instance] homAdditive

theorem pushLeft : (push i).IsLeftAdjoint :=
  derivedLeft (Scheme.Modules.pushforward i) (H i) injectiveModel (adj i)

attribute [local instance] pushLeft

def shriek : DerivedCategory X.Modules ⥤ DerivedCategory Z.Modules :=
  (push i).rightAdjoint

def derivedAdjunction : push i ⊣ shriek i := Adjunction.ofIsLeftAdjoint _

theorem computesShriek : computesHom i (adj i) (derivedAdjunction i) := by
  intro I hI
  exact ⟨preservesK _ _ (adj i) I, modelIso _ _ (adj i) (derivedAdjunction i) I⟩

theorem closedAdjunction : Specs.GeoVolumeTwo.SheafDual.closedAdjunction.{u} := by
  intro Z X i hi
  exact ⟨pushExact i, H i, adj i, homAdditive i, comparison i, shriek i,
    derivedAdjunction i, computesShriek i, pushMapsQc i⟩

end Coinduction
end GeoVolumeTwo.SheafDual
end
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open scoped AlgebraicGeometry
open SchemeFoundations.DerivedSchemeSections (sections)
open GeoVolumeTwo.ClosedCoinduction
open GeoVolumeTwo.RegularEvaluation.InjectiveModel (preservesK modelIso)
noncomputable section
namespace GeoVolumeTwo.SheafDual
set_option backward.isDefEq.respectTransparency false
variable {Z X : Scheme.{u}} {i : Z ⟶ X} [IsClosedImmersion i]
  {M : X.Modules} {U V W : X.Opens}

private lemma appRes (i : Z ⟶ X) (e : V ≤ U) (r : Γ(X,U)) :
    res (pre i e) (i.app U r) = i.app V (res e r) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (i.naturality (homOfLE e).op).symm) r

private lemma lift_eq (hU : IsAffineOpen U) (hV : IsAffineOpen V) (e : V ≤ U)
    (m : Γ(M,U)) (ann : ∀ r : Γ(X,U), i.app U r = 0 → r • m = 0)
    (x y : Γ(X,V)) (h : i.app V x = i.app V y) : x • rest M e m = y • rest M e m := by
  let J : Ideal Γ(X,V) := {
    carrier := {r | r • rest M e m = 0}
    zero_mem' := zero_smul _ _
    add_mem' := by intro a b ha hb; change (a+b) • rest M e m = 0; rw [add_smul,ha,hb,add_zero]
    smul_mem' := by intro a b hb; change (a*b) • rest M e m = 0; rw [mul_smul,hb,smul_zero] }
  have sub : RingHom.ker (i.app V).hom ≤ J := by
    have p := i.ker.map_ideal (U := ⟨V,hV⟩) (V := ⟨U,hU⟩) e
    rw [i.ker_apply, i.ker_apply] at p
    rw [← p, Ideal.map_le_iff_le_comap]
    intro r hr
    change res e r • rest M e m = 0
    rw [← Scheme.Modules.map_smul,ann r hr,map_zero]
  rw [← sub_eq_zero, ← sub_smul]
  exact sub (show x-y ∈ RingHom.ker (i.app V).hom from by
    rw [RingHom.mem_ker, map_sub]; exact sub_eq_zero.mpr h)

private abbrev subAff (V : X.Opens) := {W : X.Opens // IsAffineOpen W ∧ W ≤ V}
private lemma covered (V : X.Opens) : V ≤ ⨆ j : subAff V, j.val := by
  intro x hx
  obtain ⟨D,hD,hd,d⟩ := exists_isAffineOpen_mem_and_subset hx
  exact Opens.mem_iSup.mpr ⟨⟨D,hD,d⟩,hd⟩

private lemma affineExt (M : X.Modules) {V : X.Opens} (x y : Γ(M,V))
    (eq : ∀ (D : X.Opens) (_hD : IsAffineOpen D) (d : D ≤ V), rest M d x = rest M d y) :
    x = y :=
  (show TopCat.Sheaf Ab X from ⟨M.presheaf,M.isSheaf⟩).eq_of_locally_eq'
    (fun j : subAff V => j.val) V (fun j => homOfLE j.property.2) (covered V)
    x y (fun j => eq j.val j.property.1 _)

private lemma liftValue (hU : IsAffineOpen U)
    (m : Γ(M,U)) (ann : ∀ r : Γ(X,U), i.app U r = 0 → r • m = 0)
    (V : X.Opens) (v : V ≤ U) (a : Γ(Z,i ⁻¹ᵁ V)) :
    ∃ b : Γ(M,V), ∀ (D : X.Opens), IsAffineOpen D → ∀ (d : D ≤ V) (r : Γ(X,D)),
      i.app D r = res (pre i d) a → rest M d b = r • rest M (d.trans v) m := by
  choose t ht using fun j : subAff V =>
    i.app_surjective _ j.property.1 (res (pre i j.property.2) a)
  let F : TopCat.Sheaf Ab X := ⟨M.presheaf,M.isSheaf⟩
  let w := fun j : subAff V => t j • rest M (j.property.2.trans v) m
  have c : TopCat.Presheaf.IsCompatible F.obj (fun j : subAff V => j.val) w := by
    intro j k
    apply affineExt M
    intro D hD d
    change rest M d (rest M (inf_le_left : j.val ⊓ k.val ≤ _) (w j)) =
      rest M d (rest M (inf_le_right : j.val ⊓ k.val ≤ _) (w k))
    unfold w
    rw [mc, mc, Scheme.Modules.map_smul, Scheme.Modules.map_smul, mc, mc]
    refine lift_eq hU hD _ m ann _ _ ?_
    rw [← appRes, ← appRes, ht, ht, rc, rc]
  obtain ⟨b,hb,-⟩ := F.existsUnique_gluing' (fun j : subAff V => j.val) V
    (fun j => homOfLE j.property.2) (covered V) w c
  refine ⟨b,fun D hD d r hr => ?_⟩
  exact (hb ⟨D,hD,d⟩).trans (lift_eq hU hD _ m ann _ _ ((ht ⟨D,hD,d⟩).trans hr.symm))

private lemma realizeSection (hU : IsAffineOpen U)
    (m : Γ(M,U)) (ann : ∀ r : Γ(X,U), i.app U r = 0 → r • m = 0) :
    ∃ s : LocalHom i M U, val s U le_rfl 1 = m := by
  choose b hb using liftValue hU m ann
  have mem : (fun V (h : PLift (V ≤ U)) => b V h.down) ∈ maps i M (· ≤ U) := by
    refine ⟨?_,?_,?_⟩
    · intro V h a c
      apply affineExt M
      intro D hD d
      obtain ⟨r,hr⟩ := i.app_surjective D hD (res (pre i d) a)
      obtain ⟨t,ht⟩ := i.app_surjective D hD (res (pre i d) c)
      rw [map_add, hb _ _ _ D hD d (r+t) (by rw [map_add, map_add, hr, ht]),
        hb _ _ _ D hD d r hr, hb _ _ _ D hD d t ht,add_smul]
    · intro V h r a
      apply affineExt M
      intro D hD d
      obtain ⟨t,ht⟩ := i.app_surjective D hD (res (pre i d) a)
      rw [Scheme.Modules.map_smul, hb _ _ _ D hD d (res d r*t)
        (by rw [map_mul, map_mul, appRes, ht]), hb _ _ _ D hD d t ht, mul_smul]
    · intro V h W k e a
      apply affineExt M
      intro D hD d
      obtain ⟨t,ht⟩ := i.app_surjective D hD (res (pre i (d.trans e)) a)
      rw [mc, hb _ _ _ D hD _ t ht, hb _ _ _ D hD d t (by rw [rc]; exact ht)]
  refine ⟨⟨_,mem⟩, ?_⟩
  apply affineExt M
  intro D hD d
  exact (hb U le_rfl 1 D hD d 1 (by rw [map_one,map_one])).trans (one_smul _ _)

private lemma valExt (s t : LocalHom i M U) (h : val s U le_rfl 1 = val t U le_rfl 1) : s = t := by
  apply ClosedCoinduction.ext
  intro V v a
  apply affineExt M
  intro D hD d
  obtain ⟨r,hr⟩ := i.app_surjective D hD (res (pre i d) a)
  rw [compat s v (d.trans v) d a,compat t v (d.trans v) d a,← hr]
  have hh := congrArg (rest M (d.trans v)) h
  rw [compat s le_rfl (d.trans v) _ 1,compat t le_rfl (d.trans v) _ 1,map_one] at hh
  change s.val _ _ _ = t.val _ _ _
  rw [← mul_one (i.app D r),s.property.2.1,t.property.2.1]
  exact congrArg (r • ·) hh

variable {H : X.Modules ⥤ Z.Modules} {a : Scheme.Modules.pushforward i ⊣ H}
  (b : Comparison i H a)

private def secMap (M : X.Modules) (U : X.Opens) :
    (sections (i ⁻¹ᵁ U)).obj (H.obj M) →ₗ[Γ(Z,i ⁻¹ᵁ U)]
      (ModuleCat.coextendScalars (i.app U).hom).obj ((sections U).obj M) where
  toFun s := (ModuleCat.CoextendScalars.equiv _ _).symm
    { toFun := val (b.equiv M U s) U le_rfl
      map_add' := (b.equiv M U s).property.1 U _
      map_smul' := (b.equiv M U s).property.2.1 U _ }
  map_add' x y := by
    apply ModuleCat.CoextendScalars.ext
    apply LinearMap.ext
    intro r
    change val (b.equiv M U (x+y)) U le_rfl r = _
    rw [map_add]
    rfl
  map_smul' t x := by
    apply ModuleCat.CoextendScalars.ext
    apply LinearMap.ext
    intro r
    have h := b.action M U t x U le_rfl r
    rw [show res (pre i (le_rfl : U ≤ U)) t = t from by
      change Z.presheaf.map (𝟙 _) t = t
      rw [Z.presheaf.map_id]; rfl] at h
    exact h

private lemma secMapBij (M : X.Modules) (U : X.Opens) (hU : IsAffineOpen U) :
    Function.Bijective (secMap b M U) := by
  constructor
  · intro x y h
    apply (b.equiv M U).injective
    apply valExt
    exact congrArg (fun z =>
      ModuleCat.CoextendScalars.equiv (i.app U).hom ((sections U).obj M) z (1 : Γ(Z,i ⁻¹ᵁ U))) h
  · intro f
    let F := ModuleCat.CoextendScalars.equiv (i.app U).hom ((sections U).obj M) f
    have fr (r : Γ(X,U)) : F (i.app U r) = r • F (1 : Γ(Z,i ⁻¹ᵁ U)) := by
      rw [← mul_one (i.app U r)]
      exact F.map_smul r (1 : Γ(Z,i ⁻¹ᵁ U))
    have ann (r : Γ(X,U)) (hr : i.app U r = 0) :
        r • (F (1 : Γ(Z,i ⁻¹ᵁ U)) : Γ(M,U)) = 0 := by
      exact (fr r).symm.trans ((congrArg F hr).trans (map_zero F))
    obtain ⟨s,hs⟩ := realizeSection (M := M) hU _ ann
    obtain ⟨x,hx⟩ := (b.equiv M U).surjective s
    refine ⟨x,ModuleCat.CoextendScalars.ext (LinearMap.ext fun r => ?_)⟩
    obtain ⟨t,ht⟩ := i.app_surjective U hU r
    change val (b.equiv M U x) U le_rfl r = F r
    rw [hx,← ht,fr,← hs]
    change s.val _ _ _ = _
    rw [← mul_one (i.app U t),s.property.2.1]

theorem affineCoinduction (U : X.Opens) (hU : IsAffineOpen U) :
    ∃ e : H ⋙ sections (i ⁻¹ᵁ U) ≅ sections U ⋙ ModuleCat.coextendScalars (i.app U).hom,
      ∀ (M : X.Modules) (s : Γ(H.obj M, i ⁻¹ᵁ U)) (r : Γ(Z, i ⁻¹ᵁ U)),
        ModuleCat.CoextendScalars.equiv (i.app U).hom ((sections U).obj M)
          (e.hom.app M s) r = (b.equiv M U s).val U ⟨le_rfl⟩ r := by
  let g := fun M : X.Modules => LinearEquiv.ofBijective (secMap b M U) (secMapBij b M U hU)
  refine ⟨NatIso.ofComponents (fun M => (g M).toModuleIso) ?_,fun M s r => rfl⟩
  intro M N f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  apply ModuleCat.CoextendScalars.ext
  apply LinearMap.ext
  intro r
  exact b.natural f U s U le_rfl r

section AffineComplexes
omit [IsClosedImmersion i]
open Specs.DerivedFormalization.CoinductionComplex (coinduceValue evaluationValue)
open Specs.DerivedFormalization.DerivedCoinduction (Coinduction)
attribute [local instance] HasDerivedCategory.standard
variable [H.Additive] {b : Comparison i H a} (m : affineModels i H a b)

/-- The affine comparison on unbounded complexes is natural before localization. -/
def affineModels.chainIso (U : X.Opens) (hU : IsAffineOpen U) :
    H.mapHomologicalComplex (.up ℤ) ⋙ (sections (i ⁻¹ᵁ U)).mapHomologicalComplex (.up ℤ) ≅
      (sections U).mapHomologicalComplex (.up ℤ) ⋙ coinduceValue.{u} (i.app U).hom := by
  letI := (ModuleCat.restrictCoextendScalarsAdj.{u,u,u} (i.app U).hom).right_adjoint_additive
  exact NatIso.mapHomologicalComplex (m U hU).2.choose (.up ℤ)

lemma affineModels.chainIso_apply (hU : IsAffineOpen U) (I : CochainComplex X.Modules ℤ)
    (n : ℤ) (s : Γ(H.obj (I.X n), i ⁻¹ᵁ U)) (r : Γ(Z,i ⁻¹ᵁ U)) :
    ModuleCat.CoextendScalars.equiv (i.app U).hom ((sections U).obj (I.X n))
      (((m.chainIso U hU).hom.app I).f n s) r = val (b.equiv (I.X n) U s) U le_rfl r :=
  (m U hU).2.choose_spec (I.X n) s r

/-- Evaluating after restriction to any smaller affine gives the restriction
of the evaluation, in particular on the principal opens of each overlap. -/
lemma affineModels.chainIso_restrict (hU : IsAffineOpen U) (hV : IsAffineOpen V) (j : V ≤ U)
    (I : CochainComplex X.Modules ℤ) (n : ℤ)
    (s : Γ(H.obj (I.X n), i ⁻¹ᵁ U)) (r : Γ(Z,i ⁻¹ᵁ U)) :
    rest (I.X n) j (ModuleCat.CoextendScalars.equiv (i.app U).hom ((sections U).obj (I.X n))
      (((m.chainIso U hU).hom.app I).f n s) r) =
    ModuleCat.CoextendScalars.equiv (i.app V).hom ((sections V).obj (I.X n))
      (((m.chainIso V hV).hom.app I).f n (rest (H.obj (I.X n)) (pre i j) s))
      (res (pre i j) r) := by
  rw [m.chainIso_apply, m.chainIso_apply]
  exact (compat (b.equiv (I.X n) U s) le_rfl j j r).trans
    (b.restrict (I.X n) U V j s V le_rfl _).symm

lemma affineModels.chainIso_counit (hU : IsAffineOpen U) (I : CochainComplex X.Modules ℤ)
    (n : ℤ) (s : Γ(H.obj (I.X n), i ⁻¹ᵁ U)) :
    (a.counit.app (I.X n)).app U s =
      (evaluationValue.{u} (i.app U).hom (((sections U).mapHomologicalComplex (.up ℤ)).obj I)).f n
        (((m.chainIso U hU).hom.app I).f n s) :=
  (b.counit (I.X n) U s).trans (m.chainIso_apply hU I n s 1).symm

/-- On K-injectives these are derived sections of the sheaf right adjoint,
identified with the affine derived right adjoint applied to derived sections. -/
def affineModels.derivedIso (U : X.Opens) (hU : IsAffineOpen U)
    (G : Coinduction.{u} (i.app U).hom) (I : CochainComplex X.Modules ℤ) (hI : I.IsKInjective) :
    DerivedCategory.Q.obj (((sections (i ⁻¹ᵁ U)).mapHomologicalComplex (.up ℤ)).obj
      ((H.mapHomologicalComplex (.up ℤ)).obj I)) ≅
    G.functor.obj (DerivedCategory.Q.obj (((sections U).mapHomologicalComplex (.up ℤ)).obj I)) :=
  DerivedCategory.Q.mapIso ((m.chainIso U hU).app I) ≪≫
    (G.modelIso (i.app U).hom _ (Iso.refl _) ((m U hU).1 I hI)).symm

end AffineComplexes

end GeoVolumeTwo.SheafDual

namespace GeoVolumeTwo.SheafDual
attribute [local instance] HasDerivedCategory.standard pushExact homAdditive
variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

theorem affineComparison : affineModels i (H i) (adj i) (comparison i) :=
  fun U hU => ⟨affineSectionsK U hU, affineCoinduction (comparison i) U hU⟩

theorem computesAny (G : X.Modules ⥤ Z.Modules) [G.Additive]
    (a : Scheme.Modules.pushforward i ⊣ G) :
    computesHom i a (derivedAdjunction i) := by
  intro I hI
  exact ⟨preservesK _ _ a I, modelIso _ _ a (derivedAdjunction i) I⟩


open Specs.SchemeFoundations.LocallyFreeDualTensorHom (tensorLeft)
open SchemeFoundations.RegularEmbeddingDualizingSheaf
open SchemeFoundations.FiniteLocallyFreeDualTensor

theorem twistQc (c : ℕ) (h : regular i c)
    [(tensorLeft (normalDet i c)).Additive]
    [PreservesFiniteLimits (tensorLeft (normalDet i c))]
    [PreservesFiniteColimits (tensorLeft (normalDet i c))] :
    mapsQc ((tensorLeft (normalDet i c)).mapDerivedCategory ⋙
      shiftFunctor _ (-(c : ℤ))) := by
  let T := tensorLeft (normalDet i c)
  intro K hK n
  let m := -(c : ℤ) + n
  have hl := isLineBundle_of_rankOne
    (SchemeFoundations.exteriorPower_isLocallyFreeOfRank_one (conormalRank i c h))
  have hf := isFiniteLocallyFree_of_isLineBundle hl
  let N := (DerivedCategory.homologyFunctor Z.Modules m).obj K
  let e := ((DerivedCategory.homologyFunctor Z.Modules 0).shiftIso
    (-(c : ℤ)) n m rfl).app (T.mapDerivedCategory.obj K)
  exact (SheafOfModules.isQuasicoherent Z.ringCatSheaf).prop_of_iso
    (e ≪≫ exactHomologyIso T K m ≪≫ dualTensorIso (wedge i c) N hf).symm
    (internalHom_isQuasicoherent _ N hf (hK m))

theorem topFormula (c : ℕ) (h : regular i c) :
    Nonempty ((shriek i).obj ((DerivedCategory.singleFunctor X.Modules 0).obj
      (SchemeFoundations.LineBundleSpecs.unit X)) ≅
      ((DerivedCategory.singleFunctor Z.Modules 0).obj (normalDet i c))⟦-(c : ℤ)⟧) :=
  normalDetTop i c h (derivedAdjunction i) (fun G a _ => computesAny i G a)

open DerivedCategory

/-- Once the evaluation comparison has been established, preservation of
quasi-coherent cohomology and the restricted adjunction follow. -/
theorem assemble (c : ℕ) (h : regular i c)
    [(tensorLeft (normalDet i c)).Additive]
    [PreservesFiniteLimits (tensorLeft (normalDet i c))]
    [PreservesFiniteColimits (tensorLeft (normalDet i c))]
    (P : DerivedCategory X.Modules ⥤ DerivedCategory Z.Modules) (a : P ⊣ push i)
    (hP : mapsQc P) (e : (qc X).ι ⋙ shriek i ≅ (qc X).ι ⋙ P ⋙
      (tensorLeft (normalDet i c)).mapDerivedCategory ⋙ shiftFunctor _ (-(c : ℤ))) :
    ∃ hr : mapsQc (shriek i),
      Nonempty (onQc (push i) (pushMapsQc i) ⊣ onQc (shriek i) hr) ∧
      formula i c (shriek i) := by
  have hr : mapsQc (shriek i) := by
    intro K hK n
    let f := (homologyFunctor Z.Modules n).mapIso (e.app ⟨K,hK⟩)
    exact (SheafOfModules.isQuasicoherent Z.ringCatSheaf).prop_of_iso f.symm
      (twistQc i c h _ (hP K hK) n)
  exact ⟨hr, ⟨qcAdjunction i _ (derivedAdjunction i) (pushMapsQc i) hr⟩,
    normalDetLine i c h, normalDetIso i c h, determinantTransitions i c,
    inferInstance, inferInstance, inferInstance, P, ⟨a⟩, hP, ⟨e⟩, topFormula i c h⟩

/-- Regular-immersion duality. The same adjunction is used for evaluation
on K-injectives, the glued top line and the natural comparison on all
coefficients. Restrict the latter along the full inclusion of Dqc. -/
theorem duality : Specs.GeoVolumeTwo.SheafDual.duality.{u} := by
  intro Z X i hi c h
  obtain ⟨P, ⟨a⟩, _⟩ := ClosedDerivedPullback.existsPullback i c h
  have hP : mapsQc P := RegularPullQc.mapsQc i c h P a
  obtain ⟨hadd, hlim, hcolim⟩ := normalDetTensor i c h
  obtain ⟨top⟩ := topFormula i c h
  obtain ⟨e⟩ := RegularEvaluation.comparison i c h P (shriek i) a
    (derivedAdjunction i) (normalDetLine i c h) top
  obtain ⟨hr, adjQc, form⟩ := assemble i c h P a hP (Functor.isoWhiskerLeft (qc X).ι e.symm)
  exact ⟨pushExact i, H i, adj i, homAdditive i, comparison i, shriek i,
    derivedAdjunction i, pushMapsQc i, hr, computesShriek i, affineComparison i, adjQc, form⟩

end GeoVolumeTwo.SheafDual
end
