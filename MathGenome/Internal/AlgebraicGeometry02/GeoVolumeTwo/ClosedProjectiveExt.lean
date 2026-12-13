import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ClosedProjectiveExt
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ProjectiveSheafExt
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ProperCoh
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClosedImmersionAnnihilatorAdjunction
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionStalks
import Batteries.Tactic.OpenPrivate

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SchemeFoundations.LineBundleSpecs
open SchemeFoundations.FiniteLocallyFreeDualTensorSpecs
open SchemeFoundations.FiniteLocallyFreeDualTensor (mapInternalHom_section)
open SchemeFoundations.ClosedImmersionAnnihilatorAdjunction
open SchemeFoundations.DerivedSheafHom.Cochains (internalHomMaps)
open Specs.SchemeFoundations.ClosedImmersionAnnihilatorAdjunction
open AdvCommAlg.Gorenstein.ConcentratedChangeOfRings (coefficient)
open private representLocal from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClosedImmersionAnnihilatorAdjunction
open private closed_pushforward_annihilated coherent_isQuasicoherent closed_unit_isIso
  closed_pullback_coherent coherent_of_iso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
open private pushforwardStalkEquiv unitStalkEquiv from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionStalks

universe u
namespace GeoVolumeTwo.ClosedProjectiveExt
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {X Y : Scheme.{u}} {i : X ⟶ Y}

lemma reflectCoherence (i : X ⟶ Y) [IsClosedImmersion i] [IsLocallyNoetherian Y]
    (W : X.Modules) (h : IsCoherent ((push i).obj W)) : IsCoherent W := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian i
  let A := Scheme.Modules.pullbackPushforwardAdjunction i
  have := coherent_isQuasicoherent h
  have hu := closed_unit_isIso i _ (closed_pushforward_annihilated i W)
  have hp : IsIso ((push i).map (A.counit.app W)) := by
    have : IsIso (A.unit.app ((push i).obj W)) := hu
    have : IsIso (A.unit.app ((push i).obj W) ≫ (push i).map (A.counit.app W)) := by
      rw [A.right_triangle_components]
      infer_instance
    exact IsIso.of_isIso_comp_left (A.unit.app ((push i).obj W)) _
  have hc : IsIso (A.counit.app W) := by
    apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
    intro V
    rw [← preimage_ambientOpen i V]
    exact (Scheme.Modules.Hom.isIso_iff_isIso_app.mp hp) (ambientOpen i V)
  exact coherent_of_iso (asIso (A.counit.app W)) (closed_pullback_coherent i _ h)

def closedIso (J : ClosedAdjunction i) (H : ClosedHom J internalHomMaps) :
    internalHomFunctor ((push i).obj (unit X)) ≅ J.right ⋙ push i := by
  refine NatIso.ofComponents H.unitIso ?_
  intro B C g
  apply Scheme.Modules.hom_ext
  intro U
  apply AddCommGrpCat.ext
  intro s
  obtain ⟨v,rfl⟩ := representLocal (M := (push i).obj (unit X)) (N := B) U s
  apply J.counitInjective C U
  change ((H.unitIso C).hom ≫ J.adj.counit.app C).app U
    ((mapInternalHom (𝟙 _) g).app U ((homToSheaf _ _).app _ v)) =
    ((H.unitIso B).hom ≫ (push i).map (J.right.map g) ≫ J.adj.counit.app C).app U
      ((homToSheaf _ _).app _ v)
  have hn : (push i).map (J.right.map g) ≫ J.adj.counit.app C = J.adj.counit.app B ≫ g :=
    J.adj.counit.naturality g
  rw [mapInternalHom_section, H.unitIso_counit, hn, ← Category.assoc]
  change _ = g.app U (((H.unitIso B).hom ≫ J.adj.counit.app B).app U _)
  rw [H.unitIso_counit]
  rfl

def derivedIso (J : ClosedAdjunction i) (H : ClosedHom J internalHomMaps)
    (V : Y.Modules) (q : ℕ) :
    letI := J.additiveRight
    ProjectiveSheafExt.sheafExt ((push i).obj (unit X)) V q ≅
      (push i).obj ((J.right.rightDerived q).obj V) := by
  letI := J.additiveRight
  letI := J.exactPush
  let I := injectiveResolution V
  let T := internalHomFunctor ((push i).obj (unit X))
  let K := (J.right.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  let e : (T.mapHomologicalComplex (.up ℕ)).obj I.cocomplex ≅
      ((push i).mapHomologicalComplex (.up ℕ)).obj K :=
    HomologicalComplex.Hom.isoOfComponents (fun n => H.unitIso (I.cocomplex.X n))
      (fun a b _ => ((closedIso J H).hom.naturality (I.cocomplex.d a b)).symm)
  exact I.isoRightDerivedObj T q ≪≫ HomologicalComplex.homologyMapIso e q ≪≫
    (K.sc q).mapHomologyIso (push i) ≪≫ (push i).mapIso (I.isoRightDerivedObj J.right q).symm

open CategoryTheory.Abelian

/-- The ambient scalar acts by precomposition with multiplication on the quotient.
Surjectivity then determines the entire quotient action. -/
def quotientEquiv {R T : Type u} [CommRing R] [CommRing T] (f : R →+* T)
    (hf : Function.Surjective f) (W : Type u) [AddCommGroup W] [Module T W]
    (N : ModuleCat.{u} R) (q : ℕ)
    (e : letI := Module.compHom W f
         W ≃ₗ[R] Ext ((ModuleCat.restrictScalars f).obj (ModuleCat.of T T)) N q) :
    W ≃ₗ[T] coefficient f N q := by
  letI := Module.compHom W f
  let D := (ModuleCat.restrictScalars f).obj (ModuleCat.of T T)
  refine { e.toAddEquiv with map_smul' := ?_ }
  intro t w
  obtain ⟨r,rfl⟩ := hf t
  change e (r • w) = (Ext.mk₀ ((ModuleCat.restrictScalars f).map
    (f r • 𝟙 (ModuleCat.of T T)))).comp (e w) (zero_add q)
  have h : (ModuleCat.restrictScalars f).map (f r • 𝟙 (ModuleCat.of T T)) = r • 𝟙 D := by
    ext x
    rfl
  rw [h, Ext.mk₀_smul, Ext.smul_comp, Ext.mk₀_id_comp, map_smul]

def transport {R : Type u} [CommRing R] {B C : ModuleCat.{u} R}
    (e : B ≅ C) (N : ModuleCat.{u} R) (q : ℕ) : Ext B N q ≃ₗ[R] Ext C N q :=
  (((linearExtFunctor R (ModuleCat.{u} R) q).mapIso e.symm.op).app N).toLinearEquiv

open ProjectiveSheafExt (atPoint)

def structureIso (i : X ⟶ Y) [IsClosedImmersion i] (x : X) :
    (atPoint (i x)).obj ((push i).obj (unit X)) ≅
      (ModuleCat.restrictScalars (i.stalkMap x).hom).obj (ModuleCat.of (StalkRing x) (StalkRing x)) := by
  let R := Y.presheaf.stalk (i x)
  let T := X.presheaf.stalk x
  letI : Algebra R T := (i.stalkMap x).hom.toAlgebra
  letI : Module R (SchemeFoundations.ChowCycleSpecs.ModuleStalk (SheafOfModules.unit X.ringCatSheaf : X.Modules) x) := Module.compHom _ (i.stalkMap x).hom
  haveI : IsScalarTower R T (SchemeFoundations.ChowCycleSpecs.ModuleStalk (SheafOfModules.unit X.ringCatSheaf : X.Modules) x) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact (pushforwardStalkEquiv i (unit X) x ≪≫ₗ
    (unitStalkEquiv x).restrictScalars R).toModuleIso

open Specs.SchemeFoundations.ProjectiveTwistSheaves (P)
open Specs.SchemeFoundations.AmbientProjectiveTraceDuality (CanonicalTwist)

theorem result : Specs.GeoVolumeTwo.ClosedProjectiveExt.result.{u} := by
  intro S _ N M X i _
  have := SchemeFoundations.FiniteTwistPresentations.locallyNoetherian M
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian i
  obtain ⟨J⟩ := closedAdjunction i
  obtain ⟨H⟩ := sheafHom J internalHomMaps
  let := J.additiveRight
  let F := (push i).obj (unit X)
  have hf : IsCoherent F := coherent_of_iso ((push i).rightDerivedZeroIsoSelf.app (unit X))
    (ProperCoh.coherentHigherDirectImage i (unit X)
      (SchemeFoundations.CoherentModules.coherent_structure_sheaf X) 0)
  refine ⟨J, ?_⟩
  intro q
  let W := (J.right.rightDerived q).obj (CanonicalTwist M)
  let d := derivedIso J H (CanonicalTwist M) q
  obtain ⟨hc,hs⟩ := ProjectiveSheafExt.result S N M F hf q
  refine ⟨reflectCoherence i W (coherent_of_iso d hc), ?_⟩
  intro x
  obtain ⟨e⟩ := hs (i x)
  let R := StalkRing (i x)
  let := Module.compHom (ModuleStalk W x) (i.stalkMap x).hom
  exact ⟨quotientEquiv (i.stalkMap x).hom (i.stalkMap_surjective x)
    (ModuleStalk W x) (ModuleCat.of R R) q
    ((pushforwardStalkEquiv i W x).symm ≪≫ₗ ((atPoint (i x)).mapIso d.symm).toLinearEquiv ≪≫ₗ
      e ≪≫ₗ transport (structureIso i x) (ModuleCat.of R R) q)⟩

end GeoVolumeTwo.ClosedProjectiveExt
