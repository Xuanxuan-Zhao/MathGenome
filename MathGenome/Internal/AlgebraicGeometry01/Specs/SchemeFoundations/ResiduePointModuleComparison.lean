import Mathlib.AlgebraicGeometry.ResidueField
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DerivedSchemeSections
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.CechToCohomology

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open _root_.SchemeFoundations.DerivedSchemeSections
open Specs.SchemeFoundations.DerivedSchemeSections
open AdvancedHomologicalAlgebra.CechToCohomology (intComputationIso natRightDerivedIso)

universe u

namespace Specs.SchemeFoundations.ResiduePointModuleComparison

attribute [local instance] HasDerivedCategory.standard

/-- The additive stalk with the module action of the commutative structure-sheaf stalk. -/
def moduleAtPoint {S : Scheme.{u}} (s : S) (R : S.Modules) :
    ModuleCat.{u} (S.presheaf.stalk s) := by
  let F : S.toTopCat.Presheaf CommRingCat.{u} := S.presheaf
  let P : PresheafOfModules.{u} (F ⋙ forget₂ CommRingCat RingCat) := R.val
  haveI : Module (F.stalk s) ↑(TopCat.Presheaf.stalk P.presheaf s) := inferInstance
  exact ModuleCat.of (F.stalk s) ↑(TopCat.Presheaf.stalk P.presheaf s)

/-- Global sections, viewed as a module over the coordinate ring. -/
def spectrumSections (k : CommRingCat.{u}) : (Spec k).Modules ⥤ ModuleCat.{u} k :=
  sections ⊤ ⋙ ModuleCat.restrictScalars (Scheme.ΓSpecIso k).inv.hom

lemma top_le_residue_preimage {S : Scheme.{u}} (s : S) (U : S.Opens) (hs : s ∈ U) :
    ⊤ ≤ (S.fromSpecResidueField s) ⁻¹ᵁ U := by
  intro x _
  change (S.fromSpecResidueField s) x ∈ U
  simpa only [Scheme.fromSpecResidueField_apply] using hs

/-- The tensor identification is fixed by the ordinary pullback unit on germs. -/
def residuePullbackType : Prop :=
  ∀ {S : Scheme.{u}} (s : S) (R : S.Modules),
    let g := S.fromSpecResidueField s
    let L := ModuleCat.extendScalars.{u,u,u} (S.residue s).hom
    ∃ e : L.obj (moduleAtPoint s R) ≅
        (spectrumSections (S.residueField s)).obj ((Scheme.Modules.pullback g).obj R),
      ∀ (U : S.Opens) (hs : s ∈ U) (x : R.val.obj (op U)),
        ((ModuleCat.extendRestrictScalarsAdj (S.residue s).hom).homEquiv _ _ e.hom)
          (TopCat.Presheaf.germ R.val.presheaf U s hs x) =
        ((Scheme.Modules.pullback g).obj R).val.map
          (homOfLE (top_le_residue_preimage s U hs)).op
          (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app R).app U x)

/-- This hypothesis applies to the spectrum of any field, including a bundled residue field. -/
def spectrumSectionsExactType : Prop :=
  ∀ (k : CommRingCat.{u}) [Subsingleton (Spec k)],
    PreservesFiniteLimits (sections (⊤ : (Spec k).Opens)) ∧
    PreservesFiniteColimits (sections (⊤ : (Spec k).Opens))

/-- A section complex cycle gives a section of the sheaf of cycles. -/
def sectionCyclesMap {S : Scheme.{u}} (U : S.Opens) (K : CochainComplex S.Modules ℤ) (n : ℤ) :
    ((K.sc n).map (sections U)).cycles ⟶ (sections U).obj (K.sc n).cycles :=
  (KernelFork.mapIsLimit _ (K.sc n).cyclesIsKernel (sections U)).lift
    (KernelFork.ofι _ ((K.sc n).map (sections U)).iCycles_g)

@[reassoc]
lemma sectionCyclesMap_i {S : Scheme.{u}} (U : S.Opens) (K : CochainComplex S.Modules ℤ) (n : ℤ) :
    sectionCyclesMap U K n ≫ (sections U).map (K.sc n).iCycles =
      ((K.sc n).map (sections U)).iCycles :=
  (KernelFork.mapIsLimit _ (K.sc n).cyclesIsKernel (sections U)).fac _ WalkingParallelPair.zero

/-- Take the class of a section of cycles in the sheaf cohomology. -/
def sectionClassMap {S : Scheme.{u}} (U : S.Opens) (K : CochainComplex S.Modules ℤ) (n : ℤ) :
    ((sections U).mapHomologicalComplex (.up ℤ) |>.obj K).homology n ⟶
      (sections U).obj (K.homology n) :=
  ((K.sc n).map (sections U)).descHomology
    (sectionCyclesMap U K n ≫ (sections U).map (K.sc n).homologyπ) (by
      have h : ((K.sc n).map (sections U)).toCycles ≫ sectionCyclesMap U K n =
          (sections U).map (K.sc n).toCycles := by
        rw [← cancel_mono ((sections U).map (K.sc n).iCycles), Category.assoc,
          sectionCyclesMap_i, ← Functor.map_comp]
        simp
      rw [← Category.assoc, h]
      change (sections U).map (K.sc n).toCycles ≫ (sections U).map (K.sc n).homologyπ =
        (0 : (sections U).obj (K.sc n).X₁ ⟶ (sections U).obj (K.sc n).homology)
      rw [← Functor.map_comp, ShortComplex.toCycles_comp_homologyπ, Functor.map_zero])

/-- The exact comparison on a raw complex has the class map as its forward arrow. -/
def sectionClassIsoType : Prop :=
  ∀ (k : CommRingCat.{u}) [Subsingleton (Spec k)]
    (K : CochainComplex (Spec k).Modules ℤ) (n : ℤ),
    ∃ e : (((sections ⊤).mapHomologicalComplex (.up ℤ)).obj K).homology n ≅
        (sections ⊤).obj (K.homology n),
      e.hom = sectionClassMap ⊤ K n ∧
        ((K.sc n).map (sections ⊤)).homologyπ ≫ e.hom =
          sectionCyclesMap ⊤ K n ≫ (sections ⊤).map (K.sc n).homologyπ

/-- Canonical computation of a right derived value on a bounded-below injective model. -/
def resolutionModelIso {C D : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
    [Category* D] [Abelian D] (F : C ⥤ D) [F.Additive] {M : C}
    (I : CochainComplex.Plus C) (ι : (stalkComplex C).obj M ⟶ I)
    (hι : QuasiIso ι.hom) (hI : ∀ i, Injective (I.obj.X i)) (q : ℕ) :
    (F.rightDerived q).obj M ≅
      ((F.mapHomologicalComplex (.up ℤ)).obj I.obj).homology (q : ℤ) :=
  (natRightDerivedIso F q).symm.app M ≪≫ intComputationIso F M I ι hι hI q

/-- The composite scalar restriction is taken along the structure map on global functions. -/
def globalScalarsIso {k : CommRingCat.{u}} {Y : Scheme.{u}} (b : Y ⟶ Spec k) :
    baseScalars b ⊤ ≅ ModuleCat.restrictScalars b.appTop.hom ⋙
      ModuleCat.restrictScalars (Scheme.ΓSpecIso k).inv.hom :=
  ModuleCat.restrictScalarsComp' _ _ _ (by
    have h : b.appLE ⊤ ⊤ le_top = b.appTop := (b.app_eq_appLE (U := ⊤)).symm
    rw [← CommRingCat.hom_comp, h])

/-- In every injective model, identify the two derived values by the termwise
section identification and the class map, retaining the coordinate-ring action. -/
def derivedGlobalSectionsType : Prop :=
  ∀ {k : CommRingCat.{u}} [Subsingleton (Spec k)] {Y : Scheme.{u}} (b : Y ⟶ Spec k)
    (N : Y.Modules) (q : ℕ),
    ∃ d : (baseCohomologyValue b ⊤ q).obj N ≅
        (spectrumSections k).obj ((higherDirectImageValue b q).obj N),
    ∀ (I : CochainComplex.Plus Y.Modules)
      (ι : (stalkComplex Y.Modules).obj N ⟶ I) (hι : QuasiIso ι.hom)
      (hI : ∀ i, Injective (I.obj.X i)),
    let P := Scheme.Modules.pushforward b
    let G := sections (⊤ : Y.Opens)
    let W := ModuleCat.restrictScalars b.appTop.hom
    let V := ModuleCat.restrictScalars (Scheme.ΓSpecIso k).inv.hom
    let J := (G.mapHomologicalComplex (.up ℤ)).obj I.obj
    let H := (P.mapHomologicalComplex (.up ℤ)).obj I.obj
    let e₀ := resolutionModelIso G I ι hι hI q
    let e₁ := resolutionModelIso P I ι hι hI q
    d.hom = (baseScalars b ⊤).map e₀.hom ≫ (globalScalarsIso b).hom.app _ ≫
        V.map (((J.sc (q : ℤ)).mapHomologyIso W).inv ≫
          sectionClassMap ⊤ H (q : ℤ) ≫ (sections ⊤).map e₁.inv)

end Specs.SchemeFoundations.ResiduePointModuleComparison
