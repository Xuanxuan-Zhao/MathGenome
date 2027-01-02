import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_2
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Shift
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableExact
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableExact_Additivity

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open JointGeometry.StableModels.Specs JointGeometry.StableModels.SuspensionGeometry.Specs
universe u
namespace IndexGeometry.TOP05.TriangleSpec
open Sequential Spaces

def adjunction : Prop :=
  ∀ (X : BasedSpace.{u}), basedCells X → ∃ h : IsCGWH X,
    ∀ F : SequentialSpectrum.{u}, isOmegaSpectrum F →
      ∃ e : Classes X (F.obj.stage 0) ≃ stableMap (suspensionSpectrumOf ⟨X,h⟩) F,
        ∀ a : BasedMap X (F.obj.stage 0),
          e (Quotient.mk _ a) = stableLocalization.map ⟨suspensionSpectrumExtension a⟩

def suspensionEquivalence : Prop :=
  ∃ e : stableCategory.{u} ≌ stableCategory.{u},
    Nonempty ((suspensionFunctor ⋙ stableLocalization) ≅ stableLocalization ⋙ e.functor) ∧
    Nonempty ((forwardShiftFunctor ⋙ stableLocalization) ≅ stableLocalization ⋙ e.functor)

def additive : Prop := JointGeometry.StableExact.Additivity.Specs.Expected.stablePreadditive.{u}

abbrev L := stableLocalization.{u}

/-- Each adjacent pair is tested in both variances. The three pairs repeat
under the suspension equivalence, with signs immaterial for exactness. -/
def pair [Preadditive (stableCategory.{u})] {A B C : stableCategory.{u}}
    (f : A ⟶ B) (g : B ⟶ C) : Prop :=
  ∀ T : stableCategory.{u},
    Function.Exact (fun a : C ⟶ T => g ≫ a) (fun b : B ⟶ T => f ≫ b) ∧
    Function.Exact (fun a : T ⟶ A => a ≫ f) (fun b : T ⟶ B => b ≫ g)

def exactness : Prop :=
  ∀ p : Preadditive (stableCategory.{u}), letI := p
    ∀ {E F : ConvenientSpectrum.{u}} (f : E ⟶ F),
      let i := L.map (convenientCofiberInclusion f)
      let d := L.map (convenientBoundary f)
      pair (L.map f) i ∧ pair i d ∧ pair d (L.map (convenientSuspendedMap f))

def spheres : Prop :=
  ∃ S : ConvenientSpectrum.{u}, S.obj = sphereSpectrum ∧
    ∃ p : Preadditive (stableCategory.{u}), letI := p
      ∀ j : ℤ, ∃ e : ∀ E : ConvenientSpectrum.{u},
        (L.obj (convenientShift j S) ⟶ L.obj E) ≃+ stablePi E.obj j,
        ∀ {E F} (f : E ⟶ F) a, e F (a ≫ L.map f) = stablePiMap f.hom j (e E a)

def freeMap {X Y : Objects.{u}} (f : BasedMap X.val Y.val) :
    suspensionSpectrumOf X ⟶ suspensionSpectrumOf Y :=
  ⟨suspensionSpectrumExtension (E := suspensionSpectrum Y.val) f⟩

/-- Suspension and cone comparisons use the original interval orientation at level zero. -/
def freeCofiber : Prop :=
  ∀ {X Y : Objects.{u}} (f : BasedMap X.val Y.val),
    ∃ (hc : IsCGWH (mappingCone f)) (p : BasedMap (mappingCone f) (suspension X.val)),
      CofiberSpec.Boundary f p ∧
      let A : Objects := ⟨suspension X.val, suspension_isCGWH _ X.property⟩
      let C : Objects := ⟨mappingCone f,hc⟩
      let g := freeMap (X := X) (Y := Y) f
      ∃ (s : suspensionSpectrumOf A ≅ convenientSuspension (suspensionSpectrumOf X))
        (c : suspensionSpectrumOf C ≅ convenientMappingCofiber g),
        (∀ x, s.hom.hom.level 0 x = x) ∧
        freeMap (X := Y) (Y := C) (coneInclusion f) ≫ c.hom = convenientCofiberInclusion g ∧
        freeMap (X := C) (Y := A) p ≫ s.hom = c.hom ≫ convenientBoundary g

end IndexGeometry.TOP05.TriangleSpec
