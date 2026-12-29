import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C06_OKA
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Resolution
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.CompactSections
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous

noncomputable section
open Topology CategoryTheory TopologicalSpace Opposite
universe u
namespace FourVolumes.AN05.ClosedPush
open Godement
variable {X Y : TopCat.{u}}

abbrev push (f : X ⟶ Y) := TopCat.Sheaf.pushforward AddCommGrpCat.{u} f

instance (f : X ⟶ Y) : (push f).Additive := ⟨by intros; rfl⟩

abbrev modules (f : X ⟶ Y) {R : Rings Y} {Q : Rings X} (q : R ⟶ directImage f Q) :
    Modules Q ⥤ Modules R :=
  SheafOfModules.pushforward (F := Opens.map f) (R := Q) (S := R) q

def coherentType : Prop :=
  ∀ {X Y : TopCat.{u}} {A : ComplexSpace X} {B : ComplexSpace Y}
    (f : HolomorphicMorphism A B), ClosedImmersion f →
    ∀ F : Modules A.ring, coherent F → coherent ((modules f.map f.pull).obj F)

def exactType : Prop :=
  ∀ {X Y : TopCat.{u}} (f : X ⟶ Y), IsClosedEmbedding f →
    ∀ S : ShortComplex (AbSheaf X), S.ShortExact → (S.map (push f)).ShortExact

def cohomologyType : Prop :=
  ∀ {X Y : TopCat.{u}} (f : X ⟶ Y), IsClosedEmbedding f →
    ∀ (A : AbSheaf X) (n : ℕ), Nonempty ((H Y n).obj (directImage f A) ≅ (H X n).obj A)

def overSet (f : X ⟶ Y) (K : Set Y) : TopCat.of (f ⁻¹' K) ⟶ TopCat.of K :=
  TopCat.ofHom ⟨fun x => ⟨f x.val,x.property⟩,
    (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

def compactType : Prop :=
  ∀ {X Y : TopCat.{u}} (f : X ⟶ Y), IsClosedEmbedding f →
    ∀ (K : Set Y) (A : AbSheaf X),
      IsClosedEmbedding (overSet f K) ∧
      Nonempty (inverseImage K (directImage f A) ≅
        directImage (overSet f K) (inverseImage (f ⁻¹' K) A)) ∧
      ∀ n : ℕ, Nonempty ((H (TopCat.of K) n).obj (inverseImage K (directImage f A)) ≅
        (H (TopCat.of (f ⁻¹' K)) n).obj (inverseImage (f ⁻¹' K) A))
end FourVolumes.AN05.ClosedPush
