import Mathlib.CategoryTheory.Localization.StructuredArrow
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomExteriorLeftStageNaturality

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network.DiagramComparison
open BottSpaceSpec ThomFunctorSpec Filtration Filtration.Reedy
open OrthogonalComparison OrthogonalSpec ConvolutionSpec
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open JointGeometry.StableModels.Specs JointGeometry.StableModels.SuspensionGeometry.Specs
open JointGeometry.StableExcision.Specs StableConesSpec
open Localization.Construction
set_option linter.unusedSectionVars false
local notation "J₀" => Filtration.Index
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 260000
section
variable {U V U' V' : ConvenientSpectrum.{0}} {f : U ⟶ V} {g : U' ⟶ V'}

theorem cone_identity (f : U ⟶ V) (e : f ≫ 𝟙 V = 𝟙 U ≫ f) :
    onCone _ _ e = 𝟙 _ := by
  obtain ⟨_,_,p,_⟩ := Triangles.spheres.{0}
  let := StableCones.reflectionIso f
  apply ObjectProperty.hom_ext _
  apply (cancel_epi (reflection f)).mp
  rw [onCone_fac]
  change _ = reflection f ≫ 𝟙 _
  have h : cofiberMap (𝟙 U.obj) (𝟙 V.obj)
      (show f.hom ≫ (𝟙 V.obj) = (𝟙 U.obj) ≫ f.hom from congrArg (fun t => t.hom) e) = 𝟙 _ := by
    apply SpectrumMap.ext
    intro n x
    refine Quot.inductionOn x ?_
    rintro (x|⟨s,x⟩) <;> rfl
  exact (congrArg (· ≫ reflection f) h).trans ((Category.id_comp _).trans (Category.comp_id _).symm)

theorem cone_weak (a : U ⟶ U') (b : V ⟶ V') (h : f ≫ b = a ≫ g)
    (ha : convenientStableEquivalence a) (hb : convenientStableEquivalence b) :
    convenientStableEquivalence (onCone a b h) := by
  obtain ⟨_,_,p,_⟩ := Triangles.spheres.{0}
  intro j
  let := StableCones.reflectionIso f
  let := StableCones.reflectionIso g
  let P := stablePiFunctor j
  have hi := Triangles.coneEquivalence a b
    (show f.hom ≫ b.hom = a.hom ≫ g.hom from congrArg (fun t => t.hom) h) ha hb j
  change IsIso (P.map (cofiberMap a.hom b.hom (show f.hom ≫ b.hom = a.hom ≫ g.hom from congrArg (fun t => t.hom) h))) at hi
  change IsIso (P.map (onCone a b h).hom)
  have iso : IsIso (P.map (reflection f) ≫ P.map (onCone a b h).hom) := by
    rw [← P.map_comp,onCone_fac,P.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_left (P.map (reflection f)) _

theorem cone_congr {a a' : U ⟶ U'} {b b' : V ⟶ V'}
    {h : f ≫ b = a ≫ g} {k : f ≫ b' = a' ≫ g}
    (e : a = a') (l : b = b') : onCone a b h = onCone a' b' k := by
  subst a'
  subst b'
  rfl
end
namespace Transfer
set_option maxHeartbeats 800000
local notation "Sq" => CategoryTheory.Arrow
open Enriched
abbrev Spec₀ := ConvenientSpectrum.{0}

def cofib : Sq Spec₀ ⥤ H where
  obj A := L.obj (convenientMappingCofiber A.hom)
  map f := L.map (onCone f.left f.right f.w.symm)
  map_id A := by
    rw [← L.map_id]
    exact congrArg L.map (cone_identity A.hom _)
  map_comp f g := by
    obtain ⟨_,_,p,_⟩ := Triangles.spheres.{0}
    rw [← L.map_comp,onCone_comp]
    rfl

abbrev into (A : Sq Spec₀) := L.map (convenientCofiberInclusion A.hom)
abbrev exitMap (A : Sq Spec₀) := L.map (convenientBoundary A.hom)

theorem into_map {A B : Sq Spec₀} (u : A ⟶ B) :
    into A ≫ cofib.map u = L.map u.right ≫ into B := by
  obtain ⟨_,_,p,_⟩ := Triangles.spheres.{0}
  change L.map _ ≫ L.map (onCone _ _ _) = L.map _ ≫ L.map _
  rw [← L.map_comp,← L.map_comp,onCone_inc]

theorem map_exit {A B : Sq Spec₀} (u : A ⟶ B) :
    cofib.map u ≫ exitMap B = exitMap A ≫ (suspensionFunctor ⋙ L).map u.left := by
  obtain ⟨_,_,p,_⟩ := Triangles.spheres.{0}
  change L.map (onCone _ _ _) ≫ L.map _ = L.map _ ≫ L.map (convenientSuspendedMap u.left)
  rw [← L.map_comp,← L.map_comp,onCone_bd]

theorem invert {A B : Sq Spec₀} (u : A ⟶ B)
    (a : convenientStableEquivalence u.left) (b : convenientStableEquivalence u.right) :
    IsIso (cofib.map u) :=
  Sequential.stableEquivalences.Q_inverts _ (cone_weak u.left u.right u.w.symm a b)
namespace Joint
open HomotopicalAlgebra
open CategoryTheory.Arrow (homMk homMk')
set_option backward.defeqAttrib.useBackward true

variable {A T : Sq Spec₀}

def Fits (r : L.obj A.right ⟶ L.obj T.right) (s : cofib.obj A ⟶ cofib.obj T) : Prop :=
  ∃ t : cofib.obj A ⟶ L.obj T.right, into A ≫ t = r ∧ t ≫ into T = s

def pointwise : MorphismProperty (Sq Spec₀) := fun _ _ u =>
  convenientStableEquivalence u.left ∧ convenientStableEquivalence u.right

abbrev Q := pointwise.Q

theorem left_inv : pointwise.IsInvertedBy (CategoryTheory.Arrow.leftFunc ⋙ L) :=
  fun _ _ u h => Sequential.stableEquivalences.Q_inverts u.left h.1
theorem right_inv : pointwise.IsInvertedBy (CategoryTheory.Arrow.rightFunc ⋙ L) :=
  fun _ _ u h => Sequential.stableEquivalences.Q_inverts u.right h.2
theorem cone_inv : pointwise.IsInvertedBy cofib :=
  fun _ _ u h => invert u h.1 h.2

def Left : pointwise.Localization ⥤ H := lift _ left_inv
def Right : pointwise.Localization ⥤ H := lift _ right_inv
def Cone : pointwise.Localization ⥤ H := lift _ cone_inv

def Left_mapSpec : Prop := ∀ {A T : Sq Spec₀} (u : A ⟶ T), Left.map (Q.map u) = L.map u.left
def Right_mapSpec : Prop := ∀ {A T : Sq Spec₀} (u : A ⟶ T), Right.map (Q.map u) = L.map u.right
def Cone_mapSpec : Prop := ∀ {A T : Sq Spec₀} (u : A ⟶ T), Cone.map (Q.map u) = cofib.map u

def localized_liftSpec : Prop :=
  ∀ [Preadditive H] {A T : Sq Spec₀} (f g : Q.obj A ⟶ Q.obj T), Left.map f = Left.map g →
    ∃ t : cofib.obj A ⟶ L.obj T.right, into A ≫ t = Right.map f - Right.map g ∧
      t ≫ into T = Cone.map f - Cone.map g

end Joint
end Transfer
end IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network.DiagramComparison
