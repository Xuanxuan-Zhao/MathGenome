import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SheafInjectives
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.Algebra.Homology.Factorizations.CM5a
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Topology.VectorBundle.Hom

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Manifold Bundle
universe u v
namespace JointExpansions.AN19.MicroSpec
open SheafSpec
local instance vecFiltered : PreservesFilteredColimits (forget (ModuleCat.{u} ℂ)) :=
  inferInstanceAs (PreservesFilteredColimits (forget₂ (ModuleCat.{u} ℂ) AddCommGrpCat.{u} ⋙ forget _))
variable {X : TopCat.{u}}

/-- Intersect each neighborhood with the open complement of the support. -/
def cut (D : Opens X) : Opens X ⥤ Opens X where
  obj U := U ⊓ D
  map i := homOfLE (inf_le_inf i.le le_rfl)

def restriction (D : Opens X) (F : X.Presheaf (ModuleCat.{u} ℂ)) :
    F ⟶ (cut D).op ⋙ F where
  app U := F.map (show (cut D).obj (unop U) ⟶ unop U from homOfLE inf_le_left).op
  naturality := by
    intro U V i
    dsimp
    rw [← F.map_comp, ← F.map_comp]
    congr 1

/-- Kernel presheaf of sections vanishing on D. -/
def supported (D : Opens X) :
    X.Presheaf (ModuleCat.{u} ℂ) ⥤ X.Presheaf (ModuleCat.{u} ℂ) where
  obj F := kernel (restriction D F)
  map {F G} f := kernel.map _ _ f (Functor.whiskerLeft (cut D).op f) (by
    ext1 U
    exact f.naturality _)
  map_id F := by apply (cancel_mono (kernel.ι _)).mp; simp
  map_comp f g := by apply (cancel_mono (kernel.ι _)).mp; simp

instance (D : Opens X) : (supported D).PreservesZeroMorphisms where
  map_zero _ _ := by simp [supported]; rfl

def supportedStalk (D : Opens X) (x : X) : VectorSheaf X ⥤ ModuleCat.{u} ℂ :=
  sheafToPresheaf _ _ ⋙ supported D ⋙ TopCat.Presheaf.stalkFunctor _ x

instance (D : Opens X) (x : X) : (supportedStalk D x).PreservesZeroMorphisms := by
  unfold supportedStalk
  constructor
  intro A B
  change (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} ℂ) x).map ((supported D).map (0 : A.obj ⟶ B.obj)) = 0
  simp; rfl

variable [EnoughInjectives (VectorSheaf X)]
/-- A bounded below complex of injectives quasi-isomorphic to K. -/
def resolution (K : VectorCochains X) (b : ℤ) [K.IsStrictlyGE b] :=
  (CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective K b).choose

/-- Stalk cohomology with closed support Z. Taking the interior of its
complement also permits sets closed only near x, by using their closure.
This does not change the support germ for local continuous tests. -/
def localCohomology (K : VectorCochains X) (b : ℤ) [K.IsStrictlyGE b]
    (Z : Set X) (x : X) (q : ℤ) : ModuleCat.{u} ℂ :=
  let D : Opens X := ⟨interior Zᶜ, isOpen_interior⟩
  (((supportedStalk D x).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (resolution K b)).homology q

variable (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) 1 X]

abbrev Cotangent (X : TopCat.{u}) [ChartedSpace E X] :=
  Bundle.TotalSpace (E →L[ℝ] ℝ)
    (fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] Bundle.Trivial X ℝ x)

/-- A local test is represented by a function on X with arbitrary values
outside its neighborhood of regularity. No condition excludes the zero section. -/
def microsupport (K : VectorCochains X) (b : ℤ) [K.IsStrictlyGE b] :
    Set (Cotangent E X) :=
  {p | ¬ ∃ W : Set (Cotangent E X), IsOpen W ∧ p ∈ W ∧
    ∀ (x : X) (φ : X → ℝ), ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 φ x →
      (⟨x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ x⟩ : Cotangent E X) ∈ W →
      ∀ q : ℤ, IsZero (localCohomology K b {y | φ x ≤ φ y} x q)}

def sheafMicrosupport (F : VectorSheaf X) : Set (Cotangent E X) :=
  microsupport E ((CochainComplex.singleFunctor _ 0).obj F) 0

def sheafLocalCohomology (F : VectorSheaf X) (Z : Set X) (x : X) (q : ℤ) :=
  localCohomology ((CochainComplex.singleFunctor _ 0).obj F) 0 Z x q

def supportedStalkType := type_of% (@supportedStalk.{u})
def resolutionType := type_of% (@resolution.{u})
def localCohomologyType := type_of% (@localCohomology.{u})
def sheafLocalCohomologyType := type_of% (@sheafLocalCohomology.{u})
def CotangentType := type_of% (@Cotangent.{u, v})
def microsupportType := type_of% (@microsupport.{u, v})
def sheafMicrosupportType := type_of% (@sheafMicrosupport.{u, v})

end JointExpansions.AN19.MicroSpec
