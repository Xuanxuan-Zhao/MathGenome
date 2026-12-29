import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Sheaves
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Topology.Sheaves.SheafCondition.Sites
import Mathlib.Basic.Complex.Basic

noncomputable section
open CategoryTheory TopologicalSpace FourVolumes.AN05
universe u
namespace JointExpansions.AN19

/-- Scalar maps for a sheaf of possibly noncommutative rings, e.g. D_X. -/
structure CentralScalars {X : TopCat.{u}} (R : Rings X) where
  scalar : ∀ U : Opens X, ℂ →+* Scalars R U
  natural : ∀ {U V : Opens X} (i : V ⟶ U) (c : ℂ),
    R.obj.map i.op (scalar U c) = scalar V c
  central : ∀ (U : Opens X) (c : ℂ) (r : Scalars R U), Commute (scalar U c) r

namespace SheafSpec
variable {X : TopCat.{u}} {R : Rings X}

abbrev ComplexAlgebraSheaf (X : TopCat.{u}) := Σ R : Rings X, CentralScalars R
abbrev VectorSheaf (X : TopCat.{u}) := CategoryTheory.Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} ℂ)
abbrev LeftModules (R : Rings X) := Modules R

/-- On an open subspace, sections over V are sections on its open image. -/
abbrev ringOn (R : Rings X) (U : Opens X) : Rings ((Opens.toTopCat X).obj U) :=
  letI _h := U.isOpenEmbedding.functor_isContinuous
  (U.isOpenEmbedding.functor.sheafPushforwardContinuous RingCat
    (Opens.grothendieckTopology ((Opens.toTopCat X).obj U)) (Opens.grothendieckTopology X)).obj R

def restrictModules (R : Rings X) (U : Opens X) : Modules R ⥤ Modules (ringOn R U) :=
  letI _h := U.isOpenEmbedding.functor_isContinuous
  SheafOfModules.pushforward (F := U.isOpenEmbedding.functor) (R := R) (𝟙 (ringOn R U))

abbrev restrictSection (M : Modules R) {U V : Opens X} (h : V ≤ U) := FourVolumes.AN05.restrict M h
abbrev locallyGenerated (M : Modules R) := FourVolumes.AN05.locallyFG M
abbrev locallyPresented (M : Modules R) := FourVolumes.AN05.finitelyPresented M
abbrev isCoherent (M : Modules R) := FourVolumes.AN05.coherent M

abbrev ringStalk (R : Rings X) (x : X) := TopCat.Presheaf.stalk R.obj x
abbrev moduleStalk (M : Modules R) (x : X) := TopCat.Presheaf.stalk M.val.presheaf x
abbrev vectorStalk (F : VectorSheaf X) (x : X) := TopCat.Presheaf.stalk F.obj x

def moduleSupport (M : Modules R) : Set X := {x | Nontrivial ↥(moduleStalk M x)}
def vectorSupport (F : VectorSheaf X) : Set X := {x | Nontrivial ↥(vectorStalk F x)}

abbrev ModuleCochains (R : Rings X) := CochainComplex (Modules R) ℤ
abbrev VectorCochains (X : TopCat.{u}) := CochainComplex (VectorSheaf X) ℤ

/-- The module structure uses the filtered colimit action on germs. -/
def stalkModule (M : Modules R) (x : X) : ModuleCat.{u} (ringStalk R x) :=
  ModuleCat.of (ringStalk R x) ↥(moduleStalk M x)

def scalarsOn (s : CentralScalars R) (U : Opens X) : CentralScalars (ringOn R U) where
  scalar V := s.scalar (U.isOpenEmbedding.functor.obj V)
  natural i c := s.natural (U.isOpenEmbedding.functor.map i) c
  central V c r := s.central (U.isOpenEmbedding.functor.obj V) c r

def restrictVectors (X : TopCat.{u}) (U : Opens X) :
    VectorSheaf X ⥤ VectorSheaf ((Opens.toTopCat X).obj U) :=
  letI _h := U.isOpenEmbedding.functor_isContinuous
  U.isOpenEmbedding.functor.sheafPushforwardContinuous (ModuleCat ℂ)
    (Opens.grothendieckTopology ((Opens.toTopCat X).obj U)) (Opens.grothendieckTopology X)
-- Binding types
def ComplexAlgebraSheafType := type_of% (@ComplexAlgebraSheaf.{u})
def VectorSheafType := type_of% (@VectorSheaf.{u})
def LeftModulesType := type_of% (@LeftModules.{u})
def ringOnType := type_of% (@ringOn.{u})
def restrictModulesType := type_of% (@restrictModules.{u})
def restrictSectionType := type_of% (@restrictSection.{u})
def locallyGeneratedType := type_of% (@locallyGenerated.{u})
def locallyPresentedType := type_of% (@locallyPresented.{u})
def isCoherentType := type_of% (@isCoherent.{u})
def ringStalkType := type_of% (@ringStalk.{u})
def moduleStalkType := type_of% (@moduleStalk.{u})
def vectorStalkType := type_of% (@vectorStalk.{u})
def moduleSupportType := type_of% (@moduleSupport.{u})
def vectorSupportType := type_of% (@vectorSupport.{u})
def ModuleCochainsType := type_of% (@ModuleCochains.{u})
def VectorCochainsType := type_of% (@VectorCochains.{u})
def stalkModuleType := type_of% (@stalkModule.{u})
def scalarsOnType := type_of% (@scalarsOn.{u})
def restrictVectorsType := type_of% (@restrictVectors.{u})

end SheafSpec
end JointExpansions.AN19
