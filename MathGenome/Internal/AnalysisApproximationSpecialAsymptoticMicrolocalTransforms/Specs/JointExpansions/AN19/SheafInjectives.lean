import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SheafData
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

open CategoryTheory TopologicalSpace FourVolumes.AN05
universe u
namespace JointExpansions.AN19.InjectiveSpec
open SheafSpec

def modulesEnough : Prop :=
  ∀ {X : TopCat.{u}} (R : Rings X), EnoughInjectives (LeftModules R)

def vectorsEnough : Prop :=
  ∀ (X : TopCat.{u}), EnoughInjectives (VectorSheaf X)

def modulesRestrict : Prop :=
  ∀ {X : TopCat.{u}} (R : Rings X) (U : Opens X),
    (restrictModules R U).PreservesInjectiveObjects

def vectorsRestrict : Prop :=
  ∀ (X : TopCat.{u}) (U : Opens X),
    (restrictVectors X U).PreservesInjectiveObjects

end JointExpansions.AN19.InjectiveSpec
