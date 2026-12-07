import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ChowCycleGroups
import Mathlib.LinearAlgebra.TensorProduct.Quotient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry TensorProduct

universe u

namespace SchemeFoundations.CartierRestrictionStalkSpecs

open ChowCycleSpecs (ModuleStalk IsCoherent closedModule reducedClosureIdeal)
open Specs.SchemeFoundations.AffineModuleOperations (sectionsOn)
open DivisorSpecs (EffectiveCartier)

noncomputable section

variable {X Y : Scheme.{u}}

/-- Stalks carry the action of the chart ring through the germ homomorphism. -/
def affineStalkGerm (F : X.Modules) (U : X.Opens) (x : U) :
    letI := X.presheaf.algebra_section_stalk x
    letI := Module.compHom (ModuleStalk F x.1) (algebraMap Γ(X, U) (X.presheaf.stalk x.1))
    (sectionsOn X U).obj F →ₗ[Γ(X, U)] ModuleStalk F x.1 := by
  letI := X.presheaf.algebra_section_stalk x
  letI := Module.compHom (ModuleStalk F x.1) (algebraMap Γ(X, U) (X.presheaf.stalk x.1))
  exact
    { toFun := F.presheaf.germ U x.1 x.2
      map_add' := map_add (ConcreteCategory.hom (F.presheaf.germ U x.1 x.2))
      map_smul' := PresheafOfModules.germ_smul F.val x.1 U x.2 }

def AffineStalkModule : Prop :=
  ∀ {X : Scheme.{u}} (F : X.Modules) [F.IsQuasicoherent]
    (U : X.affineOpens) (x : U.1),
    letI := X.presheaf.algebra_section_stalk x
    letI := Module.compHom (ModuleStalk F x.1) (algebraMap Γ(X, U.1) (X.presheaf.stalk x.1))
    IsLocalizedModule (U.2.primeIdealOf x).asIdeal.primeCompl (affineStalkGerm F U.1 x)

/-- The tensor is over the target stalk, using the actual homomorphism on local rings. -/
def PullbackStalkTensor : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) (F : Y.Modules) [F.IsQuasicoherent] (x : X),
    letI := (f.stalkMap x).hom.toAlgebra
    Nonempty (ModuleStalk ((Scheme.Modules.pullback f).obj F) x ≃ₗ[X.presheaf.stalk x]
      (X.presheaf.stalk x) ⊗[Y.presheaf.stalk (f x)] ModuleStalk F (f x))

def CoherentStalkFinite : Prop :=
  ∀ {X : Scheme.{u}} [IsLocallyNoetherian X] (F : X.Modules),
    IsCoherent F → ∀ x : X, Module.Finite (X.presheaf.stalk x) (ModuleStalk F x)

def CoherentPullback : Prop :=
  ∀ {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) (F : Y.Modules), IsCoherent F → IsCoherent ((Scheme.Modules.pullback f).obj F)

abbrev chartIdealStalk (I : X.IdealSheafData) (U : X.affineOpens) (x : U.1) :
    Ideal (X.presheaf.stalk x.1) :=
  (I.ideal U).map (X.presheaf.germ U.1 x.1 x.2).hom

def ClosedImmersionStalkKer : Prop :=
  ∀ {X : Scheme.{u}} (I : X.IdealSheafData) (z : I.subscheme)
    (U : X.affineOpens) (hz : I.subschemeι z ∈ U.1),
    RingHom.ker (I.subschemeι.stalkMap z).hom = chartIdealStalk I U ⟨I.subschemeι z, hz⟩

def ReducedClosureIdealOnChart : Prop :=
  ∀ {X : Scheme.{u}} (U : X.affineOpens) (y : U.1),
    (reducedClosureIdeal y.1).ideal U = (U.2.primeIdealOf y).asIdeal

/-- Includes points off the closed subscheme, where the ambient stalk has length zero. -/
def ClosedSubschemeStalkLength : Prop :=
  ∀ {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) (x : U.1),
    Module.length (X.presheaf.stalk x.1) (ModuleStalk (closedModule I.subschemeι) x.1) =
      Module.length (X.presheaf.stalk x.1) ((X.presheaf.stalk x.1) ⧸ chartIdealStalk I U x) ∧
    (x.1 ∉ Set.range I.subschemeι → Subsingleton (ModuleStalk (closedModule I.subschemeι) x.1))

/-- Multiplication by the germ of the equation in the ambient stalk. -/
def germMul (F : X.Modules) (U : X.affineOpens) (x : U.1) (t : Γ(X, U.1)) :
    ModuleStalk F x.1 →ₗ[X.presheaf.stalk x.1] ModuleStalk F x.1 :=
  LinearMap.lsmul _ _ (X.presheaf.germ U.1 x.1 x.2 t)

def ClosedPullbackStalkQuotient : Prop :=
  ∀ {X : Scheme.{u}} (I : EffectiveCartier X) (F : X.Modules) [F.IsQuasicoherent]
    (U : X.affineOpens) (t : Γ(X, U.1)), I.val.ideal U = Ideal.span {t} →
    ∀ x : U.1,
      let P := (Scheme.Modules.pushforward I.val.subschemeι).obj
        ((Scheme.Modules.pullback I.val.subschemeι).obj F)
      Nonempty (ModuleStalk P x.1 ≃ₗ[X.presheaf.stalk x.1]
        ((ModuleStalk F x.1) ⧸ LinearMap.range (germMul F U x t))) ∧
      (x.1 ∉ Set.range I.val.subschemeι → Subsingleton (ModuleStalk P x.1))

end

end SchemeFoundations.CartierRestrictionStalkSpecs
