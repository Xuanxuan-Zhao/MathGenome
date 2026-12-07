import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Topology.QuasiSeparated

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Specs.SchemeFoundations.FiniteTypeModuleExtension

/-- A subsheaf of modules, viewed as a subobject of the specified ambient module. -/
abbrev ModuleSubsheaf {S : Scheme.{u}} (F : S.Modules) :=
  SheafOfModules.Submodule (R := S.ringCatSheaf) F

/-- The restricted inclusion identifies the extension with the prescribed submodule. -/
def extend_finite_type_submodule : Prop :=
  ∀ (S : Scheme.{u}) [CompactSpace S] [QuasiSeparatedSpace S]
    (F : S.Modules) (_ : F.IsQuasicoherent)
    (U : S.Opens) (_ : IsCompact (U : Set S))
    (G : ModuleSubsheaf (F.restrict U.ι))
    (_ : G.toSheafOfModules.IsQuasicoherent) (_ : G.toSheafOfModules.IsFiniteType),
    ∃ H : ModuleSubsheaf F,
      H.toSheafOfModules.IsQuasicoherent ∧ H.toSheafOfModules.IsFiniteType ∧
      ∃ e : (Scheme.Modules.restrictFunctor U.ι).obj H.toSheafOfModules ≅ G.toSheafOfModules,
        e.hom ≫ G.ι = (Scheme.Modules.restrictFunctor U.ι).map H.ι

end Specs.SchemeFoundations.FiniteTypeModuleExtension
