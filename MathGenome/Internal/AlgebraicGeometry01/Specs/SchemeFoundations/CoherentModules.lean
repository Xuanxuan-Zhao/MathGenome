import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AffineModuleOperations
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClosedSubschemes
import Mathlib.AlgebraicGeometry.Noetherian

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.CoherentModules

noncomputable section

open AffineModuleOperations (sectionsOn)
open ClosedSubschemes (idealSections)

/-- The sheaf of modules is locally finite type, and every finite list of
sections on every open has a locally finite type sheaf of relations. -/
def IsCoherent {X : Scheme.{u}} (M : X.Modules) : Prop :=
  SheafOfModules.IsFiniteType M ∧
    ∀ (U : X.Opens) (n : ℕ)
      (f : (SheafOfModules.free (R := U.toScheme.ringCatSheaf) (ULift.{u} (Fin n)) :
        U.toScheme.Modules) ⟶ M.restrict U.ι),
      SheafOfModules.IsFiniteType (R := U.toScheme.ringCatSheaf)
        (kernel (C := U.toScheme.Modules) f)

def IsCoherentType := ∀ {X : Scheme.{u}}, X.Modules → Prop

/-- Finite associated modules on the members of an affine open cover. -/
def HasFiniteAffineCover {X : Scheme.{u}} (M : X.Modules) : Prop :=
  ∃ (ι : Type u) (U : ι → X.Opens) (_ : IsOpenCover U)
    (hU : ∀ i, IsAffineOpen (U i)),
    ∀ i, ∃ N : ModuleCat.{u} Γ(X, U i), Module.Finite Γ(X, U i) N ∧
      Nonempty (tilde N ≅ M.restrict (hU i).fromSpec)

/-- On every affine, the associated sheaf of its actual module of sections
identifies canonically with the restriction, and that module is finite. -/
def HasFiniteAffineSections {X : Scheme.{u}} (M : X.Modules) : Prop :=
  ∀ (U : X.Opens) (hU : IsAffineOpen U),
    IsIso (M.restrict hU.fromSpec).fromTildeΓ ∧
      Module.Finite Γ(X, U) ((sectionsOn X U).obj M)

def coherent_iff_finite_affine_cover : Prop :=
  ∀ (X : Scheme.{u}) [IsLocallyNoetherian X] (M : X.Modules),
    IsCoherent M ↔ HasFiniteAffineCover M

def coherent_iff_finite_affine_sections : Prop :=
  ∀ (X : Scheme.{u}) [IsLocallyNoetherian X] (M : X.Modules),
    IsCoherent M ↔ HasFiniteAffineSections M

def coherent_structure_sheaf : Prop :=
  ∀ (X : Scheme.{u}) [IsLocallyNoetherian X],
    IsCoherent (SheafOfModules.unit X.ringCatSheaf : X.Modules)

def coherent_kernel_cokernel : Prop :=
  ∀ {X : Scheme.{u}} [IsLocallyNoetherian X] {M N : X.Modules} (f : M ⟶ N),
    IsCoherent M → IsCoherent N → IsCoherent (kernel f) ∧ IsCoherent (cokernel f)

def coherent_extension : Prop :=
  ∀ {X : Scheme.{u}} [IsLocallyNoetherian X] (S : ShortComplex X.Modules),
    S.ShortExact → IsCoherent S.X₁ → IsCoherent S.X₃ → IsCoherent S.X₂

/-- The defining ideal acts by zero on the module sheaf. -/
def IsAnnihilated {X : Scheme.{u}} (I : X.IdealSheafData) (M : X.Modules) : Prop :=
  ∀ (U : X.Opens) (a : Γ(X, U)), a ∈ idealSections I U →
    ∀ s : Γ(M, U), a • s = 0

def closed_pushforward_exact : Prop :=
  ∀ {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] [IsLocallyNoetherian X],
    PreservesFiniteLimits (Scheme.Modules.pushforward i) ∧
    PreservesFiniteColimits (Scheme.Modules.pushforward i)

def closed_pushforward_coherent : Prop :=
  ∀ {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] [IsLocallyNoetherian X]
    (M : Z.Modules), IsCoherent M → IsCoherent ((Scheme.Modules.pushforward i).obj M)

def closed_pushforward_image : Prop :=
  ∀ {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] [IsLocallyNoetherian X],
    (∀ {M N : Z.Modules}, IsCoherent M → IsCoherent N →
      Function.Bijective (fun f : M ⟶ N => (Scheme.Modules.pushforward i).map f)) ∧
    ∀ F : X.Modules, (∃ M : Z.Modules, IsCoherent M ∧
        Nonempty ((Scheme.Modules.pushforward i).obj M ≅ F)) ↔
      IsCoherent F ∧ IsAnnihilated i.ker F

end

end Specs.SchemeFoundations.CoherentModules
