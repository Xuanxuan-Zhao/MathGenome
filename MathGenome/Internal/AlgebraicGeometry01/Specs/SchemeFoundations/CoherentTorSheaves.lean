import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CoherentModules
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.LineBundles
import MathGenome.Internal.CommutativeAlgebraDeepening.Specs.CommutativeAlgebraNotes.Intersection.IsolatedTorSupport

open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.CoherentTorSheaves

open Specs.SchemeFoundations.AffineModuleOperations (sectionsOn)
open Specs.SchemeFoundations.CoherentModules (IsCoherent)
open SchemeFoundations.LineBundleSpecs (ModuleStalk)
open CommutativeAlgebraNotes.Intersection.IsolatedTorSupport.Specs (Tor)

def ExistsTorSheaf : Prop :=
  ∀ {P : Scheme.{u}} [IsLocallyNoetherian P] (F G : P.Modules) (q : ℕ),
    IsCoherent F → IsCoherent G →
    ∃ T : P.Modules, IsCoherent T ∧
      (∀ W : P.Opens, IsAffineOpen W →
        let sections := sectionsOn P W
        Nonempty (sections.obj T ≃ₗ[Γ(P, W)] Tor (sections.obj F) (sections.obj G) q)) ∧
      (∀ x : P, Nonempty (ModuleStalk T x ≃ₗ[P.presheaf.stalk x]
        Tor (ModuleCat.of (P.presheaf.stalk x) (ModuleStalk F x))
          (ModuleCat.of (P.presheaf.stalk x) (ModuleStalk G x)) q))

end Specs.SchemeFoundations.CoherentTorSheaves
