import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CoherentModules
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.LineBundles
import MathGenome.Internal.CommutativeAlgebraDeepening.Specs.CommutativeAlgebraNotes.Intersection.IsolatedTorSupport
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Separated

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.IntersectionDiagonalTor

open _root_.SchemeFoundations.LineBundleSpecs (ModuleStalk tensor)
open _root_.Specs.SchemeFoundations.CoherentModules (IsCoherent)
open _root_.AdvCommAlg.Koszul (homology listIdeal)
open CommutativeAlgebraNotes.Intersection.IsolatedTorSupport.Specs (Tor)

/-- At a diagonal point, a regular sequence generating the ideal of the diagonal
computes ordinary Tor on the original scheme, with scalars restricted along the
diagonal stalk map. -/
def diagonalHomologyEquivType : Prop :=
  ∀ {k : Type u} [Field k] {P : Scheme.{u}} (p : P ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [IsSeparated p] (F G : P.Modules), IsCoherent F → IsCoherent G →
    ∀ x : P,
      let δ := pullback.diagonal p
      let A := (pullback p p).presheaf.stalk (δ x)
      let B := P.presheaf.stalk x
      let E := tensor ((Scheme.Modules.pullback (pullback.fst p p)).obj F)
        ((Scheme.Modules.pullback (pullback.snd p p)).obj G)
      ∀ z : List A, RingTheory.Sequence.IsRegular A z →
        listIdeal z = RingHom.ker (δ.stalkMap x).hom →
        ∀ q : ℕ,
          letI : Module A (Tor (ModuleCat.of B (ModuleStalk F x))
              (ModuleCat.of B (ModuleStalk G x)) q) :=
            Module.compHom _ (δ.stalkMap x).hom
          Nonempty (homology (ModuleStalk E (δ x)) z q ≃ₗ[A]
            Tor (ModuleCat.of B (ModuleStalk F x)) (ModuleCat.of B (ModuleStalk G x)) q)

end Specs.SchemeFoundations.IntersectionDiagonalTor
