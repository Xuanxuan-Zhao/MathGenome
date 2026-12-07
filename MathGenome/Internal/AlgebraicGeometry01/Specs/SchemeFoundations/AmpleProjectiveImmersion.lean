import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RepresentableProjectivePoints
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.RingTheory.Noetherian.Defs

open AlgebraicGeometry CategoryTheory

universe u

namespace Specs.SchemeFoundations.AmpleProjectiveImmersion

open _root_.SchemeFoundations.LineBundleSpecs
open Specs.SchemeFoundations.RelativeProjectiveSpace
open Specs.SchemeFoundations.RepresentableProjectivePoints

/-- Over an affine Noetherian base, every sufficiently large positive power
of an ample line bundle defines an immersion by finitely many generating
sections. The pullback identifies the universal coordinate sections with that
family. For a proper scheme the immersion is closed. -/
def EventualProjectiveImmersion : Prop :=
  ∀ (A : CommRingCat.{u}) [IsNoetherianRing A] (X : Scheme.{u})
    (f : X ⟶ Spec A) [LocallyOfFiniteType f] [QuasiCompact f] (L : LineBundle X),
    letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
    IsAmple L →
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      ∃ (n : ℕ) (C : StandardCharts (Spec A) n)
        (q : Tuple (projectiveSpace (Spec A) n).left n)
        (p : Tuple X n) (j : Over.mk f ⟶ projectiveSpace (Spec A) n),
        p.line.val = tensorPower L.val m ∧ IsUniversal C q ∧
        IsPulledBack j.left q p ∧ HasChartCoordinates C p j ∧
        IsImmersion j.left ∧ (IsProper f → IsClosedImmersion j.left)

end Specs.SchemeFoundations.AmpleProjectiveImmersion
