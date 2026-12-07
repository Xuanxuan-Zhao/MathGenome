import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClassicalProjectiveComparison
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! Global regular functions on connected proper schemes and projective closed sets (CMP06). -/

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Specs.SchemeFoundations.ProperGlobalFunctions

universe u

/-- Pullback of global sections from the base field, using its affine section isomorphism. -/
def SchemeConstants : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (X : Scheme.{u})
    [ConnectedSpace X] [AlgebraicGeometry.IsReduced X]
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f],
    Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appTop).hom

open ClassicalProjectiveSets ClassicalProjectiveCharts

local instance {k : Type u} [Field k] {n : ℕ} : TopologicalSpace (Point k n) :=
  zariskiTopology k n

/-- The classical regular functions on the entire projective closed set are precisely
the scalars. Its point space is presented by the zero locus of its homogeneous
vanishing ideal, with the regular-function sheaf of the projective charts. -/
def ClassicalConstants : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}
    (W : Set (Point k n)), IsClosed W → IsConnected W →
    Function.Bijective
      (algebraMap k (regularFunctions (⊤ : Opens (Points (vanishingIdeal W)))))

end Specs.SchemeFoundations.ProperGlobalFunctions
