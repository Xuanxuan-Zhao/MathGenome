import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DerivedSheafHom
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FiniteTwistPresentations

/-! Finite resolutions of coherent sheaves on projective space by sums of twists. -/

open AlgebraicGeometry CategoryTheory
open Specs.SchemeFoundations.ProjectiveTwistCohomology (ProjectiveComparison)
open Specs.SchemeFoundations.ProjectiveTwistSheaves (P)
open Specs.SchemeFoundations.DerivedSheafHom (BoundedComplex singleBounded)
open Specs.SchemeFoundations.FiniteTwistPresentations (TwistSum)

noncomputable section

universe u

namespace Specs.SchemeFoundations.AmbientProjectiveTwistResolution

def finiteTwistResolutionType : Prop :=
  ∀ (k : Type u) [Field k] (n : ℕ) (M : ProjectiveComparison (CommRingCat.of k) n)
    (F : (P M.p).Modules), Specs.SchemeFoundations.CoherentModules.IsCoherent F →
    ∃ (K : BoundedComplex (P M.p)) (q : K ⟶ (singleBounded (P M.p) 0).obj F),
      QuasiIso q.hom ∧
      ∀ i : ℤ, ∃ (m : ℕ) (a : Fin m → ℤ), Nonempty (K.obj.X i ≅ TwistSum M.p a)

end Specs.SchemeFoundations.AmbientProjectiveTwistResolution
