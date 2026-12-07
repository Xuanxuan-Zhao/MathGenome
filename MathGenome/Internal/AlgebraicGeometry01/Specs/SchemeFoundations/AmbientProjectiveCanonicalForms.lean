import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjectiveTwistCohomology
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeDifferentialSheaf

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry

universe u
set_option backward.isDefEq.respectTransparency false

namespace Specs.SchemeFoundations.AmbientProjectiveCanonicalForms

open Specs.SchemeFoundations.ProjectiveTwistCohomology
open Specs.SchemeFoundations.ProjectiveTwistSheaves
open Specs.SchemeFoundations.RelativeDifferentialSheaf
open Specs.SchemeFoundations.ProjTwistingLine (restrictRing chartRatio)

/-- The canonical twist comparison with its ordered, signed chart normalization. -/
def CanonicalFormsStatement : Prop :=
  ∀ (k : Type u) [Field k] (n : ℕ) (M : ProjectiveComparison (CommRingCat.of k) n),
    let p := (Model M.p).hom
    ∃ e : relativeDifferentialForms p n ≅ modelTwist M.p (traceDegree n),
      ∀ i : Fin (n + 1),
        let U := chart M.G {i}
        e.hom.app U
            ((-1 : Γ(P M.p, U)) ^ i.val •
              (show Γ(relativeDifferentialForms p n, U) from
                exteriorProduct (relativeDifferentials p) n U
                (fun j => (relativeDifferential p).d
                  (restrictRing (singleton_chart M.G i).le
                    (chartRatio M.G (topAffine (CommRingCat.of k))
                      (coord M.p i) (coord M.p (i.succAbove j))))))) =
          signedFrame (frameOne M.D i)
            ((SchemeFoundations.LineBundleSpecs.homToSheaf _ _).app (op U) (M.T.dualMap i))
            (traceDegree n)

end Specs.SchemeFoundations.AmbientProjectiveCanonicalForms
