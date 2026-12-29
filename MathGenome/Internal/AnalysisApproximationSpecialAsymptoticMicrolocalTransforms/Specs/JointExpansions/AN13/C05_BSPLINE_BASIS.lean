import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C05_SPLINE_SPACE

namespace JointExpansions.AN13.KnotData

def localIndependenceSpec : Prop :=
  ∀ (d : KnotData) (r : ℕ), r ≤ d.p → ∀ k : ℕ, k+1 < d.knots.length →
    knot d.knots k < knot d.knots (k+1) →
    LinearIndependent ℝ (fun j : Fin (r+1) =>
      fun x : Set.Ioo (knot d.knots k) (knot d.knots (k+1)) =>
        bspline d.knots r (k-r+j.val) x.val)

noncomputable def clampedFamily (d : KnotData) (i : Fin d.n) (x : Set.Icc d.a d.b) :=
  bspline d.knots d.p i.val x.val

def clampedBasisSpec : Prop :=
  ∀ d : KnotData, LinearIndependent ℝ d.clampedFamily ∧
    Submodule.span ℝ (Set.range d.clampedFamily) = d.space

end JointExpansions.AN13.KnotData
