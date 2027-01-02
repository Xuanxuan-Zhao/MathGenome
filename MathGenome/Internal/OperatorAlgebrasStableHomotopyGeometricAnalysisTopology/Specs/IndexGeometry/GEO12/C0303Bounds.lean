import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.C0303Geometry

noncomputable section
namespace IndexGeometry.GEO12.Heat.Radial.C0303
open Geometry Sobolev

def cutoffBoundsType : Prop :=
  ∀ {M : Manifold} {E : SmoothBundle M ℂ} (A : Data E) (_μ : Volume A.g)
    {r₀ : ℝ} (N : Normal A.g r₀) {χ : ℝ → ℝ}, cutoff r₀ χ →
    ∀ {c : Coeff E}, smoothCoeff A N c →
    ∃ a B : ℝ, 0 < a ∧ 0 ≤ B ∧ ∀ (y : M) (w : E.fiber y),
      let s : Field E := fun z => c z y w
      let r := fun z => radius A.g y ((N.e y).symm z)
      let f := fun z => (χ (r z) : ℂ)
      let fs : Field E := fun z => f z • s z
      let T := radialOp A N y
      E.SectionOn {z | tube A N z y} s ∧ E.SectionOn {z | tube A N z y} fs ∧
      ∀ x, tube A N x y →
        let u := f x • L A s x
        let v := L A fs x - u
        let d := T fs x - f x • T s x
        size A x u ≤ B * size A y w ∧
        size A x v ≤ B * size A y w ∧
        size A x d ≤ B * size A y w ∧
        (r x < a → v = 0 ∧ d = 0)

end IndexGeometry.GEO12.Heat.Radial.C0303
