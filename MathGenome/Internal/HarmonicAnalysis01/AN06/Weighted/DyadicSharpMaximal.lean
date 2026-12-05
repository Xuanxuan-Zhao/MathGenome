import MathGenome.Internal.HarmonicAnalysis01.AN06.Geometry.Dyadic

open scoped ENNReal

namespace AN06.Weighted

open AN06.Geometry

/-- The dyadic sharp maximal function of a locally integrable function. It takes the supremum
of the average deviation from the cube mean over grid cubes containing the point. -/
noncomputable def dyadicSharpMaximal {d : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (G : DyadicGrid d)
    (g : EuclideanSpace ℝ (Fin d) → E) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ⨆ q : G.Index, ⨆ (_ : x ∈ dyadicBox (G.cube q)),
    dyadicAbsAverage (fun y => g y - dyadicAverage g (G.cube q)) (G.cube q)

end AN06.Weighted
