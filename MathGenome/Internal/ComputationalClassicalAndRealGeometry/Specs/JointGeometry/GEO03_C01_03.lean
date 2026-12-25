import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C01_03_Projection
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C01_03_Volume

namespace JointGeometry.Specs.GEO03

/-- GEO03-C01-03. The point metric is induced by the inner product on the
translation space, which also defines the parallelotope volumes. -/
def EuclideanProjectionDistanceAndGramVolume : Prop :=
  ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
    (∀ {P : Type*} [MetricSpace P] [NormedAddTorsor V P] (a X : P) (U : Submodule ℝ V),
      let p := U.starProjection (X -ᵥ a) +ᵥ a
      p ∈ translatedFlat ℝ a U ∧
        ∀ y ∈ translatedFlat ℝ a U, dist X p ≤ dist X y ∧ (dist X p = dist X y ↔ y = p)) ∧
    (∀ {P : Type*} [MetricSpace P] [NormedAddTorsor V P] (a b : P) (U W : Submodule ℝ V),
      let d := ‖(b -ᵥ a) - (U ⊔ W).starProjection (b -ᵥ a)‖ ^ 2
      (∃ x ∈ translatedFlat ℝ a U, ∃ y ∈ translatedFlat ℝ b W, dist x y ^ 2 = d) ∧
        ∀ x ∈ translatedFlat ℝ a U, ∀ y ∈ translatedFlat ℝ b W, d ≤ dist x y ^ 2) ∧
    (∀ {k : ℕ} (v : Fin k → V), parallelotopeVolume v ^ 2 = (Matrix.gram ℝ v).det) ∧
    (∀ {k : ℕ} (v : Fin k → V), 0 < (Matrix.gram ℝ v).det ↔ LinearIndependent ℝ v) ∧
    (∀ {k : ℕ} [Fact (Module.finrank ℝ V = k)] (o : Orientation ℝ V (Fin k)) (v : Fin k → V)
      (b : OrthonormalBasis (Fin k) ℝ V), b.toBasis.orientation = o →
        signedParallelotopeVolume o v = (b.toBasis.toMatrix v).det)

end JointGeometry.Specs.GEO03
