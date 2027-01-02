import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibreSectionPositiveFace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FibrePositiveModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FibrePositiveColumn
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FibrePositiveLocalization

namespace IndexGeometry.TOP08.CellPages.SectionIncidence

universe u

/-- In positive dimensions the incidence unit combines the chart orientation,
the permutation of suspension coordinates and the reversed boundary latitude. -/
theorem prove_positiveFace : positiveFace.{u} := by
  intro O P L X U V cw fin p q k l hp hq op oq ω B hB b T M tr G n hn
  obtain ⟨ε, model⟩ :=
    prove_positiveModel O P L p q k l hp hq op oq ω B hB b T M tr G n hn
  refine ⟨-(ε * (-1 : ℤˣ) ^ DiskCoordinates.neg (n+1) b), ?_⟩
  intro i j z
  have column :=
    prove_positiveColumn O P L p q k l hp hq op oq ω B hB b T M tr G n hn i j z
  have constant :=
    prove_positiveLocalization O P L p q k l hp hq op oq ω B hB b T M tr G n hn i j _ _ column
  have h := model i j _ _ constant
  rw [map_neg, map_neg, map_neg, ← G.eval, ← mul_smul] at h
  rw [Units.val_neg, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    neg_mul, mul_right_comm, neg_smul, ← h, neg_neg]

end IndexGeometry.TOP08.CellPages.SectionIncidence
