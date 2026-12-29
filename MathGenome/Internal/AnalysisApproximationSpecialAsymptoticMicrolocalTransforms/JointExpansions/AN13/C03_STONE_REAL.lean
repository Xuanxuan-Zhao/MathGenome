import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C03_STONE_REAL

/-- Real Stone–Weierstrass on a compact Hausdorff space, possibly empty. -/
theorem JointExpansions.AN13.realStoneWeierstrass
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (A : Subalgebra ℝ C(K, ℝ)) (hA : A.SeparatesPoints) :
    A.topologicalClosure = ⊤ :=
  ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hA
