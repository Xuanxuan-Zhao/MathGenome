import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Fredholm

open ExpandedFA.Fredholm
namespace IndexGeometry.AN10.Fredholm

theorem atkinson : Spec.atkinson := by
  intro E _ _ _ F _ _ _ T
  exact atkinson_compact T

theorem compactPerturbation : Spec.compactPerturbation := by
  intro E _ _ _ F _ _ _ T hT K hK
  exact ⟨hT.add_compact hK, fredholmIndex_add_compact T K hK hT _⟩

theorem localConstancy : Spec.localConstancy := by
  intro E _ _ _ F _ _ _ T hT
  exact fredholmIndex_eventually_eq T hT

theorem homotopy : Spec.homotopy := by
  intro E _ _ _ F _ _ _ X _ _ T hc h x y
  have hi : Continuous (fun s => (T s).toLinearMap.index) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    exact (h s).to_native.index_continuousAt.comp hc.continuousAt
  rw [fredholmIndex_eq_native, fredholmIndex_eq_native]
  exact isPreconnected_univ.constant hi.continuousOn (Set.mem_univ x) (Set.mem_univ y)

theorem productIndex : Spec.productIndex := by
  intro E _ _ _ F _ _ _ G _ _ _ H _ _ _ T hT S hS
  exact ⟨isFredholm_prodMap T S hT hS, fredholmIndex_prodMap T S hT hS _⟩

theorem equivIndex : Spec.equivIndex := by
  intro E _ _ _ F _ _ _ e
  refine ⟨isFredholm_of_native e.isFredholm, ?_⟩
  rw [fredholmIndex_eq_native]
  exact LinearMap.index_of_bijective e.bijective

theorem transportIndex : Spec.transportIndex := by
  intro E _ _ _ F _ _ _ G _ _ _ H _ _ _ T hT a b
  obtain ⟨ha, ia⟩ := equivIndex a
  obtain ⟨hb, ib⟩ := equivIndex b
  have hTa := isFredholm_comp _ _ ha hT
  refine ⟨isFredholm_comp _ _ hTa hb, ?_⟩
  rw [fredholmIndex_comp _ _ hTa hb, fredholmIndex_comp _ _ ha hT, ia, ib, zero_add, add_zero]

theorem cokernelAdjoint : Spec.cokernelAdjoint := by
  intro E _ _ _ F _ _ _ T hc
  exact ⟨cokernelEquivAdjointKer T hc⟩

theorem hilbertIndex : Spec.hilbertIndex := by
  intro E _ _ _ F _ _ _ T hT
  rw [← (cokernelEquivAdjointKer T hT.1).finrank_eq]
  rfl

theorem hilbertSumIndex : Spec.hilbertSumIndex := by
  intro E _ _ _ F _ _ _ G _ _ _ H _ _ _ T hT S hS
  obtain ⟨hp, ip⟩ := productIndex T hT S hS
  obtain ⟨hu, iu⟩ := transportIndex _ hp (WithLp.prodContinuousLinearEquiv 2 ℂ E G)
    (WithLp.prodContinuousLinearEquiv 2 ℂ F H).symm
  exact ⟨hu, iu.trans ip⟩

end IndexGeometry.AN10.Fredholm
