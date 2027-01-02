import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D02.Reduced
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D02.Full
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.RegularComparison

noncomputable section
namespace IndexGeometry.AN10.D02.Reduced
open MeasureTheory Covariance.Spec
open scoped CStarAlgebra
universe u v w z
local instance {G : Type*} [TopologicalSpace G] : MeasurableSpace G := borel G

theorem comparison : Spec.comparison.{u,v,w,z} := by
  intro A _ G _ _ _ _ _ α μ hμ H _ _ _ π hp K _ _ _ ρ hr hi f T ht S hs
  have le := (RegularComparison.comparison.{u,v,w,z} α μ hμ π hp f).2 T ht
  have h := le.2.2 ρ hr hi S hs
  refine ⟨h, fun hπ => le_antisymm h ?_⟩
  exact ((RegularComparison.comparison.{u,v,z,w} α μ hμ ρ hr f).2 S hs).2.2 π hp hπ T ht

/-- Restrict a representation to its closed image. -/
private theorem ontoImage {B : Type z} [NonUnitalCStarAlgebra B]
    {E : Type w} [NonUnitalCStarAlgebra E] (R : B →⋆ₙₐ[ℂ] E) :
    ∃ (C : Type w) (_ : NonUnitalCStarAlgebra C) (q : B →⋆ₙₐ[ℂ] C),
      Function.Surjective q ∧ (∀ b, ‖q b‖ = ‖R b‖) ∧
      ∀ a b, q a = q b → R a = R b := by
  have : IsClosed (R.range : Set E) :=
    C02.Homomorphisms.quotientAndControl.2.2.2 B E R
  exact ⟨R.range, inferInstance, R.rangeRestrict, Set.rangeFactorization_surjective,
    fun _ => rfl, fun _ _ h => congrArg Subtype.val h⟩

set_option maxHeartbeats 600000 in
theorem quotient : Spec.quotient.{u,v,w,z} := by
  intro A _ G _ _ _ _ _ α μ hμ H _ _ _ π hp hi B _ j hj
  obtain ⟨p,ha,hu,hinj⟩ := RegularPair.regular α μ hμ π hp
  obtain ⟨R,⟨_,he,_⟩,_⟩ := FullNorm.extension μ hμ j hj p
  obtain ⟨C,c,q,hq,hn,hr⟩ := ontoImage R
  let k : CompactlySupportedContinuousMap G A →ₗ[ℂ] C :=
    { toFun := fun f => q (j f)
      map_add' := fun f g => by rw [map_add, map_add]
      map_smul' := fun r f => by rw [map_smul, map_smul]; rfl }
  refine ⟨C,c,k,?_,hq.denseRange.comp hj.2.1 (map_continuous q),?_,?_,?_,
    q,hq,fun _ => rfl⟩
  · intro f g h
    apply (hinj hi).2
    funext x
    rw [← he, ← he, hr (j f) (j g) h]
  · intro f g l hl
    exact (congrArg q (hj.2.2.1 f g l hl)).trans (map_mul q _ _)
  · intro f l hl
    exact (congrArg q (hj.2.2.2.1 f l hl)).trans (map_star q _)
  · intro f
    have hR : RegularComparison.Spec.Regular α μ hμ π f (R (j f)) :=
      ⟨p,ha,hu,he f⟩
    refine ⟨⟨_,hR⟩,fun T ht => (hn (j f)).trans ?_⟩
    exact (comparison α μ hμ π hp π hp hi f _ hR T ht).2 hi

end IndexGeometry.AN10.D02.Reduced
