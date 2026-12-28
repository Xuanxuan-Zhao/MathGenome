import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.D03_03

universe u

namespace JointFoundations.FND01

/-- Every field embeds in an algebraic extension in which every
nonconstant polynomial has a root. -/
theorem existsAlgebraicClosure (F : Type u) [Field F] :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra F K),
      Function.Injective (algebraMap F K) ∧
      Algebra.IsAlgebraic F K ∧
      ∀ p : Polynomial K, 0 < p.degree → ∃ x : K, p.IsRoot x := by
  refine ⟨AlgebraicClosure F, inferInstance, inferInstance,
    (algebraMap F (AlgebraicClosure F)).injective, inferInstance, ?_⟩
  intro p hp
  exact IsAlgClosed.exists_root p hp.ne'

end JointFoundations.FND01
