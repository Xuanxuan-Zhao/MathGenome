import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.SimpleRoot
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.AlgebraicTower

open Polynomial IntermediateField
namespace Specs.JointFoundations.FND01
universe u v w

/-- FND01-D03-01. The embedding formula applies to every extension with
the prescribed generator image, with no preselected F-algebra on E. -/
def simpleAlgebraicAdjunction : Prop :=
  simpleRoot.{u} ∧
  (∀ {F : Type u} [Field F] (p : F[X]), p.Monic → Irreducible p → 0 < p.natDegree →
    Module.finrank F (AdjoinRoot p) = p.natDegree) ∧
  simpleEvaluation.{u,v} ∧
  simpleEmbedding.{u,v,w} ∧
  (∀ {F : Type u} [Field F] {K : Type v} [Field K] [Algebra F K]
    {E : Type w} [Field E] (a : K) (σ : F →+* E) (b : E) (τ : F⟮a⟯ →+* E),
    τ.comp (algebraMap F F⟮a⟯) = σ → τ (AdjoinSimple.gen F a) = b →
    Function.Injective τ ∧
      ∀ q : F[X], τ (aeval (AdjoinSimple.gen F a) q) = (q.map σ).eval b) ∧
  finiteDimensional_adjoin_of_algebraic.{u,v} ∧
  isAlgebraic_of_tower.{u,v,w} ∧
  algebraic_extension_trans.{u,v,w}

end Specs.JointFoundations.FND01
