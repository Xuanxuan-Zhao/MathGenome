import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Fundamental
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Henselization
import Mathlib.FieldTheory.PurelyInseparable.Tower
import Mathlib.FieldTheory.PrimitiveElement

noncomputable section
namespace JointFoundations.FND03.Valued
open IntermediateField Polynomial Module
universe u w
variable {K H M Ω : Type u} [Field K] [Field H] [Field M] [Field Ω]

abbrev Prolongations (A : ValuationSubring K) (M : Type u) [Field M] [Algebra K M] :=
  {V : ValuationSubring M // IsValuedEmbedding A V (algebraMap K M)}

def SumFormula (A : ValuationSubring K) : Prop :=
  ∀ (M : Type u) [Field M] [Algebra K M] [FiniteDimensional K M],
    ∃ _ : Fintype (Prolongations A M), finrank K M =
      ∑ v : Prolongations A M, ramificationIndex v.property * residueDegree v.property

variable [Algebra K H] [Algebra K M] [Algebra K Ω]
def localDegree (W : ValuationSubring Ω) {A : ValuationSubring K}
    (v : Prolongations A M) : ℕ :=
  Nat.card {σ : M →ₐ[K] Ω // IsValuedEmbedding v.val W σ.toRingHom} *
    Field.finInsepDegree K M

namespace Laws

def local_degrees : Prop :=
  ∀ {K H M Ω : Type u} [Field K] [Field H] [Field M] [Field Ω]
    [Algebra K H] [Algebra K M] [Algebra K Ω] [Algebra H Ω] [IsScalarTower K H Ω]
    [IsAlgClosure H Ω] [FiniteDimensional K M]
    {A : ValuationSubring K} {B : ValuationSubring H} {W : ValuationSubring Ω},
    IsHenselization.{u,u,w} A B → IsValuedEmbedding B W (algebraMap H Ω) →
    (∃ _ : Fintype (Prolongations A M),
      (∑ v : Prolongations A M, localDegree W v) = finrank K M) ∧
    (∀ v : Prolongations A M, ∃ σ : M →ₐ[K] Ω, IsValuedEmbedding v.val W σ.toRingHom) ∧
    ∀ (σ : M →ₐ[K] Ω) (v : Prolongations A M), IsValuedEmbedding v.val W σ.toRingHom →
      let N := adjoin H (Set.range σ)
      ∃ h : IsValuedEmbedding B (W.comap (algebraMap N Ω)) (algebraMap H N),
        FiniteDimensional H N ∧ Field.finInsepDegree H N = Field.finInsepDegree K M ∧
        finrank H N = localDegree W v ∧ ramificationIndex h = ramificationIndex v.property ∧
        residueDegree h = residueDegree v.property

def factor_prolongations : Prop :=
  ∀ {K H M Ω : Type u} [Field K] [Field H] [Field M] [Field Ω]
    [Algebra K H] [Algebra K M] [Algebra K Ω] [Algebra H Ω] [IsScalarTower K H Ω]
    [IsAlgClosure H Ω] [FiniteDimensional K M]
    {A : ValuationSubring K} {B : ValuationSubring H} {W : ValuationSubring Ω},
    IsHenselization.{u,u,w} A B → IsValuedEmbedding B W (algebraMap H Ω) →
    ∀ x : M, K⟮x⟯ = separableClosure K M →
    ∃ e : Prolongations A M ≃
      {q : H[X] // q.Monic ∧ Irreducible q ∧ q ∣ (minpoly K x).map (algebraMap K H)},
      ∀ (v : Prolongations A M) (σ : M →ₐ[K] Ω),
        IsValuedEmbedding v.val W σ.toRingHom → (e v).val = minpoly H (σ x)

def sum_formula_iff : Prop :=
  ∀ {K H : Type u} [Field K] [Field H] [Algebra K H]
    {A : ValuationSubring K} {B : ValuationSubring H},
    IsHenselization.{u,u,w} A B → (SumFormula A ↔ Defectless B)
end Laws
end JointFoundations.FND03.Valued
