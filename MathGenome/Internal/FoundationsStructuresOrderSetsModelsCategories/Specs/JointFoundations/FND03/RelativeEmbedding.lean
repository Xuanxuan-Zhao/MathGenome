import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.EmbedCore

namespace JointFoundations.FND03.Valued.Laws
open Cardinal Sorted
universe u v w t

def relativeEmbedding : Prop :=
  ∀ {K : Type u} [Field K] {D : Type v} [Field D] {L : Type w} [Field L]
    [Algebra K D] [Algebra K L]
    {A : ValuationSubring K} {B : ValuationSubring D} {C : ValuationSubring L}
    (i : IsValuedEmbedding A B (algebraMap K D))
    (k : IsValuedEmbedding A C (algebraMap K L))
    (p : ℕ) [Fact p.Prime] [CharP (Residue B) p],
    Henselian A → Defectless A → PerfectField (Residue A) → Tame B → Henselian C →
    Module.IsTorsionFree ℤ (Gamma B ⧸ (valueHom i).range) →
    ∀ (κ : Cardinal.{t}), ℵ₀ ≤ κ → HasCardinalLT D κ →
    Saturated (ValuedSyntax.threeSorted C) κ →
    ∀ (σ : Gamma B →+ Gamma C) (τ : Residue B →+* Residue C),
      StrictMono σ → (∀ g, σ (valueMap i g) = valueMap k g) →
      (∀ r, τ (residueMap i r) = residueMap k r) →
      ∃ f : D →ₐ[K] L, ∃ hf : IsValuedEmbedding B C f.toRingHom,
        valueMap hf = σ ∧ residueMap hf = τ

end JointFoundations.FND03.Valued.Laws
