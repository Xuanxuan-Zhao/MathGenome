import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.DegreeEquality

namespace JointFoundations.FND03.Valued.Laws
universe u v w

/-- Finite stage of relative embedding. Only henselianity of the target
is needed. The base residue field is perfect, so separating bases exist
for the finitely generated residue extensions. -/
def embedFinite : Prop :=
  ∀ {K : Type u} [Field K] {D : Type v} [Field D] {L : Type w} [Field L]
    [Algebra K D] [Algebra K L]
    {A : ValuationSubring K} {B : ValuationSubring D} {C : ValuationSubring L}
    (i : IsValuedEmbedding A B (algebraMap K D))
    (k : IsValuedEmbedding A C (algebraMap K L)),
    Henselian A → Defectless A → PerfectField (Residue A) → Henselian C →
    Module.IsTorsionFree ℤ (Gamma B ⧸ (valueHom i).range) →
    ∀ (σ : Gamma B →+ Gamma C) (τ : Residue B →+* Residue C),
      StrictMono σ → (∀ g, σ (valueMap i g) = valueMap k g) →
      (∀ r, τ (residueMap i r) = residueMap k r) →
      ∀ (F : IntermediateField K D)
        (j : IsValuedEmbedding A (B.comap F.val.toRingHom) (algebraMap K F)),
        ValuedFunctionField j → NoTranscendenceDefect j →
        ∃ f : F →ₐ[K] L, IsValuedEmbedding (B.comap F.val.toRingHom) C f.toRingHom ∧
          (∀ z : F, value C (f z) = WithTop.map σ (value B z.val)) ∧
          (∀ z : F, residue C (f z) = τ (residue B z.val))

end JointFoundations.FND03.Valued.Laws
