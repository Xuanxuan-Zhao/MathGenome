import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.EmbedFinite
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.RelativeClosed
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.DiagramEmbedding
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Gauss

namespace JointFoundations.FND03.Valued.Laws
open Cardinal Sorted
universe u v w t

/-- The relatively algebraically closed core generated up to algebraicity by
maximal independent lifts. Perfectness of the base residue field suffices for
separability. Only henselianity and saturation are used on the target. -/
def embedCore : Prop :=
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
      ∃ E : IntermediateField K D,
        (∃ (I J : Type v) (x : I → Dˣ) (y : J → D),
          Gauss.Independent i x y ∧
          Submodule.span ℚ (Set.range (fun a => Gauss.rationalize i (finiteValue B (x a)))) = ⊤ ∧
          (letI := (residueMap i).toAlgebra
           IsTranscendenceBasis (Residue A) (residue B ∘ y)) ∧
          ∀ z : D, z ∈ E ↔ IsAlgebraic
            (IntermediateField.adjoin K (Set.range (Gauss.family x y))) z) ∧
        Tame (B.comap E.val.toRingHom) ∧
        (∃ j : IsValuedEmbedding (B.comap E.val.toRingHom) B E.val.toRingHom, Immediate j) ∧
        (∀ F : IntermediateField K D, F ≤ E →
          ∀ j : IsValuedEmbedding A (B.comap F.val.toRingHom) (algebraMap K F),
            ValuedFunctionField j → NoTranscendenceDefect j) ∧
        ∃ f : E →ₐ[K] L, IsValuedEmbedding (B.comap E.val.toRingHom) C f.toRingHom ∧
          (∀ z : E, value C (f z) = WithTop.map σ (value B z.val)) ∧
          (∀ z : E, residue C (f z) = τ (residue B z.val))

end JointFoundations.FND03.Valued.Laws
