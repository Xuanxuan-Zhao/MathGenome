import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ApproxEmbed
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Henselization
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Fundamental

namespace JointFoundations.FND03.Valued.Laws
open IntermediateField ValuedSyntax
universe u v w k t s i

def noAlgebraicPseudoLimit : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L] [IsAlgClosed L]
    {A : ValuationSubring K} {B : ValuationSubring L},
    Defectless A → IsValuedEmbedding A B (algebraMap K L) →
    ∀ {I : Type i} [LinearOrder I] [Nonempty I] [NoMaxOrder I]
    (c : I → K) (γ : I → WithTop (Gamma B)),
    PseudoConvergent B (algebraMap K L ∘ c) γ →
    (∀ a : K, ¬ PseudoLimit B (algebraMap K L ∘ c) γ (algebraMap K L a)) →
    ∀ a : L, IsAlgebraic K a → ¬ PseudoLimit B (algebraMap K L ∘ c) γ a

def immediateRational : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    (h : IsValuedEmbedding A B (algebraMap K L)),
    Tame A → Immediate h → ∀ x : L, x ∉ Set.range (algebraMap K L) → K⟮x⟯ = ⊤ →
    Transcendental K x ∧
    ∀ {M : Type w} [Field M] [Algebra K M] {D : ValuationSubring M},
    IsValuedEmbedding A D (algebraMap K M) →
    ∀ {κ : Cardinal.{k}}, HasCardinalLT K κ →
    letI := divStructure D
    _root_.Specs.JointFoundations.FND03.IsSaturated_value divLanguage M κ →
    ∃ f : L →ₐ[K] M, IsValuedEmbedding B D f.toRingHom ∧
      (∀ z : L, ∃ a : K,
        value B z = value B (algebraMap K L a) ∧ value D (f z) = value D (algebraMap K M a) ∧
        residue B z = residue B (algebraMap K L a) ∧ residue D (f z) = residue D (algebraMap K M a)) ∧
      (Henselian D → ∀ {H : Type t} [Field H] [Algebra L H] {C : ValuationSubring H},
        IsHenselization.{v,t,s} B C →
        ∃! g : H →+* M, IsValuedEmbedding C D g ∧ g.comp (algebraMap L H) = f.toRingHom)

end JointFoundations.FND03.Valued.Laws
