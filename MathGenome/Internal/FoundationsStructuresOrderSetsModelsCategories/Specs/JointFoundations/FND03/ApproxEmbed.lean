import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.PseudoLimits
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ValuedInterpret

noncomputable section
namespace JointFoundations.FND03.Valued.Laws
open Polynomial Filter IntermediateField ValuedSyntax
universe u v w i k t

/-- Work inside a valued algebraically closed overfield of the source.
Angular components may be taken on any valued realization of the simple field. -/
def approxEmbed : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L] [IsAlgClosed L]
    {M : Type w} [Field M] [Algebra K M]
    {A : ValuationSubring K} {B : ValuationSubring L} {D : ValuationSubring M},
    IsValuedEmbedding A B (algebraMap K L) →
    IsValuedEmbedding A D (algebraMap K M) →
    ∀ {I : Type i} [LinearOrder I] [Nonempty I] [NoMaxOrder I]
    (c : I → K) (γ : I → WithTop (Gamma B)) (x : L),
    PseudoConvergent B (algebraMap K L ∘ c) γ →
    PseudoLimit B (algebraMap K L ∘ c) γ x →
    (∀ a : L, IsAlgebraic K a → ¬ PseudoLimit B (algebraMap K L ∘ c) γ a) →
    ∀ {κ : Cardinal.{k}}, HasCardinalLT K κ →
    letI := divStructure D
    _root_.Specs.JointFoundations.FND03.IsSaturated_value divLanguage M κ →
    let E := K⟮x⟯
    let V := B.comap E.val.toRingHom
    Transcendental K x ∧ ∃ y : M, Transcendental K y ∧
      (∀ p : K[X], p ≠ 0 → ∀ᶠ j in atTop,
        p.eval (c j) ≠ 0 ∧
        0 < value B (aeval x p / algebraMap K L (p.eval (c j)) - 1) ∧
        0 < value D (aeval y p / algebraMap K M (p.eval (c j)) - 1)) ∧
      ∃ f : E →ₐ[K] M, f (AdjoinSimple.gen K x) = y ∧
        IsValuedEmbedding V D f.toRingHom ∧
        (∀ z : E, ∃ a : K,
          value B z = value B (algebraMap K L a) ∧ value D (f z) = value D (algebraMap K M a) ∧
          residue B z = residue B (algebraMap K L a) ∧ residue D (f z) = residue D (algebraMap K M a)) ∧
        ∀ {F : Type t} [Field F] {W : ValuationSubring F} (g : E →+* F),
          IsValuedEmbedding V W g → ∀ (ac : Angular W) (bc : Angular D)
          (r : Residue W → Residue D),
          (∀ a : K, r (ac.val (g (algebraMap K E a))) = bc.val (algebraMap K M a)) →
          ∀ z : E, r (ac.val (g z)) = bc.val (f z)
end JointFoundations.FND03.Valued.Laws
