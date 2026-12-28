import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ApproxEmbed
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Henselization

noncomputable section
namespace JointFoundations.FND03.Valued.Laws
open IntermediateField ValuedSyntax
universe u v w i k t

def noAlgebraicLimitZero : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L] [IsAlgClosed L]
    {A : ValuationSubring K} {B : ValuationSubring L} [CharZero (Residue A)],
    Henselian A → IsValuedEmbedding A B (algebraMap K L) →
    ∀ {I : Type i} [LinearOrder I] [NoMaxOrder I] (c : I → K) (γ : I → WithTop (Gamma B)),
    PseudoConvergent B (algebraMap K L ∘ c) γ →
    (∀ a : K, ¬ PseudoLimit B (algebraMap K L ∘ c) γ (algebraMap K L a)) →
    ∀ z : L, IsAlgebraic K z → ¬ PseudoLimit B (algebraMap K L ∘ c) γ z

def immediateAngular : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L]
    {A : ValuationSubring K} {B : ValuationSubring L} {e : K →+* L}
    (h : IsValuedEmbedding A B e), Immediate h →
    ∀ {F : Type t} [Field F] {M : Type w} [Field M]
    {W : ValuationSubring F} {D : ValuationSubring M}
    (g : L →+* F) (f : L →+* M), IsValuedEmbedding B W g → IsValuedEmbedding B D f →
    ∀ (ac : Angular W) (bc : Angular D) (r : Residue W → Residue D),
    (∀ a : K, r (ac.val (g (e a))) = bc.val (f (e a))) →
    ∀ z : L, r (ac.val (g z)) = bc.val (f z)

def immediateEmbedZero : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L] [IsAlgClosed L]
    {M : Type w} [Field M] [Algebra K M]
    {A : ValuationSubring K} {B : ValuationSubring L} {D : ValuationSubring M}
    [CharZero (Residue A)], Henselian A →
    IsValuedEmbedding A B (algebraMap K L) →
    IsValuedEmbedding A D (algebraMap K M) →
    ∀ (H : IntermediateField K L), ImmediateIntermediate A B H →
    ∀ x ∈ H, x ∉ Set.range (algebraMap K L) →
    ∀ {κ : Cardinal.{k}}, HasCardinalLT K κ →
    letI := divStructure D
    _root_.Specs.JointFoundations.FND03.IsSaturated_value divLanguage M κ →
    let E := K⟮x⟯
    let V := B.comap E.val.toRingHom
    Transcendental K x ∧ ∃ y : M, Transcendental K y ∧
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
