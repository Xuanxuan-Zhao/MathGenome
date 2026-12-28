import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.TamePart
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Henselization
import Mathlib.FieldTheory.Normal.Closure

namespace JointFoundations.FND03.Valued.Laws
open IntermediateField
universe u v w
variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]

def CyclicStep (p : ℕ) (F G : IntermediateField K L) : Prop :=
  ∃ h : F ≤ G, letI := (inclusion h).toAlgebra
    Module.finrank F G = p ∧ IsGalois F G ∧ IsCyclic (G ≃ₐ[F] G)

def PureStep (p : ℕ) (F G : IntermediateField K L) : Prop :=
  ∃ h : F ≤ G, letI := (inclusion h).toAlgebra
    Module.finrank F G = p ∧ IsPurelyInseparable F G ∧ ∃ x : L, x ^ p ∈ F ∧ G = F ⊔ K⟮x⟯

set_option maxHeartbeats 800000 in
def wild_tower : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L] [IsAlgClosure K L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    (_h : IsValuedEmbedding A B (algebraMap K L)), Henselian A →
    ∀ p : ℕ, Nat.Prime p → CharP (Residue A) p →
    ∀ E : IntermediateField K L, FiniteDimensional K E →
    let S := (separableClosure K E).map E.val
    let N := normalClosure K S L
    let V := B.comap N.val.toRingHom
    ∃ P : Subgroup (N ≃ₐ[K] N), IsPGroup p P ∧
      (∀ σ, σ ∈ P ↔ ∀ a : N, a ≠ 0 → value V a < value V (σ a - a)) ∧
      let T := fixedField P
      let D := T.map N.val
      ∃ M : IntermediateField T N, (M.restrictScalars K).map N.val = D ⊔ S ∧
        Relation.ReflTransGen (CyclicStep p) ⊥ M ∧
        Relation.ReflTransGen (PureStep p) (D ⊔ S) (D ⊔ E) ∧
        ∃ a : IsValuedEmbedding A (B.comap E.val.toRingHom) (algebraMap K E),
        ∃ f : T →ₐ[K] ↥(D ⊔ E), (∀ t, (f t : L) = N.val (T.val t)) ∧
          letI := f.toAlgebra
          ∃ b : IsValuedEmbedding (V.comap T.val.toRingHom)
            (B.comap (D ⊔ E).val.toRingHom) (algebraMap T ↥(D ⊔ E)),
            defect b = defect a

def charZero_degree : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    (h : IsValuedEmbedding A B (algebraMap K L)), Henselian A →
    CharZero (Residue A) → FiniteDimensional K L → DegreeEquality h

def charZero_generation : Prop :=
  ∀ {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F]
    {A : ValuationSubring K} {B : ValuationSubring F}
    (h : IsValuedEmbedding A B (algebraMap K F)), CharZero (Residue A) →
    Immediate h → ValuedFunctionField h → Algebra.trdeg K F = 1 →
    ∀ x : F, Transcendental K x →
    ∀ {L : Type w} [Field L] [Algebra F L] [IsAlgClosure F L]
      {C : ValuationSubring L} {H : IntermediateField F L},
      IsHenselizationIn.{v,w,0} B C H →
      IsHenselization.{v,w,0} (B.comap (algebraMap K⟮x⟯ F)) (C.comap H.val.toRingHom)

end JointFoundations.FND03.Valued.Laws
