import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.LiftResidue
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.PGroup

namespace JointFoundations.FND03.Valued.Laws
open IntermediateField
universe u v

def inertia : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    (h : IsValuedEmbedding A B (algebraMap K L)),
    letI := (residueMap h).toAlgebra
    Henselian A →
    ∃ x : B, UnramifiedGenerator h x ∧
      (Residue A)⟮IsLocalRing.residue B x⟯ = separableClosure (Residue A) (Residue B) ∧
      let I := K⟮(x : L)⟯
      let C := B.comap I.val.toRingHom
      ∃ j : IsValuedEmbedding C B I.val.toRingHom,
        Set.range (residueMap j) = (↑(separableClosure (Residue A) (Residue B)) : Set (Residue B)) ∧
        (∀ σ : L ≃ₐ[K] L, σ ∈ I.fixingSubgroup ↔ ∀ a : L, residue B (σ a) = residue B a) ∧
        ∃ χ : I.fixingSubgroup →* (Multiplicative (Gamma B ⧸ (valueHom j).range) →* (Residue B)ˣ),
          (∀ σ (a : Lˣ), (χ σ (Multiplicative.ofAdd ↑(finiteValue B a)) : Residue B) =
            residue B (σ.val (a : L) / (a : L))) ∧
          let P := χ.ker.map I.fixingSubgroup.subtype
          P.Normal ∧
          (∀ σ : L ≃ₐ[K] L, σ ∈ P ↔ ∀ a : L, a ≠ 0 → value B a < value B (σ a - a)) ∧
          (∀ p : ℕ, Nat.Prime p → CharP (Residue A) p → IsPGroup p P) ∧
          (CharZero (Residue A) → P = ⊥)

end JointFoundations.FND03.Valued.Laws
