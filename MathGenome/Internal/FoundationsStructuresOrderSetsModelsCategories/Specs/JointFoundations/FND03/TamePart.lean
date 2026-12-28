import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Inertia
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Radicals

namespace JointFoundations.FND03.Valued.Laws
open IntermediateField
universe u v w z

/-- The prime-to-characteristic part is counted by its elements. -/
def character_bound : Prop :=
  ∀ (G : Type u) [CommGroup G] [Finite G] (R : Type v) [Field R],
    Finite (G →* Rˣ) ∧ Nat.card (G →* Rˣ) ≤
      Nat.card {g : G // (orderOf g).Coprime (ringExpChar R)}

/-- W is the compositum of E and T, with both structure maps specified. -/
def StableDegree {K : Type u} [Field K] {T : Type v} [Field T] [Algebra K T]
    {A : ValuationSubring K} {D : ValuationSubring T}
    (_i : IsValuedEmbedding A D (algebraMap K T)) : Prop :=
  ∀ {E : Type w} [Field E] [Algebra K E] {W : Type z} [Field W]
    [Algebra E W] [Algebra T W] [Algebra K W] [IsScalarTower K E W] [IsScalarTower K T W]
    {V : ValuationSubring E} {U : ValuationSubring W}
    (a : IsValuedEmbedding A V (algebraMap K E))
    (b : IsValuedEmbedding V U (algebraMap E W))
    (c : IsValuedEmbedding D U (algebraMap T W)),
    Henselian V → IntermediateField.adjoin E (Set.range (algebraMap T W)) = ⊤ →
    FiniteDimensional E W ∧ DegreeEquality b ∧
      (FiniteDimensional K E → FiniteDimensional T W ∧ defect c = defect a)

def tame_part : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    (h : IsValuedEmbedding A B (algebraMap K L)),
    letI := (residueMap h).toAlgebra
    Henselian A →
    ∃ x : B, UnramifiedGenerator h x ∧
      (Residue A)⟮IsLocalRing.residue B x⟯ = separableClosure (Residue A) (Residue B) ∧
      let I := K⟮(x : L)⟯
      ∃ j : IsValuedEmbedding (B.comap I.val.toRingHom) B I.val.toRingHom,
      ∃ P : Subgroup (L ≃ₐ[K] L),
        (∀ σ, σ ∈ P ↔ ∀ a : L, a ≠ 0 → value B a < value B (σ a - a)) ∧
        (FiniteTameConditions h → P = ⊥) ∧
        let T := fixedField P
        let G := Multiplicative (Gamma B ⧸ (valueHom j).range)
        let H := {g : G // (orderOf g).Coprime (ringExpChar (Residue A))}
        ∃ hi : I ≤ T,
          letI := (inclusion hi).toAlgebra
          Module.finrank I T = Nat.card H ∧
          ∃ r : H → Lˣ,
            (∀ g : H, Multiplicative.ofAdd (↑(finiteValue B (r g)) :
              Gamma B ⧸ (valueHom j).range) = g.val ∧
              (r g : L) ^ orderOf g.val ∈ I) ∧
            T = I ⊔ IntermediateField.adjoin K (Set.range (fun g => (r g : L))) ∧
            ∃ i : IsValuedEmbedding A (B.comap T.val.toRingHom) (algebraMap K T),
              DegreeEquality i ∧ StableDegree.{u,v,w,z} i

end JointFoundations.FND03.Valued.Laws
