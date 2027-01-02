import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D03_01

namespace PC2D1.FND06.D03_11a
open FND05 Lightface SequenceTrees Analytic
universe u v
variable {X : Type u} {Y : Type v}

def Covers (A : Set (X × Y)) (D : Set (X × ℕ)) (R : Set (X × ℕ × Y)) :=
  ∀ x y, (x,y) ∈ A → ∃ e, (x,e) ∈ D ∧ (x,e,y) ∉ R

def IndexSigma (z : Base) (c : X → Baire) (D : Set (X × ℕ)) :=
  ∃ P : Lightface.Relation 1 1, Sigma11 z P ∧
    ∀ x e, (x,e) ∈ D ↔ P (fun _ => e) (fun _ => c x)

namespace Expected

def classicalShrink : Prop :=
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [PolishSpace X]
    [TopologicalSpace Y] [PolishSpace Y]
    (A : Set (X × Y)) (D : Set (X × ℕ)) (R : Set (X × ℕ × Y)),
    analytic A → coanalytic D → analytic R → Covers A D R →
    ∃ B, B ⊆ D ∧ @MeasurableSet _ (borel (X × ℕ)) B ∧ Covers A B R

def effectiveShrink : Prop :=
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (z : Base) (E : Presented.Data X) (F : Presented.Data Y),
    FastCodes.Available z E → FastCodes.Available z F →
    ∀ (A : Set (X × Y)) (D : Set (X × ℕ)) (R : Set (X × ℕ × Y)),
    (∃ P : Lightface.Relation 0 2, Sigma11 z P ∧ ∀ x y, (x,y) ∈ A ↔
      P Fin.elim0 ![Presented.canonical E x, Presented.canonical F y]) →
    IndexSigma z (Presented.canonical E) Dᶜ →
    (∃ Q : Lightface.Relation 1 2, Sigma11 z Q ∧ ∀ x e y, (x,e,y) ∈ R ↔
      Q (fun _ => e) ![Presented.canonical E x, Presented.canonical F y]) →
    Covers A D R →
    ∃ B, B ⊆ D ∧ IndexSigma z (Presented.canonical E) B ∧
      IndexSigma z (Presented.canonical E) Bᶜ ∧ Covers A B R

end Expected
end PC2D1.FND06.D03_11a
