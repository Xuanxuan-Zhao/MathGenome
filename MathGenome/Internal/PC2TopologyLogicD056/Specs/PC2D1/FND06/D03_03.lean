import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.CodePullback
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C05_05

namespace PC2D1.FND06.D03_03.Expected
open FND05 Lightface SequenceTrees BorelSyntax CodePullback
universe u v

def separation : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (z : Base) (D : Presented.Data X),
    Presented.Recursive z D → ∀ A B, Presented.Sigma11 z D A → Presented.Sigma11 z D B →
    Disjoint A B → ∃ T : Code z, A ⊆ points D T ∧ Disjoint (points D T) B

def codes : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (z : Base) (D : Presented.Data X),
    Presented.Recursive z D → ∀ A, (∃ T : Code z, points D T = A) ↔ Presented.Delta11 z D A

/-- Use the first digit as the integer input, ignoring all remaining digits. -/
def integers : Prop :=
  C05_05.Expected.integerSets ∧ C05_05.Expected.reals ∧
  ∀ z (A : Set ℕ), (∃ T : Code z, ∀ p : Baire, p ∈ denotes T ↔ p 0 ∈ A) ↔
    Delta11 (m := 1) (r := 0) z (fun a _ => a 0 ∈ A)

def substitution : Prop :=
  ∀ {X : Type u} {Y : Type v} (z : Base) (c : X → Baire) (d : Y → Baire)
    (f : X → Y) (G : Lightface.Relation 0 2), Delta11 z G →
    (∀ x p, G Fin.elim0 ![p,c x] ↔ p = d (f x)) →
    ∀ A, (Presented.SigmaOn z d A → Presented.SigmaOn z c (f ⁻¹' A)) ∧
      (Presented.PiOn z d A → Presented.PiOn z c (f ⁻¹' A)) ∧
      (Presented.DeltaOn z d A → Presented.DeltaOn z c (f ⁻¹' A))

def presentedSubstitution : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    (z : Base) (D : Presented.Data X) (E : Presented.Data Y), FastCodes.Available z E →
    ∀ (f : X → Y) (G : Lightface.Relation 0 2), Delta11 z G →
    (∀ x y, G Fin.elim0 ![Presented.canonical E y,Presented.canonical D x] ↔ f x = y) →
    ∀ A, (Presented.Sigma11 z E A → Presented.Sigma11 z D (f ⁻¹' A)) ∧
      (Presented.Pi11 z E A → Presented.Pi11 z D (f ⁻¹' A)) ∧
      (Presented.Delta11 z E A → Presented.Delta11 z D (f ⁻¹' A))

def hyper : Prop :=
  ∀ z (x y : Baire), Delta11 (m := 2) (r := 0) z (fun a _ => x (a 0) = a 1) →
    ∀ P : Lightface.Relation 2 1, Arithmetic z P →
    (∀ a, P a (fun _ => x) ↔ y (a 0) = a 1) →
    Delta11 (m := 2) (r := 0) z (fun a _ => y (a 0) = a 1)

def numbers : Prop := C05_01.Expected.numbers ∧
  ∀ {m r} z (P : Lightface.Relation (m+1) r), Delta11 z P →
    Delta11 (m := m) (r := r) z (fun a x => ∃ n, P (Fin.cons n a) x) ∧
    Delta11 (m := m) (r := r) z (fun a x => ∀ n, P (Fin.cons n a) x)
end PC2D1.FND06.D03_03.Expected
