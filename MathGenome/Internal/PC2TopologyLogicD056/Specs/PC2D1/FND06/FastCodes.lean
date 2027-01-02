import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Presented

namespace PC2D1.FND06.FastCodes
open FND05 SequenceTrees Presented
noncomputable section
universe u
inductive Kind where
  | canon | balls | arbitrary

variable {X : Type u} [TopologicalSpace X]

def Names (D : Data X) : Kind → Baire → X → Prop
  | .canon, p, x => canonical D x = p
  | .balls, p, x => diagram D x = p
  | .arbitrary, p, x => Strict D p x

def Available (z : Lightface.Base) (D : Data X) : Prop :=
  Recursive z D ∨ @MetricNames.Presentation X D.metric D.centers

def imageRel (D : Data X) (k : Kind) (A : Set X) : Lightface.Relation 0 1 :=
  fun _ y => ∃ x ∈ A, Names D k (y 0) x

def OnNames (D : Data X) (k : Kind) (A : Set X) (P : Lightface.Relation 0 1) : Prop :=
  ∀ x p, Names D k p x → (x ∈ A ↔ P Fin.elim0 (fun _ => p))

namespace Expected
def arithmetic : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (z : Lightface.Base) (D : Data X), Available z D →
  ∀ k l, Lightface.Arithmetic (m := 0) (r := 1) z (fun _ y => ∃ x, Names D k (y 0) x) ∧
    Lightface.Arithmetic (m := 0) (r := 2) z
      (fun _ y => ∃ x, Names D k (y 0) x ∧ Names D l (y 1) x)

def topology : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (D : Data X),
    (∀ k p x y, Names D k p x → Names D k p y → x = y) ∧
    ∀ c ∈ ({canonical D, diagram D} : Set (X → Baire)),
      @Measurable X Baire (borel X) _ c ∧ Function.Injective c ∧
      ∃ d : Set.range c → X, Continuous d ∧ ∀ x, d ⟨c x,x,rfl⟩ = x

def computation : Prop :=
  ∃ e, ∀ {X : Type u} [TopologicalSpace X] (D : Data X) (x : X) (A : Set ℕ),
    Oracle.computes e (Oracle.join A (Lightface.graph (diagram D x))) (canonical D x)

def classes : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (z : Lightface.Base) (D : Data X), Available z D →
  ∀ A : Set X,
    (Sigma11 z D A ↔ SigmaOn z (diagram D) A) ∧
    (Pi11 z D A ↔ PiOn z (diagram D) A) ∧
    (Delta11 z D A ↔ DeltaOn z (diagram D) A) ∧
    ∀ k,
      (Sigma11 z D A ↔ Lightface.Sigma11 z (imageRel D k A)) ∧
      (Pi11 z D A ↔ Lightface.Sigma11 z (imageRel D k Aᶜ)) ∧
      (Sigma11 z D A ↔ ∃ P, Lightface.Sigma11 z P ∧ OnNames D k A P) ∧
      (Pi11 z D A ↔ ∃ P, Lightface.Pi11 z P ∧ OnNames D k A P) ∧
      (Delta11 z D A ↔ ∃ P, Lightface.Delta11 z P ∧ OnNames D k A P)
end Expected
end
end PC2D1.FND06.FastCodes
