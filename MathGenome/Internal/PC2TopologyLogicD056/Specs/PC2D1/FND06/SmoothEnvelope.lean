import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.EffectiveBases
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C04_01

namespace PC2D1.FND06.SmoothEnvelope
open EffectiveBases FND05 SequenceTrees Lightface C05_02 BorelSyntax
noncomputable section
variable {s : Set Baire}
abbrev Point (s : Set Baire) := Power s 1
def coord (x : Power s 2) (i : Fin 2) : Point s := fun _ => x i
def pairs (R : Point s → Point s → Prop) : Set (Power s 2) :=
  {x | R (coord x 0) (coord x 1)}
def envelope (z : Base) (E : Setoid (Point s)) (x y : Point s) :=
  letI : TopologicalSpace (Point s) := tau z s 1
  (x,y) ∈ closure {p : Point s × Point s | E.r p.1 p.2}
def invariant (E : Setoid (Point s)) (A : Set (Point s)) :=
  ∀ x y, E.r x y → (x ∈ A ↔ y ∈ A)
def sat (E : Setoid (Point s)) (A : Set (Point s)) : Set (Point s) :=
  {y | ∃ x ∈ A, E.r x y}
def effective (z : Base) (A : Set (Point s)) := Delta11 z (reals (pack '' A))

namespace Expected
def separation : Prop :=
  ∀ {s : Set Baire} (z : Base) (E : Setoid (Point s)), domain z s → basic z (pairs E.r) →
    ∀ A B : Set (Point s), basic z A → basic z B → (∀ x ∈ A, ∀ y ∈ B, ¬ E.r x y) →
    ∃ C : ℕ → Set (Point s),
      Delta11 (m := 1) (r := 1) z (fun a x => x 0 ∈ pack '' C (a 0)) ∧
      sat E A ⊆ C 0 ∧ (∀ i, sat E (C i) ⊆ C (i+1)) ∧
      (∀ i, Disjoint (C i) (sat E B)) ∧
      A ⊆ ⋃ i, C i ∧ Disjoint (⋃ i, C i) B ∧ invariant E (⋃ i, C i) ∧
      effective z (⋃ i, C i) ∧ ∃ c : Code z, denotes c = pack '' (⋃ i, C i)

def agreement : Prop :=
  ∀ {s : Set Baire} (z : Base) (E : Setoid (Point s)), domain z s → basic z (pairs E.r) →
    ∀ x y, envelope z E x y ↔
      ∀ A, effective z A → invariant E A → (x ∈ A ↔ y ∈ A)

def smooth : Prop :=
  ∀ {s : Set Baire} (z : Base) (E : Setoid (Point s)), IsClosed s → domain z s →
    basic z (pairs E.r) → ∃ h : Equivalence (envelope z E),
      C04_01.HasSeparatingFamily ⟨_,h⟩ ∧ C04_01.Smooth ⟨_,h⟩

def analytic : Prop :=
  ∀ {s : Set Baire} (z : Base) (E : Setoid (Point s)), domain z s → basic z (pairs E.r) →
    basic z (pairs (envelope z E))
end Expected
end
end PC2D1.FND06.SmoothEnvelope
