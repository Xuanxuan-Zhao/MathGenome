import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D03_03
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D03_02
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C01_03

namespace PC2D1.FND06.EffectiveBases
open FND05 Lightface SequenceTrees C05_01 C05_02 Oracle BorelSyntax FND04.PairData
noncomputable section
universe u

abbrev Power (s : Set Baire) (k : ℕ) := Fin k → s
def pack {s : Set Baire} {k : ℕ} (x : Power s k) : Baire := real (fun i => (x i).val)
def basic (z : Base) {s : Set Baire} {k : ℕ} (A : Set (Power s k)) :=
  Sigma11 z (reals (pack '' A))
def basis (z : Base) (s : Set Baire) (k : ℕ) := {A : Set (Power s k) | basic z A}
def tau (z : Base) (s : Set Baire) (k : ℕ) := TopologicalSpace.generateFrom (basis z s k)
def domain (z : Base) (s : Set Baire) :=
  ∀ k, Delta11 z (reals (Set.range (@pack s k)))
def sectionAt (z : Base) (e : ℕ) : Set Baire :=
  {x | universal (m := 0) (r := 1) z (Fin.cons e Fin.elim0) (fun _ => x)}
def legal (z : Base) (n : ℕ) :=
  Disjoint (sectionAt z (fstT n)) (sectionAt z (sndT n))
def test (D : ℕ → SyntaxTree) (b : Prop) : Lightface.Relation 1 1 :=
  fun a x => ∃ A, Assignment (D (a 0)) (x 0) A ∧ ([] ∈ A ↔ b)
def edge {X : Type u} {s : Set Baire} (f : s → X) (E : Set (X × X)) :
    Set (Power s 2) := {x | (f (x 0), f (x 1)) ∈ E}

namespace Expected
def presentation : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] (E : Set (X × X)),
    @MeasurableSet _ (borel (X × X)) E →
    ∃ s : Set Baire, IsClosed s ∧ ∃ f : s → X, Continuous f ∧ Function.Bijective f ∧
      ∃ p : Set ℕ, domain (some p) s ∧ Delta11 (some p) (reals s) ∧
        Delta11 (some p) (reals (pack '' edge f E)) ∧
        Delta11 (some p) (reals (pack '' (edge f E)ᶜ))

def topology : Prop :=
  ∀ z s, domain z s → ∀ k,
    (basis z s k).Countable ∧
    @TopologicalSpace.IsTopologicalBasis (Power s k) (tau z s k) (basis z s k) ∧
    (∀ A B : Set (Power s k), basic z A → basic z B → basic z (A ∩ B)) ∧
    (∀ A : Set (Power s (k+1)), basic z A → basic z (Fin.tail '' A)) ∧
    (∀ A : ℕ → Set (Power s k),
      Sigma11 (m := 1) (r := 1) z (fun a x => x 0 ∈ pack '' A (a 0)) →
      basic z (⋂ i, A i))

def coding : Prop :=
  (∀ z A, Sigma11 z (reals A) ↔ ∃ e, sectionAt z e = A) ∧
  (∀ z, Pi11 z (integers {i | legal z i})) ∧
  ∃ k l : ℕ → ℕ, Primrec k ∧ Primrec l ∧ ∀ z, ∃ D : ℕ → SyntaxTree,
    (∀ i, computes (k i) (oracle z) (characteristic (StringCodes.code '' (D i).tree.val)) ∧
      computes (l i) (oracle z) (fun q => encode false ((D i).label (StringCodes.decode q)))) ∧
    (∀ b : Prop, Sigma11 z (test D b)) ∧
    (∀ i, legal z i → ∃ h : Valid z (D i),
      sectionAt z (fstT i) ⊆ denotes ⟨D i,h⟩ ∧ Disjoint (denotes ⟨D i,h⟩) (sectionAt z (sndT i)) ∧
      ∀ a : Numbers 1, a 0 = i → ∀ x : Reals 1, ∀ b : Prop,
        test D b a x ↔ (x 0 ∈ denotes ⟨D i,h⟩ ↔ b)) ∧
    ∀ A, Delta11 z (reals A) ↔ ∃ i, legal z i ∧ ∃ h : Valid z (D i), denotes ⟨D i,h⟩ = A
end Expected
end
end PC2D1.FND06.EffectiveBases
