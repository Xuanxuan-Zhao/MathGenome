import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D03_06a
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C05_02

namespace PC2D1.FND06.OrderTable
open FND05 Lightface KBOrder Oracle SequenceTrees C05_05 D03_06a FND04.PairData
noncomputable section

def program (z : Base) (e : ℕ) : Code :=
  ofName {q | 1 ∈ phi e (oracle z) q}

def valid (z : Base) (e : ℕ) : Prop :=
  (∀ q, 0 ∈ phi e (oracle z) q ∨ 1 ∈ phi e (oracle z) q) ∧ linear (program z e)

abbrev Graph := ℕ → ℕ → Prop
def row (x : Baire) (e : ℕ) : Graph := fun i j => x (pairT e (pairT i j)) = 1

/-- The two predecessor segments are fully matched. -/
def below (E L : Code) (R : Graph) (i j : ℕ) :=
  i ∈ E.dom ∧ j ∈ L.dom ∧
  (∀ a, E.rel a i → ∃ b, L.rel b j ∧ R a b) ∧
  (∀ b, L.rel b j → ∃ a, E.rel a i ∧ R a b)

/-- Strict comparison in both directions enforces injectivity and functionality
on linear orders. The reverse implication in the second clause forces a match
whenever both points are least unused. -/
def Match (E L : Code) (R : Graph) :=
  (∀ i j a b, R i j → R a b → (E.rel a i ↔ L.rel b j)) ∧
  ∀ i j, R i j ↔ below E L R i j

def Answer (z : Base) (K L : Code) (x : Baire) :=
  (∀ q, x q = 0 ∨ x q = 1) ∧
  Match L K (row x 0) ∧ (∀ i, i ∈ L.dom → ∃ j, row x 0 i j) ∧
  ∀ e, (valid z e → Match (program z e) L (row x (e+1))) ∧
    (¬ valid z e → ∀ i j, ¬ row x (e+1) i j)

def Uniform (z : Base) (E : ℕ → Code) :=
  ∃ f : ℕ → ℕ, Primrec f ∧ ∀ i, computes (f i) (oracle z) (characteristic (name (E i)))

def Expected.table : Prop :=
  ∀ (z : Base) (A : Set ℕ), Pi11 z (C05_02.integers A) →
    ∃ (K : Code) (L : ℕ → Code), turingLE (name K) (oracle z) ∧ linear K ∧ K ∉ WO ∧
      (∃ h : wfPart K ∈ WO, orderType (wfPart K) h = omegaOne z) ∧
      (∀ f ∈ HYP z, ¬ ∀ i, K.rel (f (i+1)) (f i)) ∧
      Uniform z L ∧ (∀ n, linear (L n) ∧ (n ∈ A ↔ L n ∈ WO)) ∧
      Arithmetic (m := 1) (r := 1) z (fun a x => Answer z K (L (a 0)) (x 0)) ∧
      ∀ n, (n ∈ A → ∃ x, Answer z K (L n) x ∧ x ∈ HYP z ∧
        ∀ y, Answer z K (L n) y → y = x) ∧
        (n ∉ A → ∀ x, Answer z K (L n) x → x ∉ HYP z)

/-- The field and comparison tests in this normal form are uniformly
recursive relative to the base. -/
def Expected.reduction : Prop :=
  ∀ z K L x, turingLE (name L) (oracle z) → linear L → L ∉ WO →
    linear K → (∃ h : wfPart K ∈ WO, orderType (wfPart K) h = omegaOne z) →
    Answer z K L x → ∀ B, Delta11 z (C05_02.integers B) →
    ∃ (f : ℕ → ℕ) (k : ℕ), Primrec f ∧ k ∈ (wfPart L).dom ∧
      ∀ j, valid z (f j) ∧ (j ∈ B ↔ ∀ i, i ∈ (program z (f j)).dom →
        ∃ b, L.rel b k ∧ row x (f j + 1) i b)
end
end PC2D1.FND06.OrderTable
