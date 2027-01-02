import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C02_09

namespace PC2D1.FND06.DiagonalSelector
open FND05.SequenceTrees Analytic Spaces C02_09 Set

noncomputable section
open Classical

def entry (c : Baire) (n m : ℕ) : LabelTree :=
  fun s => c (Encodable.encode (n,m,s))

def codes : Set Baire := {c | ∀ n m, entry c n m ∈ valid}

def evaluate (b : ℕ → Set Baire) (c x : Baire) : Baire := fun n =>
  if h : ∃ m, x ∈ decode b (entry c n m) then Nat.find h else 0

def diagonal (b : ℕ → Set Baire) : Set (Baire × Baire) :=
  {p | p.1 ∈ codes ∧ p.2 = evaluate b p.1 p.1}

namespace Expected
def validity : Prop := coanalytic codes

def represent : Prop :=
  ∀ (b : ℕ → Set Baire), BasisList b → ∀ f : Baire → Baire, Measurable f →
    ∃ c ∈ codes, (∀ n m, decode b (entry c n m) = {x | f x n = m}) ∧ evaluate b c = f

def graph : Prop := ∀ (b : ℕ → Set Baire), BasisList b → coanalytic (diagonal b)

def counterexample : Prop :=
  ∃ b : ℕ → Set Baire, BasisList b ∧
    ∃ P : Set (Baire × Baire), P = (diagonal b)ᶜ ∧ analytic P ∧
      (∀ c, (sectionAt P c)ᶜ.Subsingleton) ∧ dom P = univ ∧
      (∀ c ∉ codes, sectionAt P c = univ) ∧
      (¬ ∃ f : Baire → Baire, Measurable f ∧ ∀ c, (c, f c) ∈ P) ∧
      ¬ ∃ G, MeasurableSet G ∧ IsUniformization P G
end Expected
end
end PC2D1.FND06.DiagonalSelector
