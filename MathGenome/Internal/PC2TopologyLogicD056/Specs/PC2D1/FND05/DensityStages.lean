import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D01_07

namespace PC2D1.FND05.Density
open TrueStages StageApprox Oracle Enumeration
noncomputable section
open Classical

abbrev Approx := ℕ → Set ℕ
abbrev Table := ℕ → ℕ → ℕ

def cut (X : Set ℕ) (b : ℕ) : Answers :=
  fun n => if n < b then some (bit X n) else none

def split (a d : Answers) : Answers :=
  fun n => cond (n % 2 == 0) (a (n / 2)) (d (n / 2))

def testN (S B : Approx) (s : ℕ) :=
  split (cut (B s) s) (cut (S s) (lengthAt S s))

def longest (b : ℕ) (p : ℕ → Prop) : ℕ :=
  Nat.find (show ∃ j, j = b ∨ ¬ p j from ⟨b,.inl rfl⟩)

def ell (S T B : Approx) (s i : ℕ) :=
  longest (if 2*i ≤ s then s else 0) fun j =>
    bounded i (testN S B s) j s = some (characteristic (T s) j)

def k (S B : Approx) (s i : ℕ) :=
  longest (if 2*i+1 ≤ s then s else 0) fun j =>
    bounded i (cut (S s) (lengthAt S s)) j s = some (characteristic (B s) j)

def aUse (l : Log) : ℕ :=
  l.foldr (fun q u => max (cond (q.1 % 2 == 0) (q.1 / 2 + 1) 0) u) 0

def peak (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => max (peak f n) (f n)

def restraint (S T B : Approx) (s i : ℕ) :=
  peak (fun j => aUse (stage i (testN S B s) j s).log) (ell S T B s i)

def pos (s i y : ℕ) := s*s*s + i*s + y + 1

def marked (S : Approx) (K : Table) (s i y : ℕ) : Prop :=
  y < K s i ∧ ∀ t < s, ancestor S t s → ¬ y < K t i

def permitted (S T : Approx) (K R : Table) (s x : ℕ) : Prop :=
  ∃ t < s, ancestor S t s ∧ ∃ i < t, ∃ y < t,
    marked S K t i y ∧ x = pos t i y ∧ y ∈ T s ∧ y ∉ T (parent S s) ∧
    ∀ u < s, ancestor S u s → ∀ j < i+1, R u j ≤ x

structure Stages (S T B : Approx) : Prop where
  effectiveN : Computable₂ (ell S T B)
  effectiveP : Computable₂ (k S B)
  effectiveR : Computable₂ (restraint S T B)
  effectiveM : Computable (fun p : ℕ × ℕ × ℕ => bit {y | marked S (k S B) p.1 p.2.1 y} p.2.2)
  initial : B 0 = ∅
  entries : ∀ s x, x ∈ B (s+1) ↔ x ∈ B s ∨ permitted S T (k S B) (restraint S T B) (s+1) x
  bounds : ∀ s i, ell S T B s i ≤ s ∧ k S B s i ≤ s ∧ restraint S T B s i ≤ s
  fresh : ∀ s i y, marked S (k S B) s i y →
    i < s ∧ y < s ∧ s < pos s i y ∧ y < pos s i y ∧
    ∀ t j z, marked S (k S B) t j z →
      (t < s → pos t j z < pos s i y) ∧
      (pos t j z = pos s i y → t = s ∧ j = i ∧ z = y)
  unique : ∀ s t i y, ancestor S s t → marked S (k S B) s i y →
    marked S (k S B) t i y → s = t
  coverage : ∀ s i y, y < k S B s i →
    ∃ t, ancestor S t s ∧ marked S (k S B) t i y

def Expected : Prop := ∀ D C, CE D → CE C →
  ∃ S T B A, Presentation S D ∧ Presentation T C ∧ Presentation B A ∧ CE A ∧ Stages S T B

end
end PC2D1.FND05.Density
