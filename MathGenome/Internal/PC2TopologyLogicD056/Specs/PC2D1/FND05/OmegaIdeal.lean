import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C03_02
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D03_05
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMTrees
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.BinaryTrees

namespace PC2D1.FND05.OmegaIdeal
open PC2D1.FND04 TwoSort RM RMTrees BinaryTrees SequenceTrees
local instance : (Arithmetic.lang []).Structure Nat := Arithmetic.standard

def Ideal (I : Set (Set ℕ)) : Prop :=
  I.Nonempty ∧ (∀ X ∈ I, ∀ Y, Oracle.turingLE Y X → Y ∈ I) ∧
    ∀ X ∈ I, ∀ Y ∈ I, Oracle.join X Y ∈ I

def Paths (I : Set (Set ℕ)) : Prop :=
  ∀ T : BitTree, BinaryTrees.code '' T.val ∈ I → IsInfinite T →
    ∃ x : Cantor, asSet x ∈ I ∧ IsPath T x

def JumpClosed (I : Set (Set ℕ)) : Prop := ∀ X ∈ I, Oracle.jump X ∈ I

def pairN (x y : ℕ) := (x+y)*(x+y)+x+1

def represents (s : BitWord) (n : ℕ) : Prop :=
  ∃ b d, n = pairN s.length (pairN b d) ∧
    ∀ i : Fin s.length, b % (1+(i.val+1)*d) = (s.get i).toNat

def records (T : BitTree) : Set ℕ :=
  {n | ∃ s ∈ T.val, IsLeast {m | represents s m} n}

def graph (x : Cantor) : Set ℕ := Set.range fun i => pairN i (x i).toNat

namespace Expected
def base : Prop := ∀ (I : Set (Set ℕ)) [Nonempty I], Models I RCA0 ↔ Ideal I
def arithmetic : Prop := ∀ (I : Set (Set ℕ)) [Nonempty I], Ideal I →
  (Models I ACA0 ↔ JumpClosed I)
def konig : Prop := ∀ (I : Set (Set ℕ)) [Nonempty I], Ideal I →
  (Models I WKL0 ↔ Paths I)
def computation : Prop := RMOracleBounded.Expected.standard ∧
  ∀ (I : Set (Set ℕ)) [Nonempty I] (ρ : ℕ → ℕ) (η : ℕ → I) u,
    (RMOracle.diagonal u).Realize I ρ η ↔ ρ 0 ∈ Oracle.jump (η u).val

def conversions : Prop :=
  ∃ a b c d : ℕ,
    (∀ T : BitTree,
      Oracle.computes a (BinaryTrees.code '' T.val) (Oracle.characteristic (records T)) ∧
      Oracle.computes b (records T) (Oracle.characteristic (BinaryTrees.code '' T.val))) ∧
    (∀ x : Cantor, Oracle.computes c (asSet x) (Oracle.characteristic (graph x))) ∧
    ∀ (I : Set (Set ℕ)) [Nonempty I] (ρ : ℕ → ℕ) (η : ℕ → I),
      ((infiniteTree 0).Realize I ρ η ∧ (binaryTree 0).Realize I ρ η ↔
        ∃ T : BitTree, IsInfinite T ∧ (η 0).val = records T) ∧
      ∀ T : BitTree, (η 0).val = records T →
        (∀ x : Cantor, IsPath T x → (η 1).val = graph x → (path 0 1).Realize I ρ η) ∧
        ((path 0 1).Realize I ρ η → ∃ x : Cantor, IsPath T x ∧
          Oracle.computes d (η 1).val (Oracle.characteristic (asSet x)))
end Expected
end PC2D1.FND05.OmegaIdeal
