import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.SequenceTrees
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.StringCodes
import Mathlib.Topology.Perfect
import Mathlib.Data.Set.Finite.Lattice

namespace PC2D1.FND05.BinaryTrees
open SequenceTrees

abbrev BitWord := Word Bool
abbrev BitTree := SequenceTrees.Tree Bool
abbrev cylinder := SequenceTrees.cylinder (α := Bool)
abbrev body := SequenceTrees.body (α := Bool)
abbrev IsPerfect (P : Set Cantor) := Perfect P

def IsPath (T : BitTree) (x : Cantor) : Prop := x ∈ body T

def IsInfinite (T : BitTree) : Prop :=
  ∀ n : ℕ, ∃ s ∈ T.val, n ≤ s.length

def code (s : BitWord) : ℕ := StringCodes.code (s.map Bool.toNat)

def asSet (x : Cantor) : Set ℕ := {i | x i = true}

noncomputable def bits (A : Set ℕ) : Cantor := by
  classical
  exact fun i => decide (i ∈ A)

/-- Off the range of binary codes the canonical oracle answers false. -/
noncomputable def characteristic (T : BitTree) : Cantor := bits (code '' T.val)

def nodeTest (oracle : Cantor) (s : BitWord) : Bool := oracle (code s)

def level : ℕ → List BitWord
  | 0 => [[]]
  | n+1 => (level n).map (false :: ·) ++ (level n).map (true :: ·)

def levelTest (oracle : Cantor) (n : ℕ) : Bool := (level n).any (nodeTest oracle)

namespace Expected
def BitWordType := Type
def BitTreeType := Type
def cylinderType := BitWord → Set Cantor
def bodyType := BitTree → Set Cantor
def IsPerfectType := Set Cantor → Prop
def IsPathType := BitTree → Cantor → Prop
def IsInfiniteType := BitTree → Prop
def codeType := BitWord → ℕ
def asSetType := Cantor → Set ℕ
def bitsType := Set ℕ → Cantor
def characteristicType := BitTree → Cantor
def nodeTestType := Cantor → BitWord → Bool
def levelType := ℕ → List BitWord
def levelTestType := Cantor → ℕ → Bool

def bits_true : Prop := ∀ (A : Set ℕ) (i : ℕ), bits A i = true ↔ i ∈ A
def bits_asSet : Prop := ∀ x : Cantor, bits (asSet x) = x
def asSet_bits : Prop := ∀ A : Set ℕ, asSet (bits A) = A
def code_injective : Prop := Function.Injective code
def mem_level : Prop := ∀ (s : BitWord) (n : ℕ), s ∈ level n ↔ s.length = n
def nodeTest_true : Prop := ∀ (T : BitTree) (s : BitWord),
  nodeTest (characteristic T) s = true ↔ s ∈ T.val
def levelTest_true : Prop := ∀ (T : BitTree) (n : ℕ),
  levelTest (characteristic T) n = true ↔ ∃ s ∈ T.val, s.length = n
def path_iff : Prop := ∀ (T : BitTree) (x : Cantor),
  IsPath T x ↔ ∀ n, nodeTest (characteristic T) (initial x n) = true
def infinite_iff_levels : Prop := ∀ T : BitTree,
  IsInfinite T ↔ ∀ n, levelTest (characteristic T) n = true
def infinite_iff : Prop := ∀ T : BitTree, IsInfinite T ↔ T.val.Infinite
def cylinder_basis : Prop :=
  TopologicalSpace.IsTopologicalBasis (Set.range BinaryTrees.cylinder)
end Expected
end PC2D1.FND05.BinaryTrees
