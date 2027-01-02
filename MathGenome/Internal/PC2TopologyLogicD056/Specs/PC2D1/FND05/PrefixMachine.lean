import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Enumeration
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.WordWeight
import Mathlib.Data.ENat.Lattice

namespace PC2D1.FND05.PrefixMachine
open BinaryTrees WordWeight FND04.PairData
open scoped ENat
noncomputable section

abbrev WordMap : Type :=
  BitWord → Part BitWord

/-- On every binary input code the numerical program must agree even on divergence. -/
def PartialComputable : WordMap → Prop :=
  fun f => ∃ e, ∀ p, Register.phi e (code p) = Part.map code (f p)

def PrefixFree : Set BitWord → Prop :=
  fun D => ∀ p ∈ D, ∀ q ∈ D, List.IsPrefix p q → p = q

def IsPrefixMachine : WordMap → Prop :=
  fun f => PartialComputable f ∧ PrefixFree {p | (f p).Dom}

abbrev Machine : Type :=
  {f : WordMap // IsPrefixMachine f}

/-- The empty infimum is infinity. Every nonempty family of natural lengths has a least element. -/
def complexity : Machine → BitWord → ℕ∞ :=
  fun M u => ⨅ (p : BitWord) (_ : u ∈ M.val p), (p.length : ℕ∞)

def Simulates : Machine → Machine → Prop :=
  fun U M => ∃ w : BitWord, ∀ p, U.val (w ++ p) = M.val p

def Universal : Machine → Prop :=
  fun U => ∀ M, Simulates U M

/-- Zero is silence. Each occurrence occupies its own stage, even for repeated pairs. -/
def requestOutput : RequestStream → ℕ → ℕ :=
  fun r s => (r s).elim 0 fun a => pairT a.1 (code a.2) + 1

def ComputableRequests : RequestStream → Prop :=
  fun r => Enumeration.OutputStream (requestOutput r)

def KraftBound : RequestStream → Prop :=
  fun r => requestWeight r ≤ 1

/-- Here the first coordinate is a row index. Overlaps are measured by openWeight on the union. -/
def row : RequestStream → ℕ → Set SequenceTrees.Cantor :=
  fun r n => {x | ∃ s u, r s = some (n, u) ∧ x ∈ BinaryTrees.cylinder u}

def UniformlyCEOpen : (ℕ → Set SequenceTrees.Cantor) → Prop :=
  fun V => ∃ r, ComputableRequests r ∧ row r = V

def MartinLofTest : (ℕ → Set SequenceTrees.Cantor) → Prop :=
  fun V => UniformlyCEOpen V ∧ ∀ n, openWeight (V n) ≤ lengthWeight n

def Captures : (ℕ → Set SequenceTrees.Cantor) → SequenceTrees.Cantor → Prop :=
  fun V x => ∀ n, x ∈ V n

def Random : SequenceTrees.Cantor → Prop :=
  fun x => ¬ ∃ V, MartinLofTest V ∧ Captures V x

namespace Expected
def WordMapType := Type
def PartialComputableType := WordMap → Prop
def PrefixFreeType := Set BitWord → Prop
def IsPrefixMachineType := WordMap → Prop
def MachineType := Type
def complexityType := Machine → BitWord → ℕ∞
def SimulatesType := Machine → Machine → Prop
def UniversalType := Machine → Prop
def requestOutputType := RequestStream → ℕ → ℕ
def ComputableRequestsType := RequestStream → Prop
def KraftBoundType := RequestStream → Prop
def rowType := RequestStream → ℕ → Set SequenceTrees.Cantor
def UniformlyCEOpenType := (ℕ → Set SequenceTrees.Cantor) → Prop
def MartinLofTestType := (ℕ → Set SequenceTrees.Cantor) → Prop
def CapturesType := (ℕ → Set SequenceTrees.Cantor) → SequenceTrees.Cantor → Prop
def RandomType := SequenceTrees.Cantor → Prop
end Expected
end
end PC2D1.FND05.PrefixMachine
