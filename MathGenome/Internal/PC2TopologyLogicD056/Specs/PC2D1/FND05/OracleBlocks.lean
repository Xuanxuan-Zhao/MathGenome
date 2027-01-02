import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Oracle
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.CompileBlocks

namespace PC2D1.FND05.OracleBlocks
open Oracle FND04.PairData
noncomputable section

abbrev Family := Set ℕ → ℕ → Part ℕ
def Uniform (f : Family) := ∃ e, ∀ X x, phi e X x = f X x

def graph (a : ℕ → ℕ) : Set ℕ := {z | a (fstT z) = sndT z}

def iteration (g h : Family) (X : Set ℕ) (x : ℕ) : ℕ → Part ℕ
  | 0 => g X x
  | j+1 => (iteration g h X x j).bind fun v => h X (pairT x (pairT j v))

def search (g : Family) (X : Set ℕ) (x : ℕ) :=
  Nat.rfind fun j => (g X (pairT x j)).map (fun v => decide (v = 0))

namespace Spec
def basic : Prop :=
  (∀ f : ℕ → ℕ, Primrec f → Uniform fun _ x => Part.some (f x)) ∧
  Uniform (fun X x => Part.some (characteristic X x))
def composition : Prop := ∀ f g : Family, Uniform f → Uniform g →
  Uniform (fun X x => (f X x).bind (g X)) ∧
  Uniform (fun X x => (f X x).bind fun y => (g X x).map (pairT y))
def recursion : Prop := ∀ g h : Family, Uniform g → Uniform h →
  Uniform (fun X z => iteration g h X (fstT z) (sndT z))
def minimization : Prop := ∀ g : Family, Uniform g → Uniform (search g)
def interpreter : Prop := Uniform (fun X z => phi (fstT z) X (sndT z))
def substitution : Prop := ∃ sub : ℕ → ℕ → ℕ, Primrec₂ sub ∧
  ∀ d e X Y, computes d X (characteristic Y) → phi (sub d e) X = phi e Y
def sequences : Prop :=
  (∀ a i j, pairT i j ∈ graph a ↔ a i = j) ∧
  (∃ e, ∀ a, computes e (graph a) a) ∧
  (∃ test : ℕ → ℕ → ℕ, Primrec₂ test ∧
    ∀ a z, test z (a (fstT z)) = characteristic (graph a) z) ∧
  (∃ transform : ℕ → ℕ, Primrec transform ∧
    ∀ d X a, computes d X a → computes (transform d) X (characteristic (graph a)))
end Spec
end
end PC2D1.FND05.OracleBlocks
