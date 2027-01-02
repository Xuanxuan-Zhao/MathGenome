import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.PartBridge
import Mathlib.Topology.Instances.Rat

namespace PC2D1.FND05.RationalCodes

-- Positive and negative magnitudes. At most one is nonzero in a canonical code.
def zCode (z : ℤ) := Nat.pair z.toNat (-z).toNat
def integer (i : ℕ) : ℤ := (i.unpair.1 : ℤ) - i.unpair.2
def code (q : ℚ) := Nat.pair (zCode q.num) q.den
def rat (i : ℕ) := mkRat (integer i.unpair.1) i.unpair.2
def clip (q : ℚ) := max 0 (min q 1)
def unitRat (i : ℕ) := clip (rat i)
def inverse (i : ℕ) := if rat i = 0 then none else some (code (rat i)⁻¹)
def grid (n k : ℕ) : ℚ := (k : ℚ) / 2 ^ n

noncomputable def center (i : ℕ) : ℝ := rat i
noncomputable def unitCenter (i : ℕ) : Set.Icc (0 : ℝ) 1 :=
  ⟨unitRat i, by
    have h : unitRat i ∈ Set.Icc (0 : ℚ) 1 :=
      ⟨le_max_left .., max_le zero_le_one (min_le_right ..)⟩
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩⟩

def codingSpec : Prop :=
  (∀ z, integer (zCode z) = z) ∧ (∀ q, rat (code q) = q) ∧
  (∀ q ∈ Set.Icc (0 : ℚ) 1, unitRat (code q) = q) ∧
  PrimrecPred (Set.range zCode) ∧ PrimrecPred (Set.range code) ∧
  PrimrecPred (code '' Set.Icc (0 : ℚ) 1) ∧
  Primrec (fun i => zCode (integer i)) ∧
  Primrec (fun i => code (rat i)) ∧ Primrec (fun i => code (unitRat i)) ∧
  Primrec (fun i => zCode (rat i).num) ∧ Primrec (fun i => (rat i).den) ∧
  Primrec₂ (fun i d => code (mkRat (integer i) d))

def integerSpec : Prop :=
  Primrec (fun n : ℕ => zCode n) ∧
  Primrec (fun i => (integer i).natAbs) ∧
  Primrec (fun i => zCode (integer i).sign) ∧
  Primrec (fun i => zCode (-integer i)) ∧
  Primrec₂ (fun i j => zCode (integer i + integer j)) ∧
  Primrec₂ (fun i j => zCode (integer i - integer j)) ∧
  Primrec₂ (fun i j => zCode (integer i * integer j)) ∧
  Primrec₂ (fun i j => zCode (max (integer i) (integer j))) ∧
  PrimrecRel (fun i j => integer i ≤ integer j) ∧
  PrimrecRel (fun i j => integer i < integer j) ∧
  PrimrecRel (fun i j => integer i = integer j)

def arithmeticSpec : Prop :=
  Primrec (fun i => code (-rat i)) ∧ Primrec (fun i => code |rat i|) ∧
  Primrec₂ (fun i j => code (rat i + rat j)) ∧
  Primrec₂ (fun i j => code (rat i - rat j)) ∧
  Primrec₂ (fun i j => code (rat i * rat j)) ∧
  Primrec₂ (fun i j => code (max (rat i) (rat j))) ∧
  Primrec₂ (fun i j => code (min (rat i) (rat j))) ∧
  PrimrecRel (fun i j => rat i ≤ rat j) ∧
  PrimrecRel (fun i j => rat i < rat j) ∧
  PrimrecRel (fun i j => rat i = rat j) ∧
  Primrec inverse ∧
  Primrec₂ (fun i j => if rat j = 0 then none else some (code (rat i / rat j)))

def dyadicSpec : Prop :=
  Primrec (fun n : ℕ => (2 : ℕ) ^ n) ∧
  Primrec (fun n : ℕ => code (2 ^ n)) ∧
  Primrec (fun n : ℕ => code ((2 : ℚ) ^ n)⁻¹) ∧
  Primrec₂ (fun n k => code (grid n k)) ∧
  (∀ n k, k ≤ 2 ^ n → unitRat (code (grid n k)) = grid n k)

def centersSpec : Prop :=
  DenseRange center ∧ DenseRange unitCenter ∧
  Primrec₂ (fun i j => code |rat i - rat j|) ∧
  Primrec₂ (fun i j => code |unitRat i - unitRat j|) ∧
  (∀ i j, dist (center i) (center j) = (↑|rat i - rat j| : ℝ)) ∧
  (∀ i j, dist (unitCenter i) (unitCenter j) = (↑|unitRat i - unitRat j| : ℝ))

end PC2D1.FND05.RationalCodes
