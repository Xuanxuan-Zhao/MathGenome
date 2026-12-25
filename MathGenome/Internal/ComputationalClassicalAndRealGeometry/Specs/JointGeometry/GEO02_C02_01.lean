import Mathlib.Data.Finsupp.MonomialOrder.DegLex
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C02_01_Dickson

/-! Independent statements and comparison algorithms for GEO02-C02-01. -/

namespace JointGeometry.Specs.MonomialOrders

open scoped MonomialOrder

universe u

/-- Exponents of monomials in finitely many indexed variables. -/
abbrev Exponent (n : ℕ) := Fin n →₀ ℕ

/-- Scan comparisons in increasing index order, stopping at the first unequal pair. -/
def firstComparison : (n : ℕ) → (Fin n → Ordering) → Ordering
  | 0, _ => .eq
  | n + 1, cmp => (cmp 0).then (firstComparison n fun j => cmp j.succ)

/-- Compare at the first variable of disagreement. -/
def lexCompare {n : ℕ} (a b : Exponent n) : Ordering :=
  firstComparison n fun i => compare (a i) (b i)

/-- Compare total degree, then use lexicographic order. -/
def gradedLexCompare {n : ℕ} (a b : Exponent n) : Ordering :=
  (compare a.degree b.degree).then (lexCompare a b)

/-- Compare total degree, then compare exponents in reverse variable order
with the larger exponent coming first. -/
def gradedReverseLexCompare {n : ℕ} (a b : Exponent n) : Ordering :=
  (compare a.degree b.degree).then
    (firstComparison n fun i => compare (b i.rev) (a i.rev))

/-- A partition of the variables is presented by a bijection with an indexed
disjoint union of the blocks. The bijection fixes the indexing inside each block. -/
abbrev BlockPartition (n k : ℕ) (size : Fin k → ℕ) :=
  Fin n ≃ (Σ i : Fin k, Fin (size i))

/-- Restrict an exponent vector to one block of the partition. -/
def blockPart {n k : ℕ} {size : Fin k → ℕ} (e : BlockPartition n k size)
    (i : Fin k) (a : Exponent n) : Exponent (size i) :=
  { toFun := fun j => a (e.symm ⟨i, j⟩)
    support := Finset.univ.filter (fun j => a (e.symm ⟨i, j⟩) ≠ 0)
    mem_support_toFun := by simp }

/-- Use the supplied constituent comparators in order of increasing block index. -/
def blockCompare {n k : ℕ} {size : Fin k → ℕ} (e : BlockPartition n k size)
    (cmp : ∀ i, Exponent (size i) → Exponent (size i) → Ordering)
    (a b : Exponent n) : Ordering :=
  firstComparison k fun i => cmp i (blockPart e i a) (blockPart e i b)

def lexLess {n : ℕ} (a b : Exponent n) : Prop :=
  ∃ i : Fin n, (∀ j < i, a j = b j) ∧ a i < b i

def gradedReverseLexLess {n : ℕ} (a b : Exponent n) : Prop :=
  a.degree < b.degree ∨
    a.degree = b.degree ∧ ∃ i : Fin n, (∀ j > i, a j = b j) ∧ b i < a i

def blockLess {n k : ℕ} {size : Fin k → ℕ} (e : BlockPartition n k size)
    (orders : ∀ i, MonomialOrder.{0, u} (Fin (size i))) (a b : Exponent n) : Prop :=
  ∃ i : Fin k, (∀ j < i, blockPart e j a = blockPart e j b) ∧
    blockPart e i a ≺[orders i] blockPart e i b

def lexOrder : Prop :=
  ∀ (n : ℕ) (a b : Exponent n),
    (a ≺[MonomialOrder.lex] b ↔ lexLess a b) ∧
    lexCompare a b = compare (MonomialOrder.lex.toSyn a) (MonomialOrder.lex.toSyn b)

def gradedLexOrder : Prop :=
  ∀ (n : ℕ) (a b : Exponent n),
    (a ≺[MonomialOrder.degLex] b ↔
      a.degree < b.degree ∨ a.degree = b.degree ∧ lexLess a b) ∧
    gradedLexCompare a b =
      compare (MonomialOrder.degLex.toSyn a) (MonomialOrder.degLex.toSyn b)

def gradedReverseLexOrder : Prop :=
  ∀ n : ℕ, ∃ m : MonomialOrder.{0, 0} (Fin n), ∀ a b : Exponent n,
    (a ≺[m] b ↔ gradedReverseLexLess a b) ∧
    gradedReverseLexCompare a b = compare (m.toSyn a) (m.toSyn b)

def successiveBlockOrder : Prop :=
  ∀ {n k : ℕ} {size : Fin k → ℕ} (e : BlockPartition n k size)
    (orders : ∀ i, MonomialOrder.{0, u} (Fin (size i))),
    ∃ m : MonomialOrder.{0, 0} (Fin n),
      (∀ a b : Exponent n, a ≺[m] b ↔ blockLess e orders a b) ∧
      (∀ cmp : (∀ i, Exponent (size i) → Exponent (size i) → Ordering),
        (∀ i x y, cmp i x y = compare ((orders i).toSyn x) ((orders i).toSyn y)) →
        ∀ a b : Exponent n, blockCompare e cmp a b = compare (m.toSyn a) (m.toSyn b))

/-- The source's least-monomial, translation and well-foundedness properties. -/
def admissibility : Prop :=
  ∀ {n : ℕ} (m : MonomialOrder.{0, u} (Fin n)),
    (∀ a : Exponent n, 0 ≼[m] a) ∧
      (∀ a b c : Exponent n, a + c ≺[m] b + c ↔ a ≺[m] b) ∧
      WellFounded (fun a b : Exponent n => a ≺[m] b)

def dickson : Prop := Dickson.finiteMinima ∧ Dickson.existsMinimalLE

def monomialIdeals : Prop :=
  Dickson.minimalMonomialGenerators.{u} ∧ Dickson.noStrictMonoMonomialIdeals.{u}

end JointGeometry.Specs.MonomialOrders
