import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Oracle
import Mathlib.Computability.Primrec.List

namespace PC2D1.FND05.Lightface
open SequenceTrees PC2D1.FND04.PairData
noncomputable section

abbrev Numbers (m : ℕ) := Fin m → ℕ
abbrev Reals (r : ℕ) := Fin r → Baire
abbrev Relation (m r : ℕ) := Numbers m → Reals r → Prop
abbrev Base := Option (Set ℕ)
def oracle (z : Base) : Set ℕ := z.getD ∅

/-- Position of column j at level i after m initial numbers. -/
def address (m r i j : ℕ) := m + (i * r + j)

def interleave {m r : ℕ} (a : Numbers m) (x : Reals r) : Baire :=
  fun k => if h : k < m then a ⟨k,h⟩ else
    if hr : 0 < r then x ⟨(k-m)%r, Nat.mod_lt _ hr⟩ ((k-m)/r) else 0

def numbers {m : ℕ} (y : Baire) : Numbers m := fun j => y j.val
def columns (m r : ℕ) (y : Baire) : Reals r :=
  fun j i => y (address m r i j.val)

def graph (y : Baire) : Set ℕ := {q | ∃ i, q = pairT i (y i)}
def inputOracle {r : ℕ} (z : Base) (x : Reals r) : Set ℕ :=
  Oracle.join (oracle z) (graph (interleave (m := 0) Fin.elim0 x))

/-- A single program for all displayed inputs, total Boolean on these inputs. -/
def RecursiveTest {m r : ℕ} (z : Base) (P : Relation m r) : Prop :=
  ∃ e, ∀ a x, Oracle.characteristic {_t : ℕ | P a x} 0 ∈
    Oracle.phi e (inputOracle z x) (tupleT (List.ofFn a))

/-- Finite formula formation. Each binder has one uniform subformula. -/
inductive Arith (z : Base) {r : ℕ} : {m : ℕ} → Relation m r → Prop
  | atom {m} {P : Relation m r} : RecursiveTest z P → Arith z P
  | neg {m} {P : Relation m r} : Arith z P → Arith z (m := m) (r := r) (fun a x => ¬ P a x)
  | conj {m} {P Q : Relation m r} : Arith z P → Arith z Q →
      Arith z (m := m) (r := r) (fun a x => P a x ∧ Q a x)
  | ex {m} {P : Relation (m+1) r} : Arith z P →
      Arith z (m := m) (r := r) (fun a x => ∃ n, P (Fin.cons n a) x)

def Arithmetic {m r : ℕ} (z : Base) (P : Relation m r) := Arith z P
def Sigma11 {m r : ℕ} (z : Base) (P : Relation m r) : Prop :=
  ∃ Q : Relation m (r+1), Arithmetic z Q ∧ ∀ a x, P a x ↔ ∃ y : Baire, Q a (Fin.cons y x)
def Pi11 {m r : ℕ} (z : Base) (P : Relation m r) : Prop :=
  Sigma11 (m := m) (r := r) z (fun a x => ¬ P a x)
def Delta11 {m r : ℕ} (z : Base) (P : Relation m r) : Prop :=
  Sigma11 z P ∧ Pi11 z P

def EffectivelyOpen (z : Base) (U : Set Baire) : Prop :=
  ∃ W : Set (Word ℕ), Oracle.enumerable (StringCodes.code '' W) (oracle z) ∧
    ∀ x, x ∈ U ↔ ∃ u ∈ W, x ∈ cylinder u

def WellFoundedTree {α : Type} (T : SequenceTrees.Tree α) : Prop := ¬ ∃ x, x ∈ body T
def RecursiveTree (z : Base) (T : SequenceTrees.Tree ℕ) : Prop :=
  Oracle.turingLE (StringCodes.code '' T.val) (oracle z)

def rows {r : ℕ} (x : Reals r) : Stream (Numbers r) := fun i j => x j i
def flatten {r : ℕ} (s : Word (Numbers r)) : Word ℕ := (s.map List.ofFn).flatten
def blocks (r : ℕ) (s : Word ℕ) : Word (Numbers r) :=
  List.ofFn fun i : Fin (s.length / r) => fun j : Fin r => s.getD (i.val*r+j.val) 0

/-- Numeric input followed by complete synchronized rows. -/
def RecursiveFamily {m r : ℕ} (z : Base) (T : Numbers m → SequenceTrees.Tree (Numbers r)) : Prop :=
  Oracle.turingLE {q | ∃ a s, s ∈ (T a).val ∧
    q = StringCodes.code (List.ofFn a ++ (if r = 0 then [s.length] else flatten s))} (oracle z)

def serialNodes {r : ℕ} (T : SequenceTrees.Tree (Numbers r)) : Set (Word ℕ) :=
  {s | blocks r s ∈ T.val}
def parallelNodes (r : ℕ) (T : SequenceTrees.Tree ℕ) : Set (Word (Numbers r)) :=
  {s | flatten s ∈ T.val}
def sectionNodes (u : Word ℕ) (T : SequenceTrees.Tree ℕ) : Set (Word ℕ) :=
  {s | u ++ s ∈ T.val}

namespace Expected
def NumbersType := ℕ → Type
def RealsType := ℕ → Type
def RelationType := ℕ → ℕ → Type
def BaseType := Type
def oracleType := Base → Set ℕ
def addressType := ℕ → ℕ → ℕ → ℕ → ℕ
def interleaveType := {m r : ℕ} → Numbers m → Reals r → Baire
def numbersType := {m : ℕ} → Baire → Numbers m
def columnsType := (m r : ℕ) → Baire → Reals r
def graphType := Baire → Set ℕ
def inputOracleType := {r : ℕ} → Base → Reals r → Set ℕ
def RecursiveTestType := {m r : ℕ} → Base → Relation m r → Prop
def ArithmeticType := {m r : ℕ} → Base → Relation m r → Prop
def Sigma11Type := {m r : ℕ} → Base → Relation m r → Prop
def Pi11Type := {m r : ℕ} → Base → Relation m r → Prop
def Delta11Type := {m r : ℕ} → Base → Relation m r → Prop
def EffectivelyOpenType := Base → Set Baire → Prop
def WellFoundedTreeType := {α : Type} → SequenceTrees.Tree α → Prop
def RecursiveTreeType := Base → SequenceTrees.Tree ℕ → Prop
def rowsType := {r : ℕ} → Reals r → Stream (Numbers r)
def flattenType := {r : ℕ} → Word (Numbers r) → Word ℕ
def blocksType := (r : ℕ) → Word ℕ → Word (Numbers r)
def RecursiveFamilyType := {m r : ℕ} → Base → (Numbers m → SequenceTrees.Tree (Numbers r)) → Prop
def serialNodesType := {r : ℕ} → SequenceTrees.Tree (Numbers r) → Set (Word ℕ)
def parallelNodesType := (r : ℕ) → SequenceTrees.Tree ℕ → Set (Word (Numbers r))
def sectionNodesType := Word ℕ → SequenceTrees.Tree ℕ → Set (Word ℕ)

def effective : Prop :=
  Primrec (fun p : ℕ × ℕ × ℕ × ℕ => address p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
  Primrec (fun p : ℕ × ℕ × ℕ => ((p.1 - p.2.1) / p.2.2, (p.1 - p.2.1) % p.2.2)) ∧
  Primrec (fun p : ℕ × List ℕ => p.2.take (p.2.length / p.1 * p.1)) ∧
  Primrec₂ ((· ++ ·) : List ℕ → List ℕ → List ℕ)
def unpack : Prop := ∀ {m r} (a : Numbers m) (x : Reals r),
  numbers (interleave a x) = a ∧ columns m r (interleave a x) = x
def repack : Prop := ∀ m r, 0 < r → ∀ y : Baire,
  interleave (numbers (m := m) y) (columns m r y) = y
def completeRows : Prop := ∀ r (s : Word ℕ),
  flatten (blocks r s) = s.take (s.length / r * r)
def recoverRows : Prop := ∀ {r}, 0 < r → ∀ s : Word (Numbers r), blocks r (flatten s) = s
def serialize : Prop := ∀ {r}, 0 < r → ∀ T : SequenceTrees.Tree (Numbers r),
  ∃ h : IsTree (serialNodes T), ∀ x : Reals r,
    interleave (m := 0) Fin.elim0 x ∈ body ⟨serialNodes T,h⟩ ↔ rows x ∈ body T
def synchronize : Prop := ∀ r, 0 < r → ∀ T : SequenceTrees.Tree ℕ,
  ∃ h : IsTree (parallelNodes r T), ∀ x : Reals r,
    rows x ∈ body ⟨parallelNodes r T,h⟩ ↔ interleave (m := 0) Fin.elim0 x ∈ body T
def header : Prop := ∀ {m r} (a : Numbers m) (T : SequenceTrees.Tree ℕ),
  ∃ h : IsTree (sectionNodes (List.ofFn a) T), ∀ x : Reals r,
    interleave a x ∈ body T ↔ interleave (m := 0) Fin.elim0 x ∈ body ⟨_,h⟩

end Expected
end
end PC2D1.FND05.Lightface
