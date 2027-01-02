import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Lightface
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C03_01

namespace PC2D1.FND05.TreeNormalForm
open Lightface SequenceTrees Oracle FND04.PairData
noncomputable section

def combined (Z : Set ℕ) (D W : Baire) := Oracle.join (Oracle.join Z (Lightface.graph D)) (Lightface.graph W)
def accepts (e a : ℕ) (Z : Set ℕ) (D W : Baire) :=
  ∀ i, 1 ∈ phi e (combined Z D W) (pairT a i)

def normal {m r} (z : Base) (P : Lightface.Relation m r) (e : ℕ) :=
  ∀ a x, P a x ↔ ∃ W, accepts e (tupleT (List.ofFn a)) (oracle z)
    (interleave (m := 0) Fin.elim0 x) W

/-- Compile both polarities by a single primitive recursive operation on tagged
subprogram indices. The binder tag distinguishes an empty numeric context. -/
def op (k : ℕ → ℕ) (t u v : ℕ) := k (pairT t (pairT u v))
inductive Compiled (k : ℕ → ℕ) (z : Base) {r : ℕ} :
    {m : ℕ} → Lightface.Relation m r → ℕ → ℕ → Prop
  | atom {m} {P : Lightface.Relation m r} (e : ℕ)
      (h : ∀ a x, characteristic {_t : ℕ | P a x} 0 ∈
        phi e (inputOracle z x) (tupleT (List.ofFn a))) :
      Compiled k z P (op k 0 e 1) (op k 0 e 0)
  | neg {m} {P : Lightface.Relation m r} {p n} : Compiled k z P p n →
      Compiled k z (m := m) (r := r) (fun a x => ¬ P a x) n p
  | conj {m} {P Q : Lightface.Relation m r} {p n q l} :
      Compiled k z P p n → Compiled k z Q q l →
      Compiled k z (m := m) (r := r) (fun a x => P a x ∧ Q a x)
        (op k 1 p q) (op k 2 n l)
  | ex {m} {P : Lightface.Relation (m+1) r} {p n} : Compiled k z P p n →
      Compiled k z (m := m) (r := r) (fun a x => ∃ j, P (Fin.cons j a) x)
        (op k 3 p m) (op k 4 n m)

abbrev Row := Bool × ℕ × ℕ × ℕ
def stream (Z : Set ℕ) (D W C : Baire) : Stream Row := fun i => (bit Z i,D i,W i,C i)
def readBit (u : List Row) (q : ℕ) : Bool :=
  let t := q / 2
  let v := t / 2
  if q % 2 = 1 then (u.getD (fstT t) default).2.2.1 == sndT t
  else if t % 2 = 1 then (u.getD (fstT v) default).2.1 == sndT v
  else (u.getD v default).1

def trial (e a : ℕ) (u : List Row) (i : ℕ) :=
  simulate e (fun q => some (readBit u q)) (pairT a i)
    (min u.length (u.getD i default).2.2.2)
def check (e a : ℕ) (u : List Row) (i : ℕ) : Prop :=
  let b := (u.getD i default).2.2.2
  let R := trial e a u i
  (∀ p ∈ R.2, p.1 < u.length) →
    output R = some 1 ∨ (u.length < b ∧ output R = none)
def nodes (e a : ℕ) : Set (List Row) :=
  {u | ∀ s < u.length + 1, ∀ i < s, check e a (u.take s) i}

def data {r : ℕ} (x : Reals r) (y : Baire) :=
  interleave (m := 0) Fin.elim0 (Fin.cons y x : Reals (r+1))

namespace Expected
def compiler : Prop := ∃ k : ℕ → ℕ, Primrec k ∧
  ∀ {m r} (z : Base) (P : Lightface.Relation m r),
    (Arithmetic z P → ∃ p n, Compiled k z P p n) ∧
    ∀ p n, Compiled k z P p n →
      normal z P p ∧ normal (m := m) (r := r) z (fun a x => ¬ P a x) n
def primitive : Prop :=
  PrimrecPred (fun p : ℕ × ℕ × List Row => p.2.2 ∈ nodes p.1 p.2.1) ∧
  ∀ e a, IsTree (nodes e a)
def deadlines : Prop := ∀ e a Z D W C,
  (∀ s, SequenceTrees.initial (stream Z D W C) s ∈ nodes e a) ↔
  ∀ i, phiStage e (combined Z D W) (pairT a i) (C i) = some 1
def projection : Prop := ∀ e a Z D W, accepts e a Z D W ↔
  ∃ C, ∀ s, SequenceTrees.initial (stream Z D W C) s ∈ nodes e a
def analytic : Prop := ∀ {m r} (z : Base) (P : Lightface.Relation m r), Sigma11 z P →
  ∃ e, ∀ a x, P a x ↔ ∃ y W C, ∀ s,
    SequenceTrees.initial (stream (oracle z) (data x y) W C) s ∈ nodes e (tupleT (List.ofFn a))
end Expected

/-- A synchronized input row contains the base bit, the displayed real values
and one natural number packing the three witness columns. -/
abbrev InputRow := Bool × List ℕ × ℕ
def inputs {r} (Z : Set ℕ) (x : Reals r) (w : Baire) : Stream InputRow :=
  fun i => (bit Z i,List.ofFn (rows x i),w i)
def convertRow (r : ℕ) (u : List InputRow) (i : ℕ) : Row :=
  let a := u.getD i default
  let b := u.getD (i / (r+1)) default
  (a.1, (fstT b.2.2 :: b.2.1).getD (i % (r+1)) 0, fstT (sndT a.2.2), sndT (sndT a.2.2))
def synchronized (r e a : ℕ) : Set (List InputRow) :=
  {u | ∀ s < u.length + 1, (List.range s).map (convertRow r (u.take s)) ∈ nodes e a}
def Expected.single : Prop :=
  PrimrecPred (fun p : ℕ × ℕ × ℕ × List InputRow =>
    p.2.2.2 ∈ synchronized p.1 p.2.1 p.2.2.1) ∧
  (∀ r e a, IsTree (synchronized r e a)) ∧
  ∀ {m r} (z : Base) (P : Lightface.Relation m r), Sigma11 z P →
    ∃ e, ∀ a x, P a x ↔ ∃ w, ∀ s,
      SequenceTrees.initial (inputs (oracle z) x w) s ∈ synchronized r e (tupleT (List.ofFn a))
end
end PC2D1.FND05.TreeNormalForm
