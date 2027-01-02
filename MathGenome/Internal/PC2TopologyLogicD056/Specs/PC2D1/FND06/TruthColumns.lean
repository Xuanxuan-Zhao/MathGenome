import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C05_01

namespace PC2D1.FND06.TruthColumns
open FND05 FND05.Lightface FND05.SequenceTrees FND05.Oracle FND04.PairData
noncomputable section
open Classical

abbrev Table (m : ℕ) := Numbers m → Reals 1 → Baire

/-- Zero means false. A positive entry stores one plus the witness,
with witness zero at non-binders. -/
def leastEntry (p : ℕ → Prop) : ℕ :=
  if h : ∃ j, p j then Nat.find h + 1 else 0

def node (b : ℕ) (w : Baire) : Baire
  | 0 => b
  | i+1 => w i

def indicator (p : Prop) : ℕ := if p then 1 else 0

/-- Child tables follow the root. Conjunction pairs the two entries
pointwise. A binder interleaves all instances by triangular pairing. -/
inductive Columns (z : Base) : {m : ℕ} → Lightface.Relation m 1 → Table m → Prop
  | atom {m} {P : Lightface.Relation m 1} : RecursiveTest z P →
      Columns z P (fun a x => node (indicator (P a x)) (fun _ => 0))
  | neg {m} {P : Lightface.Relation m 1} {F} : Columns z P F →
      Columns z (m := m) (fun a x => ¬ P a x)
        (fun a x => node (indicator (¬ P a x)) (F a x))
  | conj {m} {P Q : Lightface.Relation m 1} {F G} : Columns z P F → Columns z Q G →
      Columns z (m := m) (fun a x => P a x ∧ Q a x)
        (fun a x => node (indicator (P a x ∧ Q a x)) (fun i => pairT (F a x i) (G a x i)))
  | ex {m} {P : Lightface.Relation (m+1) 1} {F} : Columns z P F →
      Columns z (m := m) (fun a x => ∃ j, P (Fin.cons j a) x)
        (fun a x => node (leastEntry (fun j => P (Fin.cons j a) x))
          (fun i => F (Fin.cons (fstT i) a) x (sndT i)))

def graphTest {m} (F : Table m) : Lightface.Relation (m+2) 1 :=
  fun a x => F (Fin.tail (Fin.tail a)) x (a 0) = Fin.tail a 0

/-- Uniform Π⁰₁ test with a finite verifiable rejection certificate. -/
def ClosedTest {m} (z : Base) (R : Lightface.Relation m 2) : Prop :=
  ∃ e, ∀ a x,
    (∀ i, ∃ b : Bool, b.toNat ∈ phi e (inputOracle z x) (pairT (C05_01.num a) i)) ∧
    (R a x ↔ ∀ i, 1 ∈ phi e (inputOracle z x) (pairT (C05_01.num a) i)) ∧
    (¬ R a x ↔ ∃ i s l, verify e (pairT (C05_01.num a) i) s l 0 = true ∧
      agrees (full (inputOracle z x)) l)

def Expected.closing : Prop :=
  ∀ {m} (z : Base) (P : Lightface.Relation m 1), Arithmetic z P →
    ∃ (F : Table m) (R : Lightface.Relation m 2),
      Columns z P F ∧ Arithmetic z (graphTest F) ∧ ClosedTest z R ∧
      (∀ a x (w : Baire), R a (Fin.cons w x) ↔ P a x ∧ w = F a x) ∧
      (∀ a x, P a x ↔ ∃! w : Baire, R a (Fin.cons w x))
end
end PC2D1.FND06.TruthColumns
