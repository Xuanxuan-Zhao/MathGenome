import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D03_03

namespace PC2D1.FND06.PartialNames
open FND05 Lightface SequenceTrees Oracle JumpHierarchy KBOrder FND04.PairData
noncomputable section

def base (z : Base) (x : Baire) : Base := some (Oracle.join (oracle z) (graph x))

def hyp (z : Base) (x y : Baire) := Delta11 (m := 2) (r := 0) (base z x)
  (fun a _ => y (a 0) = a 1)

def orderRun (z : Base) (e : ℕ) (x p : Baire) :=
  computes (fstT e) (oracle (base z x)) (characteristic (readSet p))

def correct (z : Base) (x p h : Baire) :=
  Hierarchy (base z x) (ofName (readSet p)) (readSet h)

def outputRun (z : Base) (e : ℕ) (x h y : Baire) :=
  computes (sndT e) (fullJoin (base z x) (readSet h)) y

def V (z : Base) (e : ℕ) (x : Baire) :=
  (∃ p, orderRun z e x p) ∧
  (∀ p, orderRun z e x p → ofName (readSet p) ∈ WO) ∧
  ∀ p h, orderRun z e x p → correct z x p h → ∃ y, outputRun z e x h y

def run (z : Base) (e : ℕ) (x y : Baire) :=
  ∃ p h, orderRun z e x p ∧ correct z x p h ∧ outputRun z e x h y

/-- Graph of the partial function. -/
def value (z : Base) (e : ℕ) (x y : Baire) := V z e x ∧ run z e x y

namespace Expected
def enumeration : Prop := ∀ z x,
  (∀ e, V z e x ↔ ∃! y, value z e x y) ∧
  (∀ y, hyp z x y ↔ ∃ e, value z e x y)

def validity : Prop := ∀ {m r} z (j : Fin r),
  Pi11 (m := m+1) (r := r) z (fun a x => V z (a 0) (x j))

def tests : Prop := ∀ {m r} z (j : Fin r) (P : Lightface.Relation (m+1) (r+1)),
  Arithmetic z P →
  Pi11 (m := m+1) (r := r) z (fun a x => ∃ y, value z (a 0) (x j) y ∧ P a (Fin.cons y x)) ∧
  Sigma11 (m := m+1) (r := r) z (fun a x => ∃ y, run z (a 0) (x j) y ∧ P a (Fin.cons y x))

def comparison : Prop := ∀ {m r} z (i j : Fin r) (b : Prop),
  Pi11 (m := m+1) (r := r) z
    (fun a x => ∃ y, value z (a 0) (x i) y ∧ (y = x j ↔ b)) ∧
  Sigma11 (m := m+1) (r := r) z
    (fun a x => ∃ y, run z (a 0) (x i) y ∧ (y = x j ↔ b))

def restricted : Prop := ∀ {m r} z (j : Fin r) (Q : Lightface.Relation m (r+1)),
  Pi11 z Q → Pi11 (m := m) (r := r) z (fun a x => ∃ y, hyp z (x j) y ∧ Q a (Fin.cons y x))

def presented : Prop := ∀ {Y : Type*} [TopologicalSpace Y] {m r} z (D : Presented.Data Y),
  FastCodes.Available z D → ∀ (j : Fin r) (Q : Lightface.Relation m (r+1)),
    Pi11 z Q → Pi11 (m := m) (r := r) z (fun a x => ∃ y : Y,
      hyp z (x j) (Presented.canonical D y) ∧ Q a (Fin.cons (Presented.canonical D y) x))
end Expected
end
end PC2D1.FND06.PartialNames
