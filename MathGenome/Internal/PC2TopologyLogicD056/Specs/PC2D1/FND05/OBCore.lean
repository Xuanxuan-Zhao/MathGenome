import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.OracleBlocks

namespace PC2D1.FND05.OracleBlocks
open Oracle FND04.PairData
open Register (Registers start)
noncomputable section

def shift (d : ℕ) : Instr → Instr
  | .ordinary op => .ordinary (Register.Macros.shift d op)
  | .query r i j => .query r (d+i) (d+j)

def seq (p q : Program) := p ++ q.map (shift p.length)

def Placed (P : Program) (d : ℕ) (p : Program) :=
  ∀ i a, p[i]? = some a → P[d+i]? = some (shift d a)

def One (P : Program) (X : Set ℕ) (i : ℕ) (s : Registers) (j : ℕ) (t : Registers) :=
  ∀ l, ∃ l', step P (full X) ⟨start i s,l⟩ = ⟨start j t,l'⟩

inductive Walk (P : Program) (X : Set ℕ) : ℕ → Registers → ℕ → Registers → Prop where
  | refl (i s) : Walk P X i s i s
  | next {i s j t k u} : One P X i s j t → Walk P X j t k u → Walk P X i s k u

def Never (P : Program) (X : Set ℕ) (i : ℕ) (s : Registers) :=
  ∀ l n, (run P (full X) ⟨start i s,l⟩ n).cfg.tag ≠ .halted

def Realizes (p : Program) (r : ℕ) (f : Family) :=
  ∀ P d, Placed P d p → ∀ X (s : Registers), (∀ j > r, s j = 0) →
    (∀ y ∈ f X (s r), Walk P X d s (d+p.length) (s.update r y)) ∧
    (¬ (f X (s r)).Dom → Never P X d s)

def Block (f : Family) := ∀ r, ∃ p, Realizes p r f

def loopF (f : Family) : Family := fun X => PFun.fix fun x =>
  (f X x).map fun z => if fstT z = 0 then Sum.inl (sndT z) else Sum.inr (sndT z)

inductive Generated : Family → Prop where
  | pr (f : ℕ → ℕ) : Primrec f → Generated (fun _ x => Part.some (f x))
  | ask : Generated (fun X x => Part.some (characteristic X x))
  | bind {f g} : Generated f → Generated g → Generated (fun X x => (f X x).bind (g X))
  | pair {f g} : Generated f → Generated g →
      Generated (fun X x => (f X x).bind fun y => (g X x).map (pairT y))
  | loop {f} : Generated f → Generated (loopF f)

namespace CoreSpec
def familyPred := Family → Prop
def generatedValue : Family → Prop := Generated
def transform := Family → Family
def placement : Prop := ∀ (l p r : Program), Placed (l ++ p.map (shift l.length) ++ r) l.length p
def sequencing : Prop := ∀ {P p q d}, Placed P d (seq p q) →
  Placed P d p ∧ Placed P (d+p.length) q
def join : Prop := ∀ {P X i j k s t u}, Walk P X i s j t → Walk P X j t k u → Walk P X i s k u
def single : Prop := ∀ {P X i j s t}, One P X i s j t → Walk P X i s j t
def query : Prop := ∀ {P : Program} {i r a b}, P[i]? = some (.query r a b) →
  ∀ X (s : Registers), One P X i s (if bit X (s r) then a else b) s
def ordinary : Prop := ∀ {P : Program} {i op}, P[i]? = some (.ordinary op) →
  ∀ {s j t}, Register.step [op] (start 0 s) = start j t →
    ∀ X, One P X i s j t
def liftExec : Prop := ∀ {p s t}, Register.Macros.Executes p s t →
  ∀ {P d}, Placed P d (embed p) → ∀ X, Walk P X d s (d+p.length) t
def prMacro : Prop := ∀ {n} (f : (Fin n → ℕ) → ℕ), Primrec f →
  ∀ (x : Fin n → ℕ) (o : ℕ), (∀ i, x i < o) → ∃ p, ∀ s : Registers,
    (∀ j > o, s j = 0) → Register.Macros.Executes p s (s.update o (f fun i => s (x i)))
def uniform : Prop := ∀ {f}, Block f → Uniform f
end CoreSpec
end
end PC2D1.FND05.OracleBlocks
