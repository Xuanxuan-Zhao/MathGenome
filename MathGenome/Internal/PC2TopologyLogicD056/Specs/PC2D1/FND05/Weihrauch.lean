import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D02_01
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.OracleBlocks

namespace PC2D1.FND05.Weihrauch
open MetricNames FND04.PairData
universe u v

/-- A problem at the level of names. Only names in dom are promised inputs. -/
structure Problem where
  dom : Set Name
  solves : Name → Name → Prop

/-- Lift an instance predicate and a multivalued solution relation along
the input and output representations. -/
def represented {X : Type u} {Y : Type v} (input : Name → X → Prop)
    (output : Name → Y → Prop) (valid : X → Prop) (rel : X → Y → Prop) : Problem :=
  ⟨{p | ∃ x, input p x ∧ valid x},
   fun p q => ∀ x, input p x → valid x → ∃ y, output q y ∧ rel x y⟩

def pack (p q : Name) : Name := fun n => pairT (p n) (q n)

/-- One fixed program for the whole family. No termination condition
is imposed on oracles outside the family. -/
def UniformOn {I : Type} (input output : I → Name) : Prop :=
  ∃ e, ∀ i, Oracle.computes e (OracleBlocks.graph (input i)) (output i)

def replies (P Q : Problem) (K : Name → Name) : Set (Name × Name) :=
  {z | z.1 ∈ P.dom ∧ Q.solves (K z.1) z.2}

def Reduction (P Q : Problem) (K : Name → Name) (H : Name → Name → Name) : Prop :=
  UniformOn (fun p : P.dom => p.val) (fun p => K p.val) ∧
  UniformOn (fun z : replies P Q K => pack z.val.1 z.val.2)
    (fun z => H z.val.1 z.val.2) ∧
  (∀ p ∈ P.dom, K p ∈ Q.dom) ∧
  ∀ p ∈ P.dom, ∀ q, Q.solves (K p) q → P.solves p (H p q)

def Reducible (P Q : Problem) : Prop := ∃ K H, Reduction P Q K H

def Equivalent (P Q : Problem) : Prop := Reducible P Q ∧ Reducible Q P

def closedChoice {X : Type u} [MetricSpace X] (a : ℕ → X) : Problem :=
  represented (NegativeName a) (Valid a) (fun F => IsClosed F ∧ F.Nonempty)
    (fun F x => x ∈ F)

abbrev UnitSeg := Set.Icc (0 : ℝ) 1

/-- Negative information is relative to the unit interval. -/
def intervalChoice (a : ℕ → UnitSeg) : Problem :=
  represented (NegativeName a) (Valid a)
    (fun F => ∃ l r : UnitSeg, l ≤ r ∧ F = Set.Icc l r) (fun F x => x ∈ F)

namespace Expected
def representedType := {X : Type u} → {Y : Type v} → (Name → X → Prop) →
  (Name → Y → Prop) → (X → Prop) → (X → Y → Prop) → Problem
def relationType := Problem → Problem → Prop
def closedType := {X : Type u} → [MetricSpace X] → (ℕ → X) → Problem
def intervalType := (ℕ → UnitSeg) → Problem
def trans : Prop := ∀ {P Q R : Problem}, Reducible P Q → Reducible Q R → Reducible P R
def continuity : Prop := ∀ {P Q : Problem} {K H}, Reduction P Q K H →
  ContinuousOn K P.dom ∧ ContinuousOn (Function.uncurry H) (replies P Q K)
end Expected
end PC2D1.FND05.Weihrauch
