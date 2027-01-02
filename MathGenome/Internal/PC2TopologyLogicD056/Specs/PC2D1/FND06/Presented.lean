import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.MetricNames
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Lightface
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Spaces

namespace PC2D1.FND06.Presented
open FND05 FND05.SequenceTrees
noncomputable section
universe u v

/-- The centers witness nonemptiness and separability. Keep the topology
fixed while allowing different complete metrics on the same space. -/
structure Data (X : Type u) [t : TopologicalSpace X] where
  metric : MetricSpace X
  compatible : metric.toUniformSpace.toTopologicalSpace = t
  complete : @CompleteSpace X metric.toUniformSpace
  centers : ℕ → X
  dense : @DenseRange X metric.toUniformSpace.toTopologicalSpace ℕ centers

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]

/-- The base is absent in the unrelativized case. Each test uses one
program uniformly in the two indices and the rational code. -/
def Recursive (z : Lightface.Base) (D : Data X) : Prop :=
  letI := D.metric
  Lightface.RecursiveTest (m := 3) (r := 0) z (fun a _ =>
    dist (D.centers (a 0)) (D.centers (a 1)) < (RationalCodes.rat (a 2) : ℝ)) ∧
  Lightface.RecursiveTest (m := 3) (r := 0) z (fun a _ =>
    dist (D.centers (a 0)) (D.centers (a 1)) ≤ (RationalCodes.rat (a 2) : ℝ))

def Strict (D : Data X) (p : Baire) (x : X) : Prop :=
  @MetricNames.Valid X D.metric D.centers p x

def Eligible (D : Data X) (x : X) (n i : ℕ) : Prop :=
  letI := D.metric
  dist (D.centers i) x < MetricNames.error n

theorem eligible_exists (D : Data X) (x : X) (n : ℕ) : ∃ i, Eligible D x n i := by
  let _ := D.metric
  have h : 0 < MetricNames.error n := by unfold MetricNames.error; positivity
  obtain ⟨i, hi⟩ := D.dense.exists_dist_lt x h
  exact ⟨i, (dist_comm _ _).trans_lt hi⟩

open Classical in
def canonical (D : Data X) (x : X) : Baire :=
  fun n => Nat.find (eligible_exists D x n)

def diagram (D : Data X) (x : X) : Baire :=
  Oracle.characteristic {k | x ∈ @MetricNames.basic X D.metric D.centers k}

/-- A formula on Baire space is constrained only on valid input codes.
This also works for the diagram, or the identity coding of reals. -/
def SigmaOn (z : Lightface.Base) (c : X → Baire) (A : Set X) : Prop :=
  ∃ P : Lightface.Relation 0 1, Lightface.Sigma11 z P ∧
    ∀ x, x ∈ A ↔ P Fin.elim0 (fun _ => c x)

def PiOn (z : Lightface.Base) (c : X → Baire) (A : Set X) : Prop :=
  SigmaOn z c Aᶜ

def DeltaOn (z : Lightface.Base) (c : X → Baire) (A : Set X) : Prop :=
  SigmaOn z c A ∧ PiOn z c A

def Sigma11 (z : Lightface.Base) (D : Data X) := SigmaOn z (canonical D)
def Pi11 (z : Lightface.Base) (D : Data X) := PiOn z (canonical D)
def Delta11 (z : Lightface.Base) (D : Data X) := DeltaOn z (canonical D)

/-- Interleave the base set with the graph of the canonical name. -/
def joined (z : Lightface.Base) (D : Data X) (x : X) : Lightface.Base :=
  some (Oracle.join (Lightface.oracle z) (Lightface.graph (canonical D x)))

def HYP (z : Lightface.Base) (D : Data X) (x : X) : Set Baire :=
  {y | Lightface.Delta11 (m := 2) (r := 0) (joined z D x)
    (fun a _ => y (a 0) = a 1)}

def PointHYP (z : Lightface.Base) (D : Data X) (x : X) (E : Data Y) (y : Y) : Prop :=
  canonical E y ∈ HYP z D x

namespace Expected
abbrev dataValue := @Data.{u}
def least : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (D : Data X) (x : X),
    Strict D (canonical D x) x ∧ ∀ n i, Eligible D x n i → canonical D x n ≤ i
def DataType := (X : Type u) → [TopologicalSpace X] → Type u
def RecursiveType := {X : Type u} → [TopologicalSpace X] → Lightface.Base → Data X → Prop
def StrictType := {X : Type u} → [TopologicalSpace X] → Data X → Baire → X → Prop
def EligibleType := {X : Type u} → [TopologicalSpace X] → Data X → X → ℕ → ℕ → Prop
def canonicalType := {X : Type u} → [TopologicalSpace X] → Data X → X → Baire
def diagramType := {X : Type u} → [TopologicalSpace X] → Data X → X → Baire
def SigmaOnType := {X : Type u} → Lightface.Base → (X → Baire) → Set X → Prop
def Sigma11Type := {X : Type u} → [TopologicalSpace X] → Lightface.Base → Data X → Set X → Prop
def PiOnType := {X : Type u} → Lightface.Base → (X → Baire) → Set X → Prop
def Pi11Type := {X : Type u} → [TopologicalSpace X] → Lightface.Base → Data X → Set X → Prop
def DeltaOnType := {X : Type u} → Lightface.Base → (X → Baire) → Set X → Prop
def Delta11Type := {X : Type u} → [TopologicalSpace X] → Lightface.Base → Data X → Set X → Prop
def joinedType := {X : Type u} → [TopologicalSpace X] → Lightface.Base → Data X → X → Lightface.Base
def HYPType := {X : Type u} → [TopologicalSpace X] → Lightface.Base → Data X → X → Set Baire
def PointHYPType := {X : Type u} → [TopologicalSpace X] → {Y : Type v} → [TopologicalSpace Y] → Lightface.Base → Data X → X → Data Y → Y → Prop
end Expected
end
end PC2D1.FND06.Presented
