import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Oracle
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RationalCodes

namespace PC2D1.FND05.MetricNames
open RationalCodes FND04.PairData
noncomputable section
universe u v

abbrev Name := SequenceTrees.Stream ℕ

def error (n : ℕ) : ℝ := (2 ^ n : ℝ)⁻¹

/-- The dense sequence itself witnesses nonemptiness. The program returns
a rational code, with all three inputs supplied uniformly. -/
def Presentation {X : Type u} [MetricSpace X] (a : ℕ → X) : Prop :=
  DenseRange a ∧ ∃ d : ℕ × ℕ × ℕ → ℕ, Computable d ∧
    ∀ i j n, |(rat (d (i,j,n)) : ℝ) - dist (a i) (a j)| ≤ error n

def Valid {X : Type u} [MetricSpace X] (a : ℕ → X) (p : Name) (x : X) : Prop :=
  ∀ n, dist (a (p n)) x < error n

def Weak {X : Type u} [MetricSpace X] (a : ℕ → X) (p : Name) (x : X) : Prop :=
  ∀ n, dist (a (p n)) x ≤ error n

def ComputablePoint {X : Type u} [MetricSpace X] (a : ℕ → X) (x : X) : Prop :=
  ∃ p, Valid a p x ∧ Computable p

def PointRelative {X : Type u} [MetricSpace X] (a : ℕ → X) (A : Set ℕ) (x : X) : Prop :=
  ∃ p, Valid a p x ∧ Oracle.functionReducible p A

def graph (p : Name) : Set ℕ := Set.range fun n => pairT n (p n)

/-- Use A = ∅ for no extra information. Only valid inputs constrain e.
Every output stream must name the value of the same fixed function f. -/
def Realizes {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (a : ℕ → X) (b : ℕ → Y) (A : Set ℕ) (e : ℕ) (f : X → Y) : Prop :=
  ∀ x p, Valid a p x → ∃ q, Oracle.computes e (Oracle.join A (graph p)) q ∧ Valid b q (f x)

def ComputableMap {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (a : ℕ → X) (b : ℕ → Y) (A : Set ℕ) (f : X → Y) : Prop :=
  ∃ e, Realizes a b A e f

/-- Redundant total coding, keeping every positive rational unchanged. -/
def radius (k : ℕ) : ℚ := if rat k ≤ 0 then 1 else rat k

def basic {X : Type u} [MetricSpace X] (a : ℕ → X) (k : ℕ) : Set X :=
  Metric.ball (a k.unpair.1) (radius k.unpair.2 : ℝ)

/-- Zero pauses, k+1 emits basic ball k. -/
def OpenName {X : Type u} [MetricSpace X] (a : ℕ → X) (p : Name) (U : Set X) : Prop :=
  ∀ x, x ∈ U ↔ ∃ t k, p t = k + 1 ∧ x ∈ basic a k

def NegativeName {X : Type u} [MetricSpace X] (a : ℕ → X) (p : Name) (F : Set X) : Prop :=
  OpenName a p Fᶜ

def FunctionName {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (a : ℕ → X) (b : ℕ → Y) (p : Name) (f : X → Y) : Prop :=
  ∀ k, OpenName a (fun t => p (pairT k t)) (f ⁻¹' basic b k)

namespace Types
def NameType := Type
def errorType := ℕ → ℝ
def PresentationType := {X : Type u} → [MetricSpace X] → (ℕ → X) → Prop
def ValidType := {X : Type u} → [MetricSpace X] → (ℕ → X) → Name → X → Prop
def WeakType := {X : Type u} → [MetricSpace X] → (ℕ → X) → Name → X → Prop
def ComputablePointType := {X : Type u} → [MetricSpace X] → (ℕ → X) → X → Prop
def PointRelativeType := {X : Type u} → [MetricSpace X] → (ℕ → X) → Set ℕ → X → Prop
def graphType := Name → Set ℕ
def RealizesType := {X : Type u} → {Y : Type v} → [MetricSpace X] → [MetricSpace Y] → (ℕ → X) → (ℕ → Y) → Set ℕ → ℕ → (X → Y) → Prop
def ComputableMapType := {X : Type u} → {Y : Type v} → [MetricSpace X] → [MetricSpace Y] → (ℕ → X) → (ℕ → Y) → Set ℕ → (X → Y) → Prop
def radiusType := ℕ → ℚ
def basicType := {X : Type u} → [MetricSpace X] → (ℕ → X) → ℕ → Set X
def OpenNameType := {X : Type u} → [MetricSpace X] → (ℕ → X) → Name → Set X → Prop
def NegativeNameType := {X : Type u} → [MetricSpace X] → (ℕ → X) → Name → Set X → Prop
def FunctionNameType := {X : Type u} → {Y : Type v} → [MetricSpace X] → [MetricSpace Y] → (ℕ → X) → (ℕ → Y) → Name → (X → Y) → Prop
end Types

def shiftSpec : Prop :=
  ∀ {X : Type u} [MetricSpace X] (a : ℕ → X) (p : Name) (x : X),
    (Valid a p x → Weak a p x) ∧ (Weak a p x → Valid a (fun n => p (n+1)) x)

def pauseSpec : Prop :=
  ∀ {X : Type u} [MetricSpace X] (a : ℕ → X), OpenName a (fun _ => 0) ∅

def radiusSpec : Prop :=
  (∀ k, 0 < radius k) ∧ (∀ q : ℚ, 0 < q → radius (code q) = q) ∧
    Primrec (fun k => code (radius k))

def realSpec : Prop := Presentation center

end
end PC2D1.FND05.MetricNames
