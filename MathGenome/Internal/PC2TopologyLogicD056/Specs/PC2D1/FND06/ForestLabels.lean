import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.FiniteColors
import Mathlib.Data.List.Chain

namespace PC2D1.FND06.ForestLabels

abbrev Letters (d : ℕ) := List (Fin d)
variable {d : ℕ}
def Reduced (w : Letters d) := w.IsChain (· ≠ ·)
abbrev Word (d : ℕ) := {w : Letters d // Reduced w}
abbrev Shift (d : ℕ) := Word d → ℕ

/-- Left multiplication in reduced word coordinates. -/
def toggle (i : Fin d) : Word d → Word d
  | ⟨[], _⟩ => ⟨[i], by simp [Reduced]⟩
  | ⟨j :: w, h⟩ =>
    if e : i = j then ⟨w, List.IsChain.tail h⟩
    else ⟨i :: j :: w, List.isChain_cons_cons.mpr ⟨e,h⟩⟩

def step (i : Fin d) (x : Shift d) : Shift d := fun w => x (toggle i w)

/-- Traverse generators in list order. -/
def walk (x : Shift d) (w : Letters d) := w.foldl (fun y i => step i y) x
def Closed (x : Shift d) (w : Letters d) :=
  w ≠ [] ∧ Reduced w ∧ walk x w = x
def free (d : ℕ) : Set (Shift d) := {x | ¬ ∃ w, Closed x w}
def graph (d : ℕ) : Set (free d × free d) :=
  {p | ∃ i, step i p.1.val = p.2.val}
def Proper (c : free d → Fin d) := Measurable c ∧
  ∀ x y, (x,y) ∈ graph d → c x ≠ c y
def Label (c : Shift d → Fin d) := Measurable c ∧
  ∀ x i, x ≠ step i x → c x = i → c (step i x) ≠ i

def Shortest (x : Shift d) (w : Letters d) :=
  Closed x w ∧ ∀ u v, Closed (walk x u) v → w.length ≤ v.length
def EdgeAt (x : Shift d) (w : Letters d) (y : Shift d) (i : Fin d) :=
  ∃ a b, w = a ++ i :: b ∧ walk x a = y
def OnCycle (x : Shift d) (w : Letters d) (y : Shift d) :=
  ∃ i, EdgeAt x w y i
def Marked (S : Letters d → Set (Shift d)) (y : Shift d) :=
  ∃ x w, x ∈ S w ∧ OnCycle x w y
def Near (S : Letters d → Set (Shift d)) (y : Shift d) (n : ℕ) :=
  ∃ a : Letters d, a.length ≤ n ∧ Marked S (walk y a)

def Selection (S : Letters d → Set (Shift d)) :=
  (∀ w, MeasurableSet (S w)) ∧
  (∀ w x, x ∈ S w → Shortest x w ∧
    ∀ a b i j u v, w = a ++ i :: u → w = b ++ j :: v →
      walk x a = walk x b → a = b) ∧
  (∀ w x v y z, x ∈ S w → y ∈ S v → OnCycle x w z → OnCycle y v z →
    x = y ∧ w = v) ∧
  (∀ x, x ∉ free d → ∃ a, Marked S (walk x a))

def Orients (S : Letters d → Set (Shift d)) (c : Shift d → Fin d) :=
  (∀ w x y i, x ∈ S w → EdgeAt x w y i → c y = i) ∧
  (∀ y, y ∉ free d → ¬ Marked S y →
    ∀ n, Near S y (n+1) → Near S (step (c y) y) n)

namespace Expected
/-- Acyclicity in generator coordinates excludes every nonempty closed
walk without an immediate repeated edge. -/
def forest : Prop := ∀ d : ℕ, 1 ≤ d →
  MeasurableSet (free d) ∧ MeasurableSet (graph d) ∧
  (∀ x, (x,x) ∉ graph d) ∧ (∀ x y, (x,y) ∈ graph d → (y,x) ∈ graph d) ∧
  (∀ (x : free d) i, step i x.val ∈ free d) ∧
  (∀ x, (Spaces.sectionAt (graph d) x).Finite ∧
    (Spaces.sectionAt (graph d) x).ncard = d) ∧
  (∀ (x : free d) (w : Letters d), w ≠ [] → Reduced w → walk x.val w ≠ x.val) ∧
  ∃ c : free d → Fin (d+1), Measurable c ∧ ∀ x y, (x,y) ∈ graph d → c x ≠ c y

def cycles : Prop := ∀ d : ℕ, 1 ≤ d →
  ∃ S : Letters d → Set (Shift d), Selection S ∧
    ∃ c : Shift d → Fin d, Measurable c ∧ Orients S c ∧
      ∀ x, x ∉ free d → ∀ i, x ≠ step i x → c x = i → c (step i x) ≠ i

def extension : Prop := ∀ d : ℕ, 1 ≤ d → ∀ c : free d → Fin d, Proper c →
  ∃ f : Shift d → Fin d, Label f ∧ (∀ x : free d, f x.val = c x) ∧
    ∃ S, Selection S ∧ Orients S f
end Expected
end PC2D1.FND06.ForestLabels
