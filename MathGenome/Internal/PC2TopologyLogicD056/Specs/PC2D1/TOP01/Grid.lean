import Mathlib.Topology.MetricSpace.Pseudo.Real
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Algebra.Order.Archimedean.Real.Basic

noncomputable section
namespace PC2D1.TOP01.Grid

abbrev Index (n : ℕ) := Fin n → ℤ × Bool

def piece {n : ℕ} (h : ℝ) (p : Index n) : Set (Fin n → ℝ) :=
  {x | ∀ i, if (p i).2 then (p i).1 * h < x i ∧ x i < ((p i).1 + 1 : ℝ) * h
    else x i = (p i).1 * h}

def intervals {n : ℕ} (p : Index n) : Finset (Fin n) :=
  Finset.univ.filter fun i => (p i).2

def kind {n : ℕ} (p : Index n) : Fin (n + 1) :=
  ⟨(intervals p).card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (intervals p))⟩

def margin (h t : ℝ) : ℝ :=
  let a := (⌊t / h⌋ : ℝ) * h
  if t = a then h / 2 else min (t - a) (a + h - t)

def delta {n : ℕ} (h : ℝ) (x : Fin n → ℝ) : ℝ :=
  let s := insert (h / 2) (Finset.univ.image fun i => margin h (x i))
  s.min' (by exact Finset.insert_nonempty _ _)

def thick {n : ℕ} (h : ℝ) (p : Index n) : Set (Fin n → ℝ) :=
  ⋃ x ∈ piece h p, Metric.ball x (delta h x / 2)

def partitionType : Prop :=
  ∀ {n : ℕ} {h : ℝ}, 0 < h →
    (∀ p : Index n, (piece h p).Nonempty) ∧
    ∀ x : Fin n → ℝ, ∃! p, x ∈ piece h p

def boundsType : Prop :=
  ∀ {n : ℕ} {h : ℝ}, 0 < h → ∀ x : Fin n → ℝ, 0 < delta h x ∧ delta h x ≤ h / 2

def separationType : Prop :=
  ∀ {n : ℕ} {h : ℝ}, 0 < h → ∀ {p q : Index n}, kind p = kind q → p ≠ q →
    ∀ {x y}, x ∈ piece h p → y ∈ piece h q → max (delta h x) (delta h y) ≤ dist x y

def coverType : Prop :=
  ∀ {n : ℕ} {h : ℝ}, 0 < h →
    (∀ p : Index n, IsOpen (thick h p)) ∧
    (⋃ p : Index n, thick h p) = Set.univ ∧
    (∀ p q : Index n, kind p = kind q → p ≠ q → Disjoint (thick h p) (thick h q)) ∧
    ∀ p : Index n, ∀ x ∈ thick h p, ∀ y ∈ thick h p, dist x y ≤ 3 * h / 2

end PC2D1.TOP01.Grid
