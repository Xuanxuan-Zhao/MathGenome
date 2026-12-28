import Mathlib.Algebra.Order.Archimedean.Real.Basic

universe v

namespace JointFoundations.FND07.HolderSup

/-- Real values of admissible fractions in FND07-C05-05. -/
def cut {G : Type v} [AddCommGroup G] [LinearOrder G] (u x : G) : Set ℝ :=
  {r | ∃ (m : ℤ) (n : ℕ), 0 < n ∧ m • u ≤ n • x ∧ r = (m : ℝ) / n}

end JointFoundations.FND07.HolderSup

open JointFoundations.FND07.HolderSup

namespace Specs.JointFoundations.FND07.HolderSup

def comparison : Prop :=
  ∀ {G : Type v} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {u : G} (h : G →+ ℝ), StrictMono h → h u = 1 →
    ∀ (x : G) (m : ℤ) (n : ℕ), 0 < n → (m • u ≤ n • x ↔ (m : ℝ) / n ≤ h x)

def independent : Prop :=
  ∀ {G : Type v} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {u : G} (h : G →+ ℝ), StrictMono h → h u = 1 →
    ∀ (x : G) (m a : ℤ) (n b : ℕ), 0 < n → 0 < b →
      (m : ℝ) / n = (a : ℝ) / b → (m • u ≤ n • x ↔ a • u ≤ b • x)

def supremum : Prop :=
  ∀ {G : Type v} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {u : G} (h : G →+ ℝ), StrictMono h → h u = 1 →
    ∀ x : G, (cut u x).Nonempty ∧ BddAbove (cut u x) ∧
      IsLUB (cut u x) (h x) ∧ h x = sSup (cut u x)

def unique : Prop :=
  ∀ {G : Type v} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {u : G} (h k : G →+ ℝ), StrictMono h → h u = 1 → StrictMono k → k u = 1 → h = k

end Specs.JointFoundations.FND07.HolderSup
