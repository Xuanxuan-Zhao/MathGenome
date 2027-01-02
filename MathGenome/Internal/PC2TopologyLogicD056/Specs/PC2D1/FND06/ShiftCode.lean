import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C04_01
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.End

namespace PC2D1.FND06.ShiftCode
open PC2D1.FND05.SequenceTrees
universe u

abbrev F₂ := FreeGroup Bool
def a : F₂ := FreeGroup.of false
def b : F₂ := FreeGroup.of true
def exponent : F₂ →* Multiplicative ℤ :=
  FreeGroup.lift (fun i => if i then 1 else Multiplicative.ofAdd 1)
def level (g : F₂) : ℤ := (exponent g).toAdd
def H : Subgroup F₂ := exponent.ker

def shift {G A : Type} [Group G] (g : G) (u : G → A) : G → A :=
  fun h => u (g⁻¹ * h)

def FreePoint {G A : Type} [Group G] (u : G → A) : Prop :=
  ∀ g, shift g u = u → g = 1

namespace Expected
def basis : Prop :=
  ∃ e : FreeGroup ℤ ≃* H, ∀ j : ℤ, (e (FreeGroup.of j) : F₂) = a ^ j * b * a ^ (-j)

def coding : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] (E : X → X → Prop),
    Equivalence E → MeasurableSet {p : X × X | E p.1 p.2} →
    (∀ x, Set.Countable {y | E x y}) →
    ∃ (ρ : H →* Equiv.Perm X) (name : X → Cantor) (u : X → H → Cantor),
      (∀ h, Measurable (ρ h)) ∧
      (∀ x y, E x y ↔ ∃ h, ρ h x = y) ∧
      Measurable name ∧ Function.Injective name ∧
      (∀ x h, u x h = name (ρ h⁻¹ x)) ∧
      Measurable u ∧ Function.Injective u ∧
      (∀ h x, u (ρ h x) = shift h (u x)) ∧
      ∀ x y, E x y ↔ ∃ h, shift h (u x) = u y

def transfer : Prop :=
  ∃ c : (H → Cantor) → F₂ → Bool,
    Measurable c ∧ Function.Injective c ∧
    (∀ u (h : H), c u h = true) ∧
    (∀ u (h : H) (n : ℕ), c u (h.val * a ^ (n+1)) = u h n) ∧
    (∀ u g, level g < 0 → c u g = false) ∧
    (∀ h : H, ∀ u, c (shift h u) = shift h.val (c u)) ∧
    (∀ u v g, shift g (c u) = c v ↔ ∃ h : H, h.val = g ∧ shift h u = v) ∧
    (∀ u v, (∃ g, shift g (c u) = c v) ↔ ∃ h, shift h u = v) ∧
    ∀ u, FreePoint (c u) ↔ FreePoint u
end Expected
end PC2D1.FND06.ShiftCode
