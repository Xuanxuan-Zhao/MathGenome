import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Topology.Instances.EReal.Lemmas

open Filter Topology InnerProductSpace
open scoped RealInnerProductSpace lp
namespace FourVolumes.EQ01.Minty

/-- Weak convergence tested against every continuous linear functional. -/
def WeakLimit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℕ → E) (a : E) : Prop :=
  ∀ f : StrongDual ℝ E, Tendsto (fun n => f (x n)) atTop (𝓝 (f a))

def Upper (p : ℕ → ℝ) (c : ℝ) : Prop :=
  limsup (fun n => (p n : EReal)) atTop ≤ (c : EReal)

def Flux : Prop :=
  ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) →
    ∀ (A : X → StrongDual ℝ X) (x : ℕ → X) (u : X) (g : StrongDual ℝ X),
    (∀ v w, 0 ≤ (A v - A w) (v - w)) →
    (∀ v w z, Continuous (fun t : ℝ => A (v + t • w) z)) →
    WeakLimit x u → WeakLimit (fun n => A (x n)) g →
    Upper (fun n => A (x n) (x n)) (g u) → g = A u

/-- The scalar data p and c represent the approximate and limiting pairings. -/
def Energy : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (y : ℕ → H) (h : H) (p b : ℕ → ℝ) (c d : ℝ),
    (∀ n, p n ≤ b n - ‖y n‖ ^ 2 / 2) →
    Tendsto b atTop (𝓝 d) → WeakLimit y h → c = d - ‖h‖ ^ 2 / 2 →
    (‖h‖ : EReal) ≤ liminf (fun n => (‖y n‖ : EReal)) atTop ∧ Upper p c

def IdentityExample {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (e : ℕ → H) : Prop :=
  WeakLimit e 0 ∧ WeakLimit (fun n => toDual ℝ H (e n)) (0 : StrongDual ℝ H) ∧
  (∀ n, toDual ℝ H (e n) (e n) = 1) ∧
  ¬ Tendsto (fun n => toDual ℝ H (e n) (e n)) atTop (𝓝 0)

def Ortho : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : ℕ → H), Orthonormal ℝ e → IdentityExample e

def Witness : Prop :=
  ∃ e : ℕ → ℓ²(ℕ, ℝ), Orthonormal ℝ e ∧ IdentityExample e

end FourVolumes.EQ01.Minty
