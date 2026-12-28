import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelModel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
namespace JointTopology.Radial
open CancelData HandleData Set
open scoped ContDiff Real

abbrev Space (k : ℕ) := HandleData.V k × ℝ
variable {k q : ℕ} [NeZero k] [NeZero q]

def sq (v : Space k) := ‖v.1‖ ^ 2 + v.2 ^ 2
def ray (v : Space k) (t : ℝ) : Space k := (t • v.1, 1 + t * v.2)
def level (r : DRound.Rounding) (e : Width) (z : HandleData.V q) (x : Space k) :=
  H r e (x.1, x.2, z)
def longitude (z : HandleData.V q) (x : Space k) := -x.2 - P (x.1, x.2, z)
def meridian (θ : HandleData.V k) (a : ℝ) : Space k :=
  (Real.sin a • θ, Real.cos a)

def Basic : Prop :=
  ∀ (k q : ℕ) [NeZero k] [NeZero q] (r : DRound.Rounding) (e : Width),
    e.val < 1/4 → ∀ z : HandleData.V q, ‖z‖ < 1/3 →
      IsCompact (B (k := k) r e z) ∧ ((0,1) : Space k) ∈ interior (B r e z) ∧
      ∀ x ∈ B (k := k) r e z, Y (x.1,x.2,z) < 3 ∧
        (level r e z x = 0 →
          0 < deriv (fun t => level r e z (ray (x.1,x.2-1) t)) 1)

def Graph (r : DRound.Rounding) (e : Width) (z : HandleData.V q)
    (R : Space k → ℝ) : Prop :=
  frontier (B (k := k) r e z) =
    {x | Y (x.1,x.2,z) ≤ 3 ∧ level r e z x = 0} ∧
  ∀ v, sq v = 1 → 0 < R v ∧ ∀ t : ℝ, 0 ≤ t →
    (ray v t ∈ B r e z ↔ t ≤ R v) ∧
    (ray v t ∈ frontier (B r e z) ↔ t = R v)

def Extension (r : DRound.Rounding) (e : Width)
    (R : HandleData.V q → Space k → ℝ) : Prop :=
  ∃ F G : HandleData.V q → Space k → Space k,
    ∀ z, ‖z‖ < 1/3 →
      MapsTo (F z) {v | sq v ≤ 1} (B r e z) ∧
      MapsTo (G z) (B r e z) {v | sq v ≤ 1} ∧
      (∀ v, sq v ≤ 1 → G z (F z v) = v ∧ ContDiffAt ℝ ∞ (Function.uncurry F) (z,v)) ∧
      (∀ x ∈ B r e z, F z (G z x) = x ∧ ContDiffAt ℝ ∞ (Function.uncurry G) (z,x)) ∧
      F z 0 = (0,1) ∧ ∀ v, sq v = 1 → F z v = ray v (R z v)

def Polar (r : DRound.Rounding) (e : Width) (z : HandleData.V q)
    (R : Space k → ℝ) (σ A : ℝ) : Prop :=
  0 < A ∧ A < Real.pi ∧
  {x ∈ frontier (B (k := k) r e z) | σ ≤ longitude z x} =
    {x | x.2 = 0 ∧ ‖x.1‖ ^ 2 ≤ 3 - Real.sqrt (1 + σ - ‖z‖ ^ 2)} ∧
  (∀ x ∈ frontier (B (k := k) r e z), longitude z x ≤ -e.val →
    P (x.1,x.2,z) = 0) ∧
  ∀ θ : HandleData.V k, ‖θ‖ = 1 →
    let L := fun a => longitude z (ray (meridian θ a) (R (meridian θ a)))
    L A = σ ∧ (∀ a ∈ Icc 0 Real.pi, L a ≤ σ ↔ a ≤ A) ∧
      ∀ a ∈ Ioc 0 A, 0 < deriv L a

def Parametrization : Prop :=
  ∀ (k q : ℕ) [NeZero k] [NeZero q] (r : DRound.Rounding) (e : Width),
    e.val < 1/4 → ∃ R : HandleData.V q → Space k → ℝ,
      (∀ z, ‖z‖ < 1/3 → Graph r e z (R z) ∧
        ∀ v, sq v = 1 → ContDiffAt ℝ ∞ (Function.uncurry R) (z,v)) ∧
      Extension r e R ∧ ∀ σ : ℝ, e.val < σ → σ < 1/4 →
        ∃ A : HandleData.V q → ℝ, ∀ z, ‖z‖ < 1/3 →
          ContDiffAt ℝ ∞ A z ∧ Polar r e z (R z) σ (A z)
end JointTopology.Radial
