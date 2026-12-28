import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DDoubles
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
namespace JointTopology.Kink
open DoubleData
open scoped ContDiff
abbrev X (m : ℕ) := Fin m → ℝ
variable {m : ℕ} [NeZero m]

structure Cutoff (θ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ θ
  anti : AntitoneOn θ (Set.Ici 0)
  inner : ∀ s ∈ Set.Icc (0 : ℝ) 1, θ s = 1
  outer : ∀ s : ℝ, 4 ≤ s → θ s = 0

def radiusSq (x : X m) := ∑ i, x i ^ 2
def denom (x : X m) := ∏ i, (1 + x i ^ 2)
def a (θ : ℝ → ℝ) (R : ℝ) (x : X m) := θ (radiusSq x / R^2) / denom x
def axis (m : ℕ) [NeZero m] (t : ℝ) : X m := fun i => if i = 0 then t else 0

/-- w = 1 gives Whitney's formula. A minus sign in a tail slot
implements reflection of the corresponding normal coordinate. -/
def F (θ : ℝ → ℝ) (R : ℝ) (w x : X m) : X m × X m :=
  ((fun i => if i = 0 then x 0 - 2*x 0*a θ R x else x i),
   (fun i => if i = 0 then a θ R x else w i * (x 0*x i*a θ R x)))

def reflect (j : Fin m) : X m := fun i => if i = j then -1 else 1

def frame (f : X m → X m × X m) (x : X m) : Block m :=
  Matrix.of fun i j => let v := fderiv ℝ f x (Pi.single j 1)
                       Sum.elim v.1 v.2 i

def model (θ : ℝ → ℝ) (R : ℝ) (w : X m) : Prop :=
  let f := F θ R w
  let A := frame f (axis m 1)
  let B := frame f (axis m (-1))
  ContDiff ℝ ∞ f ∧
  (∀ x, 4*R^2 ≤ radiusSq x → f x = (x, 0)) ∧
  (∀ x, Function.Injective (fderiv ℝ f x)) ∧
  (∀ x y, DoublePair f x y ↔
    (x = axis m 1 ∧ y = axis m (-1)) ∨ (x = axis m (-1) ∧ y = axis m 1)) ∧
  (∀ t : ℝ, t^2 = 1 → ∀ v, fderiv ℝ f (axis m t) v =
    (v, fun i => if i = 0 then -t/2*v 0 else w i*t/2*v i)) ∧
  (joinFrames A B).det ≠ 0

def crossing (θ : ℝ → ℝ) (R : ℝ) (w : X m) :=
  orderedSign (frame (F θ R w) (axis m 1)) (frame (F θ R w) (axis m (-1)))

def cutoffType : Prop := ∃ θ, Cutoff θ
def kinkType : Prop := ∀ {m : ℕ} [NeZero m], 2 ≤ m → ∀ {θ}, Cutoff θ →
  ∀ {R : ℝ}, 2 < R → model θ R (1 : X m) ∧
    ∀ j : Fin m, j ≠ 0 → model θ R (reflect j) ∧
      crossing θ R (reflect j) = -crossing θ R (1 : X m)
end JointTopology.Kink
