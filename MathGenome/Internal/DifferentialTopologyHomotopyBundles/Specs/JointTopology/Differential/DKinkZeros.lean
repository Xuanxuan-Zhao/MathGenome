import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DKinkMap

noncomputable section
namespace JointTopology.Kink
open DoubleData Matrix Filter
open scoped Topology ContDiff
variable {m : ℕ} [NeZero m]

def normalE (m : ℕ) [NeZero m] : X m × X m := (0, axis m 1)

def tangentRange (f : X m → X m × X m) (x : X m) :=
  LinearMap.range (fderiv ℝ f x).toLinearMap

def sectionE (f : X m → X m × X m) (x : X m) :=
  (tangentRange f x).mkQ (normalE m)

def liftQ (v : X m) : X m × X m :=
  (axis m (v 0), fun i => if i = 0 then 0 else v i)

def qFrame (m : ℕ) [NeZero m] : Block m :=
  Matrix.of fun i j => let v := liftQ (Pi.single j 1)
                       Sum.elim v.1 v.2 i

/-- Inner disk expression after cancelling the common denominator in
-(1-2D, wzD)/a_t. -/
def coords (w x : X m) : X m := fun i =>
  if i = 0 then ((1+x 0^2)*denom x - 2*(1-x 0^2))/(2*x 0)
  else w i*x i*(1-x 0^2)/(2*x 0)

def jac (w x : X m) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => fderiv ℝ (coords w) x (Pi.single j 1) i

def basisDet (f : X m → X m × X m) (x : X m) :=
  (joinFrames (frame f x) (qFrame m)).det

def indexE (θ : ℝ → ℝ) (R : ℝ) (w x : X m) :=
  Real.sign (basisDet (F θ R w) x * (jac w x).det)

def rootSq := Real.sqrt 5 - 2

def normalModel (θ : ℝ → ℝ) (R : ℝ) (w : X m) : Prop :=
  let f := F θ R w
  (∀ x, sectionE f x = 0 ↔ ∃ t : ℝ, t^2 = rootSq ∧ x = axis m t) ∧
  ∀ t : ℝ, t^2 = rootSq →
    let x := axis m t
    (∀ᶠ y in 𝓝 x, basisDet f y ≠ 0 ∧
      sectionE f y = (tangentRange f y).mkQ (liftQ (coords w y))) ∧
    ContDiffAt ℝ ∞ (coords w) x ∧
    (jac w x).det = (-1 / (-2*t/(1+t^2)^2))^m *
      (-2 * (2*t*(t^2-3)/(1+t^2)^3)) * (1/2)^(m-1) * (∏ i, w i) ∧
    (jac w x).det ≠ 0 ∧
    (Even m → indexE θ R w x = ∏ i, w i)

def mirror (j : Fin m) (v : X m × X m) : X m × X m :=
  (v.1, fun i => reflect j i * v.2 i)

def normalZerosType : Prop := ∀ {m : ℕ} [NeZero m], 2 ≤ m → ∀ {θ}, Cutoff θ →
  ∀ {R : ℝ}, 2 < R → 0 < rootSq ∧ normalModel θ R (1 : X m) ∧
    ∀ j : Fin m, j ≠ 0 →
      mirror j (normalE m) = normalE m ∧ (∀ x, mirror j (x,0) = (x,0)) ∧
      (∀ x, F θ R (reflect j) x = mirror j (F θ R 1 x)) ∧
      normalModel θ R (reflect j) ∧
      (∀ t : ℝ, t^2 = rootSq → indexE θ R (reflect j) (axis m t) =
        -indexE θ R 1 (axis m t)) ∧
      crossing θ R (reflect j) = -crossing θ R (1 : X m)
end JointTopology.Kink
