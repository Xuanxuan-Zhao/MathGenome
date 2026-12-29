import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C02_QUADRATIC_CHART
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
noncomputable section
namespace JointExpansions.AN15.Stationary
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d : ℕ}

def critical (φ : Space d → ℝ) (a : Space d → ℂ) :=
  {x | x ∈ tsupport a ∧ fderiv ℝ φ x = 0}

def wave (t u : ℝ) := Complex.exp (Complex.I * t * u)

def osc (φ : Space d → ℝ) (a : Space d → ℂ) (t : ℝ) :=
  ∫ x, wave t (φ x) * a x

def quad (φ : Space d → ℝ) (x y : Space d) :=
  (1/2 : ℝ) * hess (fun z => φ (x+z)) 0 y y

structure Patch (φ : Space d → ℝ) (x : Space d) where
  r : ℝ
  pos : 0 < r
  X : Space d → Space d
  Y : Space d → Space d
  center : X 0 = x
  tangent : fderiv ℝ X 0 = ContinuousLinearMap.id ℝ _
  smooth : ∀ y ∈ ball (0 : Space d) r, ContDiffAt ℝ ∞ X y
  inv : ∀ y ∈ ball (0 : Space d) r, Y (X y) = y
  forward : ∀ z ∈ X '' ball (0 : Space d) r, ContDiffAt ℝ ∞ Y z
  phase : ∀ y ∈ ball (0 : Space d) r, φ (X y) = φ x + quad φ x y
  χ : Space d → ℝ
  cut : ContDiff ℝ ∞ χ
  inside : tsupport χ ⊆ X '' ball (0 : Space d) r
  s : ℝ
  small : 0 < s
  one : ∀ z ∈ ball x s, χ z = 1

variable {φ : Space d → ℝ} {x : Space d}
def Patch.localAmp (p : Patch φ x) (a : Space d → ℂ) (z : Space d) :=
  p.χ z • a z

def Patch.pull (p : Patch φ x) (a : Space d → ℂ) :=
  (ball (0 : Space d) p.r).indicator (fun y =>
    |(fderiv ℝ p.X y).det| • p.localAmp a (p.X y))

def rest (a : Space d → ℂ) (S : Finset (Space d)) (p : ∀ x ∈ S, Patch φ x) :=
  a - ∑ x ∈ S.attach, (p x x.property).localAmp a

def Bounds {ι F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ι → Space d → F) (U : ι → Set (Space d)) :=
  ∀ n : ℕ, ∃ C : ℝ, ∀ i, ∀ y ∈ U i, ‖iteratedFDeriv ℝ n (f i) y‖ ≤ C

def ExpectedPartition : Prop :=
  ∀ {d : ℕ} (φ : Space d → ℝ) (a : Space d → ℂ),
  ContDiff ℝ ∞ a → HasCompactSupport a →
  (∀ x ∈ tsupport a, ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ φ z) →
  (∀ x ∈ critical φ a, RegularCenter (fun z => φ (x+z))) →
  ∃ (S : Finset (Space d)) (p : ∀ x ∈ S, Patch φ x),
    ↑S = critical φ a ∧
    (∀ i j : S, i ≠ j → Disjoint
      ((p i i.property).X '' ball 0 (p i i.property).r)
      ((p j j.property).X '' ball 0 (p j j.property).r)) ∧
    ∃ c > 0, ∀ z ∈ tsupport (rest a S p), c ≤ ‖fderiv ℝ φ z‖

def ExpectedSplit : Prop :=
  ∀ {d : ℕ} (φ : Space d → ℝ) (a : Space d → ℂ),
  ContDiff ℝ ∞ a → HasCompactSupport a →
  (∀ x ∈ tsupport a, ContinuousAt φ x) →
  ∀ (S : Finset (Space d)) (p : ∀ x ∈ S, Patch φ x),
  (∀ i j : S, i ≠ j → Disjoint (tsupport (p i i.property).χ)
    (tsupport (p j j.property).χ)) →
  ContDiff ℝ ∞ (rest a S p) ∧ HasCompactSupport (rest a S p) ∧
  tsupport (rest a S p) ⊆ {z | z ∈ tsupport a ∧ ∀ i : S, z ∉ ball i.val (p i i.property).s} ∧
  (∀ i : S, let b := (p i i.property).pull a
    ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ b 0 = a i ∧
    tsupport b ⊆ ball 0 (p i i.property).r) ∧
  ∀ t : ℝ, osc φ a t = osc φ (rest a S p) t +
    ∑ i ∈ S.attach, wave t (φ i) * osc (quad φ i) ((p i i.property).pull a) t

def ExpectedUniform : Prop :=
  ∀ {d : ℕ} (ι : Type) (φ : ι → Space d → ℝ) (a : ι → Space d → ℂ)
    (x : ι → Space d) (p : ∀ i, Patch (φ i) (x i)) (R : ℝ),
  (∀ i, ContDiff ℝ ∞ (a i)) →
  (∀ i, (p i).r ≤ R) →
  Bounds a (fun _ => univ) →
  Bounds (fun i => (p i).χ) (fun _ => univ) →
  Bounds (fun i => (p i).X) (fun i => ball 0 (p i).r) →
  (∀ i, tsupport ((p i).pull (a i)) ⊆ closedBall 0 R) ∧
  Bounds (fun i => (p i).pull (a i)) (fun _ => univ)

def BoundsThrough (m : ℕ) {ι F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ι → Space d → F) (U : ι → Set (Space d)) :=
  ∀ n : ℕ, n ≤ m → ∃ C : ℝ, ∀ i, ∀ y ∈ U i, ‖iteratedFDeriv ℝ n (f i) y‖ ≤ C

def ExpectedUniformThrough : Prop :=
  ∀ {d : ℕ} (m : ℕ) (ι : Type) (φ : ι → Space d → ℝ) (a : ι → Space d → ℂ)
    (x : ι → Space d) (p : ∀ i, Patch (φ i) (x i)) (R : ℝ),
  (∀ i, ContDiff ℝ ∞ (a i)) →
  (∀ i, (p i).r ≤ R) →
  BoundsThrough m a (fun _ => univ) →
  BoundsThrough m (fun i => (p i).χ) (fun _ => univ) →
  BoundsThrough (m+1) (fun i => (p i).X) (fun i => ball 0 (p i).r) →
  (∀ i, tsupport ((p i).pull (a i)) ⊆ closedBall 0 R) ∧
  BoundsThrough m (fun i => (p i).pull (a i)) (fun _ => univ)

end JointExpansions.AN15.Stationary
