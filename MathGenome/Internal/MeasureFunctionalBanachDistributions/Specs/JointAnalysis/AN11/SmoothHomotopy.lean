import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.Forms
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open MeasureTheory Set TopologicalSpace P102.U4
open scoped ContDiff
namespace JointAnalysis.AN11.Radial

abbrev Form (d k : ℕ) := Space d [⋀^Fin k]→L[ℝ] ℂ
variable {d k : ℕ} {B : Opens (Space d)}

def path (a : Space d) (z : Space d × ℝ) := a + z.2 • (z.1 - a)

def pull (w : Space d → Form d k) (a : Space d) (z : Space d × ℝ) :=
  (w (path a z)).compContinuousLinearMap (fderiv ℝ (path a) z)

def alpha (w : Space d → Form d (k+1)) (a : Space d) (t : ℝ) (x : Space d) : Form d k :=
  t ^ k • (w (path a (x,t))).curryLeft (x-a)

def beta (w : Space d → Form d k) (a : Space d) (t : ℝ) (x : Space d) : Form d k :=
  t ^ k • w (path a (x,t))

def R (θ : TestSpace ℂ B) (w : Space d → Form d (k+1)) (x : Space d) : Form d k :=
  ∫ a in (B : Set (Space d)), θ a • ∫ t in (0 : ℝ)..1, alpha w a t x

def timePart : Prop :=
  ∀ {d k : ℕ} {B : Opens (Space d)}, Convex ℝ (B : Set (Space d)) →
    ∀ (w : Space d → Form d (k+1)), ContDiffOn ℝ ∞ w B →
    ∀ a ∈ B, ∀ x ∈ B, ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ v : Fin k → Space d,
        pull w a (x,t) (Fin.cons (0,1) (fun i => (v i,0))) = alpha w a t x v) ∧
      (∀ v : Fin (k+1) → Space d, pull w a (x,t) (fun i => (v i,0)) = beta w a t x v) ∧
      HasDerivAt (fun s => beta w a s x)
        (extDeriv (alpha w a t) x + alpha (extDeriv w) a t x) t ∧
      ∀ v : Fin (k+1) → Space d,
        extDeriv (pull w a) (x,t) (Fin.cons (0,1) (fun i => (v i,0))) =
          (deriv (fun s => beta w a s x) t - extDeriv (alpha w a t) x) v

def positive : Prop :=
  ∀ {d k : ℕ} {B : Opens (Space d)}, Convex ℝ (B : Set (Space d)) →
    ∀ θ : TestSpace ℂ B, (∫ a in (B : Set (Space d)), θ a) = 1 →
    ∀ w : Space d → Form d (k+1), ContDiffOn ℝ ∞ w B →
      ContDiffOn ℝ ∞ (R θ w) B ∧
      ∀ x ∈ B, extDeriv (R θ w) x + R θ (extDeriv w) x = w x

def degreeZero : Prop :=
  ∀ {d : ℕ} {B : Opens (Space d)}, Convex ℝ (B : Set (Space d)) →
    ∀ θ : TestSpace ℂ B, (∫ a in (B : Set (Space d)), θ a) = 1 →
    ∀ f : Space d → ℂ, ContDiffOn ℝ ∞ f B →
      ∀ x ∈ B, R θ (extDeriv (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ
        (Space d) (Fin 0) (f y))) x Fin.elim0 =
        f x - ∫ a in (B : Set (Space d)), θ a * f a

end JointAnalysis.AN11.Radial
