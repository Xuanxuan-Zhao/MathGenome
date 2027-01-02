import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Geometry
import Mathlib.Topology.UniformSpace.UniformConvergence

noncomputable section
open scoped Manifold ContDiff ENNReal
open Filter
namespace IndexGeometry.GEO12.Pointed
open Geometry

variable {M N : Manifold} {A : ℕ → Manifold}

/-- Sequential completeness for the intrinsic extended distance. -/
def completeMetric (g : RiemannianMetric M) : Prop :=
  ∀ x : ℕ → M, (∀ ε : ℝ≥0∞, 0 < ε → ∃ n : ℕ,
    ∀ i ≥ n, ∀ j ≥ n, distance g (x i) (x j) < ε) →
      ∃ y : M, ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ i in atTop, distance g (x i) y < ε

/-- Maps are extended arbitrarily outside their open domains.
An initial segment may be ignored. No compatibility between successive maps is needed. -/
structure Comparison (p : M) (q : ∀ n, A n) where
  domain : ℕ → Set M
  map : ∀ n, M → A n
  opened : ∀ n, IsOpen (domain n)
  nested : Monotone domain
  exhausts : ∀ K : Set M, IsCompact K → ∀ᶠ n in atTop, K ⊆ domain n
  /-- The comparison charts must cover neighborhoods in the approximants,
  even when the ambient manifold interface allows boundary. -/
  openImage : ∀ᶠ n in atTop, IsOpen (map n '' domain n)
  pointedEmbedding : ∀ᶠ n in atTop,
    M.dim = (A n).dim ∧ p ∈ domain n ∧ map n p = q n ∧
    ContMDiffOn M.model (A n).model ∞ (map n) (domain n) ∧
    (∀ x ∈ domain n, Function.Injective (mfderiv M.model (A n).model (map n) x)) ∧
    Topology.IsEmbedding (fun x : domain n => map n x.val)

/-- Order zero includes the values. Differentiate relative to the chart domain
(in spacetime this includes the time interval), never relative to the test compact. -/
def smoothLimitOn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Set E) (f : ℕ → E → ℝ) (h : E → ℝ) : Prop :=
  ContDiffOn ℝ ∞ h D ∧ ∀ K : Set E, IsCompact K → K ⊆ D →
    (∀ᶠ n in atTop, ∀ z ∈ K, ContDiffWithinAt ℝ ∞ (f n) D z) ∧
    ∀ k : ℕ, TendstoUniformlyOn (fun n => iteratedFDerivWithin ℝ k (f n) D)
      (iteratedFDerivWithin ℝ k h D) atTop K

def coefficient (g : RiemannianMetric M) (a : M) (i j : Fin M.dim) (z : Model M) : ℝ :=
  let x := (extChartAt M.model a).symm z
  g.g x (chartFrame a x i) (chartFrame a x j)

def pulledCoefficient (F : M → N) (g : RiemannianMetric N)
    (a : M) (i j : Fin M.dim) (z : Model M) : ℝ :=
  let x := (extChartAt M.model a).symm z
  let L := mfderiv M.model N.model F x
  g.g (F x) (L (chartFrame a x i)) (L (chartFrame a x j))

variable {p : M} {q : ∀ n, A n}

def sliceAlong (C : Comparison p q) (g : ∀ n, RiemannianMetric (A n))
    (h : RiemannianMetric M) : Prop :=
  ∀ a : M, ∀ i j, smoothLimitOn (extChartAt M.model a).target
    (fun n => pulledCoefficient (C.map n) (g n) a i j) (coefficient h a i j)

/-- J n is the actual time domain of the nth family. Values outside it
are irrelevant. On a singleton only spatial derivatives are
intrinsic, so use the same slice test without a spacetime derivative test. -/
def flowAlong (C : Comparison p q) (J : ℕ → Set ℝ)
    (g : ∀ n, ℝ → RiemannianMetric (A n)) (I : Set ℝ)
    (h : ℝ → RiemannianMetric M) : Prop :=
  (∀ L : Set ℝ, IsCompact L → L ⊆ I → ∀ᶠ n in atTop, L ⊆ J n) ∧
  (∀ t ∈ I, sliceAlong C (fun n => g n t) (h t)) ∧
  (I.Nontrivial → ∀ a : M, ∀ i j, smoothLimitOn ((extChartAt M.model a).target ×ˢ I)
    (fun n z => pulledCoefficient (C.map n) (g n z.2) a i j z.1)
    (fun z => coefficient (h z.2) a i j z.1))

def pointedConvergence (q : ∀ n, A n) (g : ∀ n, RiemannianMetric (A n))
    (p : M) (h : RiemannianMetric M) : Prop :=
  ∃ C : Comparison p q, sliceAlong C g h

def pointedFlowConvergence (q : ∀ n, A n) (J : ℕ → Set ℝ)
    (g : ∀ n, ℝ → RiemannianMetric (A n)) (p : M) (I : Set ℝ)
    (h : ℝ → RiemannianMetric M) : Prop :=
  ∃ C : Comparison p q, flowAlong C J g I h

def completePointedConvergence (q : ∀ n, A n) (g : ∀ n, RiemannianMetric (A n))
    (p : M) (h : RiemannianMetric M) : Prop :=
  completeMetric h ∧ pointedConvergence q g p h

def completePointedFlowConvergence (q : ∀ n, A n) (J : ℕ → Set ℝ)
    (g : ∀ n, ℝ → RiemannianMetric (A n)) (p : M) (I : Set ℝ)
    (h : ℝ → RiemannianMetric M) : Prop :=
  (∀ t ∈ I, completeMetric (h t)) ∧ pointedFlowConvergence q J g p I h

end IndexGeometry.GEO12.Pointed

namespace Specs.IndexGeometry.GEO12.Pointed
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Pointed

def completeMetricType := {M : Manifold} → RiemannianMetric M → Prop
def comparisonType := {M : Manifold} → {A : ℕ → Manifold} → M → (∀ n, A n) → Type
def sliceAlongType := {M : Manifold} → {A : ℕ → Manifold} → {p : M} → {q : ∀ n, A n} →
  Comparison p q → (∀ n, RiemannianMetric (A n)) → RiemannianMetric M → Prop
def flowAlongType := {M : Manifold} → {A : ℕ → Manifold} → {p : M} → {q : ∀ n, A n} →
  Comparison p q → (ℕ → Set ℝ) → (∀ n, ℝ → RiemannianMetric (A n)) →
    Set ℝ → (ℝ → RiemannianMetric M) → Prop
def sliceType := {M : Manifold} → {A : ℕ → Manifold} → (∀ n, A n) →
  (∀ n, RiemannianMetric (A n)) → M → RiemannianMetric M → Prop
def flowType := {M : Manifold} → {A : ℕ → Manifold} → (∀ n, A n) → (ℕ → Set ℝ) →
  (∀ n, ℝ → RiemannianMetric (A n)) → M → Set ℝ → (ℝ → RiemannianMetric M) → Prop

def completeMetricValue : completeMetricType := @completeMetric
def comparisonValue : comparisonType := @Comparison
def sliceAlongValue : sliceAlongType := @sliceAlong
def flowAlongValue : flowAlongType := @flowAlong
def pointedConvergenceValue : sliceType := @pointedConvergence
def pointedFlowConvergenceValue : flowType := @pointedFlowConvergence
def completePointedConvergenceValue : sliceType := @completePointedConvergence
def completePointedFlowConvergenceValue : flowType := @completePointedFlowConvergence

end Specs.IndexGeometry.GEO12.Pointed
