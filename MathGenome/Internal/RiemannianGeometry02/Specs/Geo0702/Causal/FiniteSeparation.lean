import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.CompactLength

set_option autoImplicit false

namespace Specs.Geo0702.Causal.FiniteSeparation

open SmoothManifolds.AtlasData (SmoothManifold)
open SmoothManifolds.TangentData (TangentSpace)
open P202.MetricData (RiemannianMetric tangentNorm)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.Relations
open Specs.Geo0702.Causal.GlobalHyperbolicity
open Set

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

/-- Strong causality forces a causal arc with coincident endpoints to be constant
on its entire parameter interval. -/
def ClosedCausalArcConstant : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), StronglyCausal X →
      ∀ {c : ℝ → M} {a b : ℝ}, IsFutureCausalOn X.timeOrientation c a b →
        c a = c b → EqOn c (fun _ => c a) (Icc a b)

def CausalReachableAntisymm : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), StronglyCausal X →
      ∀ {p q : M}, CausalReachable X p q → CausalReachable X q p → p = q

/-- The speed comparison holds on all tangent vectors based in the compact set.
In particular it holds for causal vectors of either time orientation and for zero. -/
def CompactSpeedComparison : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : LorentzMetric S) (h : RiemannianMetric S) (K : Set M), IsCompact K →
      ∃ A : ℝ, 0 ≤ A ∧ ∀ p ∈ K, ∀ v : TangentSpace S p,
        Real.sqrt (-g.toPseudoMetric.form p v v) ≤ A * tangentNorm h p v

/-- The real-valued Lorentzian lengths of all causal connectors. -/
def realCausalLengths (X : Spacetime S) (p q : M) : Set ℝ :=
  {L | ∃ (a b : ℝ) (c : ℝ → M), IsFutureCausalOn X.timeOrientation c a b ∧
    c a = p ∧ c b = q ∧ L = lorentzianLength X.metric.toPseudoMetric c a b}

def TimeSeparationFinite : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), GloballyHyperbolic X → ∀ p q : M, timeSeparation X p q < ⊤

def TimeSeparationSelf : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), StronglyCausal X → ∀ p : M, timeSeparation X p p = 0

/-- Time separation agrees with the real supremum of the bounded length family.
The empty family has real supremum zero. -/
def TimeSeparationRealSup : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), GloballyHyperbolic X → ∀ p q : M,
      BddAbove (realCausalLengths X p q) ∧
        timeSeparation X p q = ENNReal.ofReal (sSup (realCausalLengths X p q)) ∧
        (¬ CausalReachable X p q → sSup (realCausalLengths X p q) = 0)

end Specs.Geo0702.Causal.FiniteSeparation
