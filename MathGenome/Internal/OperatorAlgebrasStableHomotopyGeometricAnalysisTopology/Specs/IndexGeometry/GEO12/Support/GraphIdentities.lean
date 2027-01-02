import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GraphPeak

noncomputable section
open Metric
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.GraphIdentities
open Geometry GraphPeak

abbrev E := (Space →L[ℝ] Space →L[ℝ] ℝ) × (Space →L[ℝ] Space →L[ℝ] Space)
abbrev D := Plane →L[ℝ] ℝ
abbrev X := E × D
abbrev Y := Plane →L[ℝ] D

def RangeBound (M : ℝ) (p : X) : Prop :=
  (∀ v w, p.1.1 v w = p.1.1 w v) ∧ (∀ v, ‖v‖^2 ≤ 4 * p.1.1 v v) ∧
  ‖p.1‖ ≤ M ∧ ‖p.2‖ ≤ 1/10

variable {N : Manifold} {h : RiemannianMetric N}

def Hess (h : RiemannianMetric N) (φ : N → ℝ) (y : N) (v w : Tangent N y) :=
  h.g y w (leviCivita h (gradient h φ) y v)

structure Data (s : Sheet h) (L ρ δ : ℝ) (e : OpenPartialHomeomorph Space N)
    (W : Space → E) (u : Plane → ℝ) (q : Plane → s.S) : Prop where
  dim : N.dim = 3
  scale : 1 ≤ L
  sub : ball 0 ρ ⊆ e.source
  forward : ContMDiffOn 𝓘(ℝ, Space) N.model ∞ e (ball 0 ρ)
  backward : ContMDiffOn N.model 𝓘(ℝ, Space) ∞ e.symm (e '' ball 0 ρ)
  metric : ∀ t ∈ ball 0 ρ, ∀ v w, (W t).1 v w = scaledMetric h L e v w t
  hess : ∀ t ∈ ball 0 ρ, ∀ (l : Space →L[ℝ] ℝ) (v w : Space),
    let J := mfderiv 𝓘(ℝ, Space) N.model e t
    l ((W t).2 v w) = Hess h (l ∘ e.symm) (e t) (J v) (J w)
  smooth : ContDiffOn ℝ ∞ u (ball 0 δ)
  param : ContMDiffOn 𝓘(ℝ, Plane) s.S.model ∞ q (ball 0 δ)
  inside : ∀ z ∈ ball 0 δ, (z,u z) ∈ ball (0 : Space) ρ
  graph : ∀ z ∈ ball 0 δ, s.f (q z) = e (z,u z)

def identities : Prop :=
  ∃ (U : Set X) (a : Fin 2 → Fin 2 → X → ℝ) (F : X → ℝ) (Q : X × Y → ℝ),
    IsOpen U ∧ (∀ i j, ContDiffOn ℝ ∞ (a i j) U) ∧ ContDiffOn ℝ ∞ F U ∧
    ContinuousOn Q (U ×ˢ Set.univ) ∧
    (∀ M : ℝ, 0 ≤ M → ∃ K : Set X, IsCompact K ∧ K ⊆ U ∧ ∀ p, RangeBound M p → p ∈ K) ∧
    ∀ {N : Manifold} {h : RiemannianMetric N} (s : Sheet h) (L ρ δ : ℝ)
      (e : OpenPartialHomeomorph Space N) (W : Space → E) (u : Plane → ℝ) (q : Plane → s.S),
    Data s L ρ δ e W u q → ∀ z ∈ ball 0 δ,
    let p := (W (z,u z), fderiv ℝ u z)
    let x := q z
    let R := mfderiv s.S.model N.model s.f x
    let P := fun v => (mfderiv s.S.model 𝓘(ℝ, Space) (e.symm ∘ s.f) x v).1
    let φ := fun y => (e.symm y).2 - p.2 (e.symm y).1
    let B := fun v w => Hess h φ (s.f x) (R v) (R w)
    p ∈ U →
    (∀ i j, a i j p = (L^2)⁻¹ * traceMetric s.g x (fun v w => P v i * P w j)) ∧
    F p = (L^2)⁻¹ * traceMetric s.g x B ∧
    ((∀ v w, fderiv ℝ (fderiv ℝ u) z (P v) (P w) =
      B v w + d φ (s.f x) (II s x v w)) →
      Q (p, fderiv ℝ (fderiv ℝ u) z) = (A s x / L)^2)

end IndexGeometry.GEO12.GraphIdentities
