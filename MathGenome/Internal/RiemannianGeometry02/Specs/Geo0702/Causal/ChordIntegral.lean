import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.PseudoGauss
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.AuxiliaryLength
import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option autoImplicit false

namespace Specs.Geo0702.Causal.ChordIntegral

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.GeodesicData P202.MetricData P202.CompleteExponentialData
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.NormalData
open Set Filter MeasureTheory
open scoped BigOperators Topology

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}
  {C : Connection (tangentBundle S)} {F : CurveFamily (Phase S)}

/-- A smaller coordinate neighborhood with compact closure inside the domain of a
convex normal logarithm. -/
structure ChordPatch (C : Connection (tangentBundle S)) (F : CurveFamily (Phase S)) where
  normalSet : Set M
  normal : ConvexNormalNeighborhood C F normalSet
  chart : ModelChart n .euclidean M
  chart_mem : chart ∈ S.smoothStructure.val
  smallSet : Set M
  isOpen_smallSet : IsOpen smallSet
  isCompact_closure : IsCompact (closure smallSet)
  smallSet_subset_chart : smallSet ⊆ chart.source
  closure_subset_normal : closure smallSet ⊆ normalSet

noncomputable def grid (k j : ℕ) : ℝ := (j : ℝ) / (2 : ℝ) ^ k

noncomputable def chord {m : ℕ} (g : LorentzMetric S) (c : ℝ → M)
    (patches : Fin m → ChordPatch C F) (choosePatch : (k : ℕ) → Fin (2 ^ k) → Fin m)
    (k : ℕ) (j : Fin (2 ^ k)) : ℝ :=
  Real.sqrt (- (patches (choosePatch k j)).normal.logEnergy g.toPseudoMetric
    (c (grid k j.val)) (c (grid k (j.val + 1))))

noncomputable def step {m : ℕ} (g : LorentzMetric S) (c : ℝ → M)
    (patches : Fin m → ChordPatch C F) (choosePatch : (k : ℕ) → Fin (2 ^ k) → Fin m)
    (k : ℕ) (t : ℝ) : ℝ :=
  ∑ j : Fin (2 ^ k), (Ico (grid k j.val) (grid k (j.val + 1))).indicator
    (fun _ => chord g c patches choosePatch k j / (grid k (j.val + 1) - grid k j.val)) t

/-- On any eventually subordinate choice of patches with closed future endpoint
logs, the dyadic chord densities are bounded and converge almost everywhere to
the Lorentzian speed. The chord sums converge to the Lorentzian length. -/
def DyadicChordConvergence : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M}
    {g : LorentzMetric S} (o : TimeOrientation g) (h : RiemannianMetric S)
    {C : Connection (tangentBundle S)} {F : CurveFamily (Phase S)}
    (c : ℝ → M), IsFutureCausalOn o c 0 1 →
    (∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      lengthDistance h (c s) (c t) ≤ K * |s - t|) →
    ∀ {m : ℕ} (patches : Fin m → ChordPatch C F),
      c '' Icc (0 : ℝ) 1 ⊆ ⋃ i, (patches i).smallSet →
    ∀ (choosePatch : (k : ℕ) → Fin (2 ^ k) → Fin m),
      (∀ᶠ k in atTop, ∀ j : Fin (2 ^ k),
        let P := patches (choosePatch k j)
        MapsTo c (Icc (grid k j.val) (grid k (j.val + 1))) P.smallSet ∧
        P.normal.log (c (grid k j.val)) (c (grid k (j.val + 1))) ∈
          o.closedFuture (c (grid k j.val))) →
      (∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in atTop, ∀ t : ℝ, ‖step g c patches choosePatch k t‖ ≤ B) ∧
      (∀ᵐ t ∂volume.restrict (Ico (0 : ℝ) 1),
        Tendsto (fun k => step g c patches choosePatch k t) atTop
          (𝓝 (lorentzianSpeed g.toPseudoMetric c t))) ∧
      Tendsto (fun k => ∑ j : Fin (2 ^ k), chord g c patches choosePatch k j)
        atTop (𝓝 (lorentzianLength g.toPseudoMetric c 0 1))

end Specs.Geo0702.Causal.ChordIntegral
