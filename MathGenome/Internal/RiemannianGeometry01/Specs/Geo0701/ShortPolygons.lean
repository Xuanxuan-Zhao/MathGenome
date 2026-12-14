import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ShortLoopHomotopy
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.LoopLength

set_option autoImplicit false

namespace Geo0701.ShortPolygons.Specs

open SmoothManifolds.AtlasData SmoothManifolds.ModelData
open P202.MetricData P202.ConnectionData P202.CurveData P202.CompleteExponentialData
open _root_.Specs.Geo0701.ShortLoopHomotopy
open Geo0701.FreeLoops.Specs (Loop freelyHomotopic)
open Set unitInterval Filter
open scoped ENNReal Topology

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

/-- A cyclic tuple of (k+1) vertices, with the final time identified with
the first vertex. -/
def cyclicIndex {k : ℕ} (j : Fin (k + 2)) : Fin (k + 1) :=
  ⟨j.val % (k + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

noncomputable def node {k : ℕ} (j : Fin (k + 2)) : ℝ :=
  (j.val : ℝ) / (k + 1 : ℕ)

abbrev ShortTuples (g : RiemannianMetric S) (δ : ℝ) (k : ℕ) :=
  {v : Fin (k + 1) → M // ∀ i : Fin (k + 1),
    lengthDistance g (v (cyclicIndex i.castSucc)) (v (cyclicIndex i.succ)) ≤ δ}

noncomputable def edgeTime {k : ℕ} (i : Fin (k + 1)) (t : ℝ) : I :=
  projIcc 0 1 zero_le_one (((k + 1 : ℕ) : ℝ) * t - i.val)

def edgePair (g : RiemannianMetric S) {δ : ℝ} (hδ : 0 < δ) {k : ℕ}
    (v : ShortTuples g δ k) (i : Fin (k + 1)) : ClosePairs g δ :=
  ⟨(v.val (cyclicIndex i.castSucc), v.val (cyclicIndex i.succ)),
    (v.property i).trans (by linarith)⟩

/-- The affine connector trace on each closed subdivision interval. -/
def IsPolygon (g : RiemannianMetric S) {δ : ℝ} (hδ : 0 < δ)
    (connector : C(ClosePairs g δ × I, M)) {k : ℕ} (v : ShortTuples g δ k)
    (f : I → M) : Prop :=
  ∀ (i : Fin (k + 1)) (t : I), (t : ℝ) ∈ Icc (node i.castSucc) (node i.succ) →
    f t = connector (edgePair g hδ v i, edgeTime i t)

/-- Each closed piece has local smooth coordinate extensions, including
one-sided germs at its ends. -/
def SmoothPiece (S : SmoothManifold n .euclidean M) (f : ℝ → M) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, ∃ e ∈ S.smoothStructure.val, f t ∈ e.source ∧
    ∃ x : ℝ → Euclidean n, ContDiffAt ℝ (⊤ : ℕ∞) x t ∧
      x t = (e (f t)).val ∧ (fun s => (e (f s)).val) =ᶠ[𝓝[J] t] x

def joinType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)) {δ : ℝ}
    (hδ : 0 < δ) (connector : C(ClosePairs g δ × I, M)),
    IsShortConnector g C δ connector → ∀ k : ℕ,
    ∃ F : C(ShortTuples g δ k × I, M), ∀ v : ShortTuples g δ k,
      IsPolygon g hδ connector v (fun t => F (v, t)) ∧
      ∃ (β : Loop M) (c : PiecewiseC1Curve S 0 1),
        (∀ t : I, β.2 t = F (v, t) ∧ c t = F (v, t)) ∧
        (∀ i : Fin (k + 1), SmoothPiece S c (Icc (node i.castSucc) (node i.succ))) ∧
        Geo0701.FreeLoops.Specs.length g β =
          ∑ i : Fin (k + 1), ENNReal.ofReal
            (lengthDistance g (v.val (cyclicIndex i.castSucc)) (v.val (cyclicIndex i.succ))) ∧
        P202.CurveData.length g c =
          ∑ i : Fin (k + 1),
            lengthDistance g (v.val (cyclicIndex i.castSucc)) (v.val (cyclicIndex i.succ))

def replaceType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)) {δ : ℝ}
    (hδ : 0 < δ) (connector : C(ClosePairs g δ × I, M)),
    SmallNeighborhoods g C δ → IsShortConnector g C δ connector →
    ∀ α : Loop M, ∃ (k : ℕ) (v : ShortTuples g δ k) (β : Loop M),
      IsPolygon g hδ connector v (fun t => β.2 t) ∧ freelyHomotopic α β ∧
        Geo0701.FreeLoops.Specs.length g β ≤ Geo0701.FreeLoops.Specs.length g α

end Geo0701.ShortPolygons.Specs
