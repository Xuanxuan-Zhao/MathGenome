import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Embedding
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch06.Collar
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
open scoped Manifold ContDiff
open IndexGeometry.GEO12 SmoothManifolds.BoundaryData SmoothManifolds.CollarData Set
namespace IndexGeometry.TOP05.CollarSpec

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Boundary (W : Manifold) := intrinsicBoundary W.presentation
abbrev Collar (W : Manifold) := SmoothCollar W.presentation

def collars : Prop := ∀ W : Manifold, Nonempty (Collar W)

def atTime {W : Manifold} (c : Collar W) (q : Boundary W) (t : CollarTime) : W :=
  (c.toHomeomorph (q,t)).val

structure Face (M W : Manifold) where
  incl : M → Boundary W
  embed : Embedding M W (fun x => (incl x).val)
  clopen : IsClopen (range incl)
  dim : W.dim = M.dim + 1

def glue : Prop := ∀ (A B M : Manifold) [CompactSpace A] [CompactSpace B],
  Closed M → ∀ (a : Face M A) (b : Face M B) (c : Collar A) (d : Collar B),
  ∃ (W : Manifold) (_ : CompactSpace W) (i : A → W) (j : B → W),
    W.dim = A.dim ∧ Embedding A W i ∧ Embedding B W j ∧
    range i ∪ range j = univ ∧
    (∀ x y, i x = j y ↔ ∃ z, (a.incl z).val = x ∧ (b.incl z).val = y) ∧
    Boundary W = i '' (Boundary A \ range (fun z => (a.incl z).val)) ∪
      j '' (Boundary B \ range (fun z => (b.incl z).val)) ∧
    ∃ f : M × ℝ → W,
      (∀ x t, f (x, -(t : CollarTime).val) = i (atTime c (a.incl x) t)) ∧
      (∀ x t, f (x, (t : CollarTime).val) = j (atTime d (b.incl x) t)) ∧
      ContMDiffOn (M.model.prod 𝓘(ℝ)) W.model ∞ f (univ ×ˢ Ioo (-1) 1) ∧
      IsOpen (f '' (univ ×ˢ Ioo (-1) 1)) ∧
      ∀ p ∈ univ ×ˢ Ioo (-1) 1, Function.Bijective
        (mfderiv (M.model.prod 𝓘(ℝ)) W.model f p)

/-- In sum and difference coordinates the quadrant is y ≥ |x|.
Replace the graph in an arbitrarily small strip, leaving all product factors fixed. -/
def rounding : Prop := ∀ ε : ℝ, 0 < ε → ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧
  (∀ x, ε ≤ |x| → g x = |x|) ∧ (∀ x, |x| < ε → |x| < g x ∧ g x ≤ ε)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
def Regular (M : Manifold) (f : M → V) :=
  ContMDiff M.model 𝓘(ℝ,V) ∞ f ∧ Topology.IsEmbedding f ∧
  ∀ x, Function.Injective (mfderiv M.model 𝓘(ℝ,V) f x)

def tangents (M : Manifold) (f : M → V) (x : M) : Set V :=
  range (fun v => (mfderiv M.model 𝓘(ℝ,V) f x v : V))

def neat : Prop := ∀ (W : Manifold) [CompactSpace W] (M N : Manifold),
  Closed M → Closed N → ∀ (a : Face M W) (b : Face N W),
  Disjoint (range a.incl) (range b.incl) → range a.incl ∪ range b.incl = univ →
  ∀ (c : Collar W) (n : ℕ) (u : M → E n) (v : N → E n), Regular M u → Regular N v →
  ∃ (k : ℕ) (f : W → E n × E k × ℝ) (δ : ℝ), 0 < δ ∧ Regular W f ∧
    (∀ w, w ∉ Boundary W → (f w).2.2 ∈ Ioo 0 1) ∧
    (∀ (x : M) (t : CollarTime), t.val < δ →
      f (atTime c (a.incl x) t) = (u x, 0, t.val) ∧
      tangents W f (atTime c (a.incl x) t) = tangents M u x ×ˢ ({0} ×ˢ univ)) ∧
    (∀ (x : N) (t : CollarTime), t.val < δ →
      f (atTime c (b.incl x) t) = (v x, 0, 1-t.val) ∧
      tangents W f (atTime c (b.incl x) t) = tangents N v x ×ˢ ({0} ×ˢ univ))

def Path (M : Manifold) (f : ℝ → M → V) :=
  ContMDiffOn (𝓘(ℝ).prod M.model) 𝓘(ℝ,V) ∞ (Function.uncurry f) (Icc 0 1 ×ˢ univ) ∧
  ∀ t ∈ Icc (0:ℝ) 1, Regular M (f t)

def rotate (M : Manifold) {n m : ℕ} (u : M → E n) (v : M → E m) (t : ℝ) (x : M) :=
  (Real.cos (Real.pi*t/2) • u x, Real.sin (Real.pi*t/2) • v x)

def rotation : Prop := ∀ (M : Manifold) [CompactSpace M] (n m : ℕ)
  (u : M → E n) (v : M → E m), Regular M u → Regular M v →
  Path M (rotate M u v) ∧ (∀ x, rotate M u v 0 x = (u x, 0)) ∧
  (∀ x, rotate M u v 1 x = (0, v x))

def relative : Prop := ∀ (M : Manifold) [CompactSpace M] (n : ℕ)
  (u v : ℝ → M → E n), Path M u → Path M v → u 0 = v 0 → u 1 = v 1 →
  ∃ H : ℝ → ℝ → M → E n × E n,
    ContMDiffOn (𝓘(ℝ).prod (𝓘(ℝ).prod M.model)) 𝓘(ℝ,E n × E n) ∞
      (fun p => H p.1 p.2.1 p.2.2) (Icc 0 1 ×ˢ (Icc 0 1 ×ˢ univ)) ∧
    (∀ s ∈ Icc (0:ℝ) 1, Path M (H s)) ∧
    (∀ t x, H 0 t x = (u t x, 0) ∧ H 1 t x = (v t x, 0)) ∧
    ∀ s x, H s 0 x = (u 0 x, 0) ∧ H s 1 x = (u 1 x, 0)
end IndexGeometry.TOP05.CollarSpec
