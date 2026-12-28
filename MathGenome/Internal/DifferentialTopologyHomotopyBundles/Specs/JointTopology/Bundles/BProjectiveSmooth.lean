import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BGrass
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DSmoothBundle
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DetOrientation
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Homology.RealProjectiveHomology
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Homology.ComplexProjectiveHomology

noncomputable section
namespace JointTopology.Bundles.Projective
open Grass SmoothManifolds.ModelData Topology
open scoped ContDiff

abbrev Lines (K : Type) [RCLike K] (n : ℕ) := Plane K 1 ↑(n+1 : ℕ)
abbrev Total (K : Type) [RCLike K] (n : ℕ) := Tautological K 1 ↑(n+1 : ℕ)
abbrev NZ (K : Type) [RCLike K] (n : ℕ) := {v : Fin (n+1) → K // v ≠ 0}
abbrev Sphere (K : Type) [RCLike K] (n : ℕ) :=
  Metric.sphere (0 : EuclideanSpace K (Fin (n+1))) 1

variable {K : Type} [RCLike K] {n m : ℕ}

def pad (v : Fin (n+1) → K) (j : ℕ) : K := if h : j < n+1 then v ⟨j,h⟩ else 0

def inclusion (h : n ≤ m) : Lines K n → Lines K m :=
  extendPlane (WithTop.coe_le_coe.mpr (Nat.succ_le_succ h))

/-- The two quotient presentations have exactly the indicated lines as images. -/
structure Presentation (K : Type) [RCLike K] (n : ℕ) where
  homogeneous : NZ K n → Lines K n
  unitMap : Sphere K n → Lines K n
  homogeneous_span : ∀ v, (homogeneous v).space = Submodule.span K {pad v.val}
  unit_span : ∀ x, (unitMap x).space = Submodule.span K {pad (n := n) (fun i => x.val i)}
  homogeneous_quotient : IsQuotientMap homogeneous
  unit_quotient : IsQuotientMap unitMap
  unit_eq : ∀ x y, unitMap x = unitMap y ↔ ∃ a : K, ‖a‖ = 1 ∧ a • y.val = x.val

def domain (i : Fin (n+1)) : Set (Lines K n) :=
  {p | ∃ v ∈ p.space, v i.val ≠ 0}

/-- Affine charts and fiber coordinates for the actual Grassmann quotient topologies.
The coordinate of a vector in the normalized local frame is its pivot entry. -/
structure Geometry (K : Type) [RCLike K] (n d : ℕ) where
  model : Manifold d .euclidean (Lines K n)
  closed : IsClosedManifold model
  coords : (Fin n → K) ≃L[ℝ] Euclidean d
  chart : Fin (n+1) → ModelChart d .euclidean (Lines K n)
  smooth : ∀ i, chart i ∈ model.smoothStructure.val
  source : ∀ i, (chart i).source = domain i
  target : ∀ i, (chart i).target = Set.univ
  covers : ∀ p, ∃ i, p ∈ (chart i).source
  formula : ∀ (i : Fin (n+1)) (p : Lines K n) (v : ℕ → K), v ∈ p.space → v i.val ≠ 0 →
    (chart i p).val = coords (fun j => v (i.succAbove j).val / v i.val)
  trivial : Fin (n+1) → OpenPartialHomeomorph (Total K n) (Lines K n × K)
  totalSource : ∀ i, (trivial i).source = Tautological.base ⁻¹' domain i
  totalTarget : ∀ i, (trivial i).target = domain i ×ˢ Set.univ
  fiber : ∀ i (x : Total K n), x.base ∈ domain i → trivial i x = (x.base, x.vector.val i.val)
  linear : ∀ (i : Fin (n+1)) (p : Lines K n), p ∈ domain i → ∃ e : p.space ≃ₗ[K] K, ∀ v, e v = v.val i.val
  transition : ∀ i j, ContDiffOn ℝ ∞
    (fun z : Euclidean d × K =>
      let p := (chart i).symm ⟨z.1, Set.mem_univ _⟩
      (trivial j ((trivial i).symm (p,z.2))).2)
    {z | (chart i).symm ⟨z.1, Set.mem_univ _⟩ ∈ domain j}

def realGeometry : Prop := ∀ n, ∃ G : Geometry ℝ n n, ∀ v, G.coords v = v

def complexGeometry : Prop := ∀ n, ∃ G : Geometry ℂ n (n*2),
  (∀ (v : Fin n → ℂ) (j : Fin n), G.coords v (finProdFinEquiv (j, (0 : Fin 2))) = (v j).re ∧
    G.coords v (finProdFinEquiv (j, (1 : Fin 2))) = (v j).im) ∧
  ∃ o : DetData.LocalSigns G.model, ∀ i p, o.sign (G.chart i) (G.smooth i) p = true

def presentations : Prop := ∀ (K : Type) [RCLike K], ∃ P : ∀ n, Presentation K n,
  ∀ {n m : ℕ} (h : n ≤ m),
    (∀ (v : NZ K n) (w : NZ K m), pad (n := n) v.val = pad (n := m) w.val →
      inclusion h ((P n).homogeneous v) = (P m).homogeneous w) ∧
    (∀ (x : Sphere K n) (y : Sphere K m), pad (n := n) (fun i => x.val i) = pad (n := m) (fun i => y.val i) →
      inclusion h ((P n).unitMap x) = (P m).unitMap y)

open P202Specs.RealProjectiveHomology in
def realComparison : Prop := ∃ e : ∀ n, Space n ≃ₜ Lines ℝ n,
  (∀ n x, (e n (quotientMap n x)).space = Submodule.span ℝ {pad (n := n) (fun i => x.val i)}) ∧
  ∀ {n m : ℕ} (h : n ≤ m) (x : Sphere ℝ n) (y : Sphere ℝ m),
    pad (n := n) (fun i => x.val i) = pad (n := m) (fun i => y.val i) →
    inclusion h (e n (quotientMap n x)) = e m (quotientMap m y)

open P202.ComplexProjective in
def complexComparison : Prop := ∃ e : ∀ n, Space n ≃ₜ Lines ℂ n,
  (∀ n v, (e n (quotientMap n v)).space = Submodule.span ℂ {pad v.val}) ∧
  ∀ {n m : ℕ} (h : n ≤ m) (v : NZ ℂ n) (w : NZ ℂ m), pad v.val = pad w.val →
    inclusion h (e n (quotientMap n v)) = e m (quotientMap m w)

end JointTopology.Bundles.Projective
