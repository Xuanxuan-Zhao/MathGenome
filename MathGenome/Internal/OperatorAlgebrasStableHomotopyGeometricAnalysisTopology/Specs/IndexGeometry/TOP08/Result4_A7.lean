import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Intersections

noncomputable section
namespace IndexGeometry.TOP08.Middle
open Quadratic GEO12 Geometry IntersectionSpec P202Specs.Topology JointTopology.Homotopy.HCover.Spec
open scoped Manifold ContDiff Classical
variable {M P : Space} {b : M} {n : ℕ}

abbrev Family (P : Space) {M : Space} (b : M) (n : ℕ) := Fin n → C(P,Total b)
abbrev Frames (P M : Space) (n : ℕ) := Fin n → Fin P.dim → P → E M.dim

def Regular (f : Family P b n) (V : Frames P M n) : Prop :=
  ∀ i, Set.range (f i) ⊆ interiorLift b ∧ Immersion P M (baseMap (f i)) ∧ Framing (f i) (V i)

def value (f : Family P b n) (x : Fin n × P) := baseMap (f x.1) x.2

def General (h : P.dim + P.dim = M.dim) (f : Family P b n) : Prop :=
  (∀ x y, x ≠ y → value f x = value f y →
    (block h (derivative (f x.1) x.2) (derivative (f y.1) y.2)).det ≠ 0) ∧
  ∀ x y z, value f x = value f y → value f x = value f z → x = y ∨ x = z ∨ y = z

/-- One representative per crossing. For i < j the sphere order fixes the branches. -/
def Representatives (f : Family P b n) (i j : Fin n) (s : Finset (P × P)) : Prop :=
  (∀ p ∈ s, (i,p.1) ≠ (j,p.2) ∧ baseMap (f i) p.1 = baseMap (f j) p.2 ∧
    (i = j → p.swap ∉ s)) ∧
  ∀ x y, (i,x) ≠ (j,y) → baseMap (f i) x = baseMap (f j) y →
    (x,y) ∈ s ∨ (i = j ∧ (y,x) ∈ s)

def Vanishing (h : P.dim + P.dim = M.dim) (o : GEO12.Orientation M)
    (u : GEO12.Orientation P) (f : Family P b n) : Prop :=
  ∀ i j, i ≤ j → ∃ (s : Finset (P × P)) (a : P × P → Pi1 M b),
    Representatives f i j s ∧
    (∀ p ∈ s, prepend (a p) (f j p.2) = f i p.1) ∧
    let v : Lambda (Pi1 M b) := ∑ p ∈ s, MonoidAlgebra.single (a p)
      (orientedSign h o u (f i) (f j) p.1 p.2)
    if i = j then project P.dim v = 0 else v = 0

def Track (H : ℝ → Family P b n) (W : ℝ → Frames P M n) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) 1, Regular (H t) (W t)) ∧
  ∀ i, Continuous (fun z : ℝ × P => H z.1 i z.2) ∧
    ContMDiff (𝓘(ℝ,ℝ).prod P.model) M.model ∞
      (fun z : ℝ × P => baseMap (H z.1 i) z.2) ∧
    ∀ j, ContMDiff (𝓘(ℝ,ℝ).prod P.model) (M.model.prod 𝓘(ℝ,E M.dim)) ∞
      (fun z : ℝ × P => (⟨baseMap (H z.1 i) z.2,W z.1 i j z.2⟩ : TangentBundle M.model M))

def Resolved (f : Family P b n) (V : Frames P M n) : Prop :=
  ∃ H W, H 0 = f ∧ W 0 = V ∧ Track H W ∧
    (∀ i, Embedding P M (baseMap (H 1 i))) ∧ Function.Injective (value (H 1))

/-- More generally the common source may be any connected closed oriented
manifold with the given lifts. The standard oriented k-sphere is a special case. -/
def removal : Prop :=
  ∀ (M P : Space) [ConnectedSpace M] [ConnectedSpace P] (b : M)
    (h : P.dim + P.dim = M.dim) (o : GEO12.Orientation M) (u : GEO12.Orientation P),
    3 ≤ P.dim → ClosedSpace P → ∀ (n : ℕ) (f : Family P b n) (V : Frames P M n),
    Regular f V → General h f → Vanishing h o u f → Resolved f V

end IndexGeometry.TOP08.Middle
