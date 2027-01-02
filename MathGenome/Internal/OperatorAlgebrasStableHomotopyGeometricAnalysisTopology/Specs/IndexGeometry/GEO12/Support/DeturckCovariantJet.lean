import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Deturck

noncomputable section
open scoped ContDiff
namespace IndexGeometry.GEO12.Deturck.CovariantJet
open Geometry Sobolev
variable {M : Manifold}

abbrev PairData (M : Manifold) := Ix M → Ix M → ℝ
abbrev Triple (M : Manifold) := Ix M → PairData M
abbrev Quad (M : Manifold) := Ix M → Triple M
abbrev Jet (M : Manifold) := Model M × PairData M × Triple M

def H (h : RiemannianMetric M) (c : M) (a b : Ix M) :=
  nabla h (coordField c a) (coordField c b)

def coeff (h : RiemannianMetric M) (c : M) (a b k : Ix M) (x : M) :=
  components c x (H h c a b x) k

def lower (g h : RiemannianMetric M) (c : M) (a b j : Ix M) (x : M) :=
  g.g x (coordField c j x) (H h c a b x)

def first (g h : RiemannianMetric M) (c : M) (b i j : Ix M) (x : M) :=
  partialC c b (component g c i j) x -
    g.g x (H h c b i x) (coordField c j x) - lower g h c b j i x

def jet (g h : RiemannianMetric M) (c x : M) : Jet M :=
  (chart c x, fun i j => component g c i j x, fun b i j => first g h c b i j x)

def correction (h : RiemannianMetric M) (c x : M) (P : Triple M) (a b i j : Ix M) :=
  ∑ k, (coeff h c a i k x * P b k j + coeff h c a j k x * P b i k +
    coeff h c a b k x * P k i j)

def hessian (g h : RiemannianMetric M) (c x : M) (a b i j : Ix M) :=
  partialC c a (first g h c b i j) x -
    correction h c x (jet g h c x).2.2 a b i j

def domain (c : M) : Set (Jet M) := {z | z.1 ∈ (chart c).target}

def Conversion : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ (h : RiemannianMetric M) (c : M),
    ∃ (D B : Jet M → Triple M) (E K : Jet M → Quad M),
      (∀ a b j, ContDiffOn ℝ ∞ (fun z => D z a b j) (domain c)) ∧
      (∀ a b j, ContDiffOn ℝ ∞ (fun z => B z a b j) (domain c)) ∧
      (∀ a b i j, ContDiffOn ℝ ∞ (fun z => E z a b i j) (domain c)) ∧
      (∀ a b i j, ContDiffOn ℝ ∞ (fun z => K z a b i j) (domain c)) ∧
      ∀ (g : RiemannianMetric M) (x : M), x ∈ (chart c).source →
        (∀ a i j, D (jet g h c x) a i j = partialC c a (component g c i j) x) ∧
        (∀ a b j, B (jet g h c x) a b j = lower g h c a b j x) ∧
        (∀ i a b j, E (jet g h c x) i a b j = partialC c i (lower g h c a b j) x) ∧
        (∀ a b i j, K (jet g h c x) a b i j =
          partialC c a (partialC c b (component g c i j)) x - hessian g h c x a b i j)

end IndexGeometry.GEO12.Deturck.CovariantJet
