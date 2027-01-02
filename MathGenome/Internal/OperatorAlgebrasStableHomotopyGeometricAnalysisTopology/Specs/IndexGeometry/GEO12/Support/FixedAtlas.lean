import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MetricVariation

noncomputable section
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
namespace IndexGeometry.GEO12.FixedAtlas
variable {M : Manifold} {r : ℕ}

abbrev Form (M : Manifold) (r : ℕ) := ∀ x : M, (Fin r → Tangent M x) → ℝ

/-- New covariant derivative slot first. -/
def spatial (b : RiemannianMetric M) (T : Form M r) : Form M (r+1) := fun x v =>
  let V := Fin.tail v
  d (fun y => T y (fun i => extend x (V i) y)) x (v 0) -
    ∑ i, T x (Function.update V i (leviCivita b (extend x (V i)) x (v 0)))

def jet (b : RiemannianMetric M) (T : Form M r) : (k : ℕ) → Form M (r+k)
  | 0 => T
  | k+1 => spatial b (jet b T k)

def curvatureForm (g : RiemannianMetric M) : Form M 4 := fun x v =>
  rm g x (v 0) (v 1) (v 2) (v 3)

def metricForm (g : RiemannianMetric M) : Form M 2 := fun x v => g.g x (v 0) (v 1)

/-- Lower the output using the parallel reference metric. -/
def difference (b g : RiemannianMetric M) : Form M 3 := fun x v =>
  b.g x (leviCivita g (extend x (v 1)) x (v 0) -
    leviCivita b (extend x (v 1)) x (v 0)) (v 2)

def size (b : RiemannianMetric M) (x : M) (v : Tangent M x) :=
  Real.sqrt (b.g x v v)

/-- Multilinear operator bound in the indicated metric. -/
def Bound (b : RiemannianMetric M) (T : Form M r) (C : ℝ) :=
  ∀ x v, |T x v| ≤ C * ∏ i, size b x (v i)

def Controls (g : ℝ → RiemannianMetric M) (I : Set ℝ) (K : ℕ → ℝ) :=
  ∀ t ∈ I, ∀ k, Bound (g t) (jet (g t) (curvatureForm (g t)) k) (K k)

def Comparable (b g : RiemannianMetric M) (C : ℝ) :=
  ∀ x v, g.g x v v ≤ C * b.g x v v ∧ b.g x v v ≤ C * g.g x v v

/-- Include existence of all time derivatives, even at included endpoints. -/
def TimeBounds (b : RiemannianMetric M) (I : Set ℝ) (T : ℝ → Form M r)
    (C : ℕ → ℝ) :=
  ∃ D : ℕ → ℝ → Form M r, D 0 = T ∧ ∀ j t, t ∈ I →
    Bound b (D j t) (C j) ∧
    ∀ x v, HasDerivWithinAt (fun s => D j s x v) (D (j+1) t x v) I t

end IndexGeometry.GEO12.FixedAtlas

namespace Specs.IndexGeometry.GEO12.FixedAtlas
open _root_.IndexGeometry.GEO12.FixedAtlas

def estimates : Prop :=
  ∀ (n : ℕ) (L : ℝ) (K : ℕ → ℝ), ∃ (C : ℝ) (A : ℕ → ℝ) (H : ℕ → ℕ → ℝ),
    1 ≤ C ∧ ∀ (M : Manifold), M.dim = n → ∀ (g : ℝ → RiemannianMetric M)
      (I : Set ℝ), Convex ℝ I → (∀ s ∈ I, ∀ t ∈ I, |t-s| ≤ L) →
      IsFlow g I → Controls g I K → ∀ a ∈ I,
      (∀ t ∈ I, Comparable (g a) (g t) C) ∧
      (∀ k t, t ∈ I → Bound (g a) (jet (g a) (difference (g a) (g t)) k) (A k)) ∧
      ∀ k, TimeBounds (g a) I (fun t => jet (g a) (metricForm (g t)) k) (H k)
end Specs.IndexGeometry.GEO12.FixedAtlas
